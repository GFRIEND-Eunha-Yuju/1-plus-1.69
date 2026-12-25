import Article169.Pricing

/-! Parity and the exceptional large prime in the off-diagonal sum. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.U16
open OffDiagonal

variable {N r q : ℕ}

theorem outer_odd (hn : threshold ≤ N) (hr : r ∈ outer N) : Odd r := by
  obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hr
  have hp : r.Prime := (Finset.mem_filter.mp hm).2
  apply hp.odd_of_ne_two
  rintro rfl
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl, Sector.at_tower hn, Real.log_two_lt_d9]

theorem parity (hn : threshold ≤ N) (he : Even N) (hr : r ∈ outer N)
    (hq : q ∈ Q16.Q N r) :
    Odd r ∧ Odd q ∧ Odd (N - r * q) ∧ 3 ≤ N - r * q := by
  obtain ⟨hm, hlt, hprod, hp, _⟩ := Finset.mem_filter.mp hq
  have hr2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.two_le
  have hor := outer_odd hn hr
  have hoq := (Finset.mem_filter.mp hm).2.odd_of_ne_two (by omega)
  have hop := (Nat.odd_sub' hprod.le).mpr (iff_of_true (hor.mul hoq) he)
  have hmin := hp.two_le
  have hmod := Nat.odd_iff.mp hop
  exact ⟨hor, hoq, hop, by omega⟩

def regular (N r : ℕ) := (Q16.Q N r).filter fun q ↦ q.Coprime N

def exceptional (N r : ℕ) := (Q16.Q N r).filter fun q ↦ ¬ q.Coprime N

/-- Explicit domain for a sieve with both oddness and the lower endpoint imposed. -/
theorem mem_regular_iff (hn : threshold ≤ N) (he : Even N) (hr : r ∈ outer N) :
    q ∈ regular N r ↔ q ∈ Q16.Q N r ∧ q.Coprime N ∧ Odd r ∧ Odd q ∧
      Odd (N - r * q) ∧ 3 ≤ N - r * q := by
  rw [regular, Finset.mem_filter]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨h, hc, parity hn he hr h⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩

theorem exceptional_eq (hq : q ∈ exceptional N r) :
    N - r * q = q ∧ N = (r + 1) * q := by
  obtain ⟨hm, hbad⟩ := Finset.mem_filter.mp hq
  obtain ⟨h, _, hlt, hp, _⟩ := Finset.mem_filter.mp hm
  have hprime : q.Prime := (Finset.mem_filter.mp h).2
  have hd := not_not.mp (mt hprime.coprime_iff_not_dvd.mpr hbad)
  have he := (Nat.prime_dvd_prime_iff_eq hprime hp).mp (Nat.dvd_sub hd (dvd_mul_left q r))
  rw [add_mul, one_mul]
  exact ⟨he.symm, by omega⟩

private theorem compare_exceptional {s t : ℕ} (hq : q ∈ exceptional N r)
    (ht : t ∈ exceptional N s) : q ≤ t := by
  have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hqP : q.Prime := (Finset.mem_filter.mp hq').2
  have hst := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
  have hd : q ∣ (s + 1) * t := by
    rw [← (exceptional_eq ht).2, (exceptional_eq hq).2]
    exact dvd_mul_left _ _
  rcases hqP.dvd_mul.mp hd with h | h
  · exact (Nat.le_of_dvd (Nat.succ_pos s) h).trans hst
  · exact Nat.le_of_dvd (by omega) h

/-- The exception is unique across all outer primes together. -/
theorem exceptional_le_one (N : ℕ) :
    (∑ r ∈ outer N, (exceptional N r).card) ≤ 1 := by
  rw [← Finset.card_sigma]
  apply Finset.card_le_one.mpr
  rintro ⟨r, q⟩ h ⟨s, t⟩ k
  have hq : q ∈ exceptional N r := (Finset.mem_sigma.mp h).2
  have ht : t ∈ exceptional N s := (Finset.mem_sigma.mp k).2
  have eq := le_antisymm (compare_exceptional hq ht) (compare_exceptional ht hq)
  subst t
  have hpos : 0 < q := Nat.zero_lt_of_lt
    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
  have hrs := Nat.eq_of_mul_eq_mul_right hpos
    ((exceptional_eq hq).2.symm.trans (exceptional_eq ht).2)
  obtain rfl := Nat.succ.inj hrs
  rfl

theorem split_count (N : ℕ) :
    count N = (∑ r ∈ outer N, (regular N r).card) +
      ∑ r ∈ outer N, (exceptional N r).card := by
  rw [count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦
    (Finset.card_filter_add_card_filter_not (fun q : ℕ ↦ q.Coprime N)).symm

theorem exceptional_bound (hn : threshold ≤ N) :
    ((∑ r ∈ outer N, (exceptional N r).card : ℕ) : ℝ) * 10^8 ≤ H N / 10^100 := by
  have hcard : 1 ≤ N.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (above hn))
  have h := (exceptional_le_one N).trans hcard
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) (Q17.small hn)

theorem count_le_regular (hn : threshold ≤ N) :
    (count N : ℝ) ≤ (∑ r ∈ outer N, ((regular N r).card : ℝ)) + H N / 10^108 := by
  rw [split_count, Nat.cast_add, Nat.cast_sum]
  apply add_le_add_right
  linarith only [exceptional_bound hn]

theorem upper_of_regular (hn : threshold ≤ N) {e : ℝ}
    (h : (∑ r ∈ outer N, ((regular N r).card : ℝ)) ≤
      (Pricing.adjusted * Real.log (500000/349999) + e - 1/10^108) * H N) :
    Pricing.Upper N e := by
  unfold Pricing.Upper
  linarith only [h, count_le_regular hn]

end Article169.U16
