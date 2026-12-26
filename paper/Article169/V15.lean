import Article169.Quadratic

/-! Prime remainders in the strict high sector and a common sieve cutoff. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.V15
open OffDiagonal

variable {N r q s t : ℕ}

/-- The strict ordering removes the square and fixes the larger prime. -/
theorem strict_support (hr : r ∈ outer N) (hq : q ∈ Q16.Q N r) :
    (N - r * q) ∈ primes N ∧ Sector.high (r * q) N ∧ Squarefree (r * q) ∧
      (q : ℝ) < (N : ℝ) ^ ((500000 : ℝ) / 849999) ∧ (q : ℝ) ^ b170 < r := by
  obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hr
  obtain ⟨hk, hlt, hn, hp, hb⟩ := Finset.mem_filter.mp hq
  have pr : r.Prime := (Finset.mem_filter.mp hm).2
  have pq : q.Prime := (Finset.mem_filter.mp hk).2
  have hpos := Nat.mul_pos pr.pos pq.pos
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.sub_lt (hpos.trans hn) hpos), hp⟩,
    ⟨r, q, pr, pq, hlt.le, rfl, hb, hl⟩,
    (Nat.squarefree_mul ((Nat.coprime_primes pr pq).mpr hlt.ne)).mpr
      ⟨pr.squarefree, pq.squarefree⟩, U15.q_lt pq.pos hb hn, hb⟩

/-- Equal remainders determine both factors, even in different rows. -/
theorem remainder_inj (hr : r ∈ outer N) (hq : q ∈ Q16.Q N r)
    (hs : s ∈ outer N) (ht : t ∈ Q16.Q N s)
    (he : N - r * q = N - s * t) : r = s ∧ q = t := by
  obtain ⟨h1, hrq, hN, _⟩ := Finset.mem_filter.mp hq
  obtain ⟨h2, hst, hN', _⟩ := Finset.mem_filter.mp ht
  have pq : q.Prime := (Finset.mem_filter.mp h1).2
  have pt : t.Prime := (Finset.mem_filter.mp h2).2
  have hprod : r * q = s * t := by omega
  have largest {a b c : ℕ} (pa : a.Prime) (hb : 0 < b) (hbc : b < c)
      (hd : a ∣ b * c) : a ≤ c := by
    rcases pa.dvd_mul.mp hd with h | h
    · exact (Nat.le_of_dvd hb h).trans hbc.le
    · exact Nat.le_of_dvd (hb.trans hbc) h
  have pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.pos
  have ps := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.pos
  have eq := le_antisymm (largest pq ps hst (hprod ▸ dvd_mul_left q r : q ∣ s * t))
    (largest pt pr hrq (hprod.symm ▸ dvd_mul_left t s : t ∣ r * q))
  subst t
  exact ⟨Nat.eq_of_mul_eq_mul_right pq.pos hprod, rfl⟩

/-- Transfer any weight on the remainder without multiplicity. -/
theorem sum_remainders {A : Type*} [AddCommMonoid A] (N : ℕ) (w : ℕ → A) :
    (∑ r ∈ outer N, ∑ q ∈ Q16.Q N r, w (N - r * q)) =
      ∑ p ∈ (primes N).filter (fun p => Sector.high (N - p) N ∧ Squarefree (N - p)), w p := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => N - x.1 * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨r, q⟩ hx
    obtain ⟨hr, hq⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hp, hh, hf, _⟩ := strict_support hr hq
    refine Finset.mem_filter.mpr ⟨hp, ?_⟩
    rw [Nat.sub_sub_self (Finset.mem_filter.mp hq).2.2.1.le]
    exact ⟨hh, hf⟩
  · rintro ⟨r, q⟩ hx ⟨s, t⟩ hy he
    obtain ⟨hr, hq⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hs, ht⟩ := Finset.mem_sigma.mp hy
    have h : r = s ∧ q = t := remainder_inj hr hq hs ht he
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro p hp
    obtain ⟨hm, ⟨r, q, pr, pq, hle, he, hb, hl⟩, hf⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, pp⟩ := Finset.mem_filter.mp hm
    have hlt := Finset.mem_range.mp hpn
    have hn : r * q < N := he ▸ Nat.sub_lt (pp.pos.trans hlt) pp.pos
    rw [he] at hf
    have hne := (Nat.coprime_primes pr pq).mp (Nat.coprime_of_squarefree_mul hf)
    have hqN := (Nat.le_mul_of_pos_left q pr.pos).trans_lt hn
    have ep : N - r * q = p := by rw [← he, Nat.sub_sub_self hlt.le]
    refine ⟨⟨r, q⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ep⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hle.trans_lt hqN), pr⟩, hl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqN, pq⟩,
        hle.lt_of_ne hne, hn, ep.symm ▸ pp, hb⟩

theorem count_eq (N : ℕ) :
    count N = ((primes N).filter fun p => Sector.high (N - p) N ∧ Squarefree (N - p)).card := by
  simpa [count] using sum_remainders N (fun _ => (1 : ℕ))

theorem upper_iff (N : ℕ) (e : ℝ) :
    Pricing.Upper N e ↔
      (((primes N).filter fun p => Sector.high (N - p) N ∧ Squarefree (N - p)).card : ℝ) ≤
        (Pricing.adjusted * Real.log (500000 / 349999) + e) * H N := by
  rw [Pricing.Upper, count_eq]

/-- Each small prime contributes at most once across all rows. -/
theorem sum_small_le_pi (N z : ℕ) :
    (∑ r ∈ outer N, ((Q16.Q N r).filter fun q => N - r * q ≤ z).card) ≤
      z.primeCounting := by
  simp only [Finset.card_filter]
  rw [sum_remainders N (fun p => if p ≤ z then (1 : ℕ) else 0),
    ← Finset.card_filter, ← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨hm, hle⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨hle, (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2⟩

theorem sum_small_rpow_le_pi (N : ℕ) (α : ℝ) :
    (∑ r ∈ outer N, ((Q16.Q N r).filter fun q =>
      ((N - r * q : ℕ) : ℝ) ≤ (N : ℝ) ^ α).card) ≤ (⌊(N : ℝ) ^ α⌋₊).primeCounting := by
  simpa only [Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg N) α)] using
    sum_small_le_pi N ⌊(N : ℝ) ^ α⌋₊

theorem count_le_large_add_pi (N z : ℕ) :
    count N ≤ (∑ r ∈ outer N, ((Q16.Q N r).filter fun q => z < N - r * q).card) +
      z.primeCounting := by
  refine le_trans ?_ (Nat.add_le_add_left (sum_small_le_pi N z) _)
  rw [count, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => le_of_eq ?_
  simpa only [not_lt] using
    (Finset.card_filter_add_card_filter_not (s := Q16.Q N r) (fun q => z < N - r * q)).symm

/-- Only rows with r² < N matter, and their sieve primes are strictly below r.
Keep the smaller of the global prime count and the original endpoint sum. -/
theorem count_le_sifted_min (N z : ℕ) (u : ℕ → ℕ)
    (hu : ∀ r ∈ U15.rows N, min (r - 1) (u r) ≤ z) :
    count N ≤ (∑ r ∈ outer N, (U13.sifted N r (U13.sievingPrimes r (u r))).card) +
      min z.primeCounting
        (∑ r ∈ outer N, if (N % r).Prime ∧ N % r ≤ u r then 1 else 0) := by
  rw [add_min]
  refine le_min ((count_le_large_add_pi N z).trans (Nat.add_le_add_right ?_ _)) ?_
  · refine Finset.sum_le_sum fun r hr => Finset.card_le_card ?_
    intro q hq
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hq
    apply (U13.mem_sifted_iff hr (show U13.sievingPrimes r (u r) ⊆ primes r from
      Finset.filter_subset _ _) hm).mpr
    intro h
    obtain ⟨hl, hle⟩ := Finset.mem_filter.mp h
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    have hrow : r ∈ U15.rows N := Finset.mem_filter.mpr ⟨hr, U15.r_sq_lt hm⟩
    exact hp.not_ge ((le_min (by omega) hle).trans (hu r hrow))
  · rw [count, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r hr => U13.card_Q_le_cutoff hr (u r)

theorem count_le_sifted_add_pi (N z : ℕ) :
    count N ≤ (∑ r ∈ outer N, (U13.sifted N r (U13.sievingPrimes r z)).card) +
      z.primeCounting :=
  (count_le_sifted_min N z (fun _ => z) (fun _ _ => min_le_right _ _)).trans
    (Nat.add_le_add_left (min_le_left _ _) _)

/-- The analytic bound on the sifted sum remains an input. -/
theorem upper_of_sifted {N : ℕ} {e : ℝ} (z : ℕ)
    (h : ((∑ r ∈ outer N, (U13.sifted N r (U13.sievingPrimes r z)).card : ℕ) : ℝ) +
      z.primeCounting ≤ (Pricing.adjusted * Real.log (500000 / 349999) + e) * H N) :
    Pricing.Upper N e := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (count_le_sifted_add_pi N z)
  rw [Nat.cast_add] at hc
  exact hc.trans h

end Article169.V15
