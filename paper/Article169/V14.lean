import Article169.Quadratic

/-! Factorization of both forms after sieving by every prime below the row prime. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.V14
open Finset OffDiagonal U13

variable {N r q : ℕ}

private theorem row_prime (hr : r ∈ outer N) : r.Prime :=
  (mem_filter.mp (mem_filter.mp hr).1).2

private theorem two_lt_row (hn : threshold ≤ N) (hr : r ∈ outer N) : 2 < r := by
  have h := (row_prime hr).two_le
  have hodd := Nat.odd_iff.mp (U16.outer_odd hn hr)
  omega

theorem lt_cube (hn : threshold ≤ N) (hr : r ∈ outer N) : N < r ^ 3 := by
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hp := (row_prime hr).pos
  have h : (N : ℝ) < (r : ℝ) ^ 3 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith only [(mem_filter.mp hr).2, Sector.at_tower hn]
  exact_mod_cast h

private theorem prime_below_sq {m : ℕ} (hm : 1 < m) (hs : m < r ^ 2)
    (hd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → r ≤ ℓ) : m.Prime := by
  by_contra h
  have hmin := hd _ (Nat.minFac_prime hm.ne') (Nat.minFac_dvd m)
  exact hs.not_ge ((Nat.pow_le_pow_left hmin 2).trans
    (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hm) h))

theorem q_lt_sq (hn : threshold ≤ N) (hr : r ∈ outer N)
    (hq : q ∈ sifted N r (primes r)) : q < r ^ 2 := by
  have h := (Nat.le_div_iff_mul_le (row_prime hr).pos).mp
    (mem_Ioc.mp (mem_filter.mp hq).1).2
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le r)
  rw [← pow_succ]
  exact h.trans_lt (lt_cube hn hr)

theorem q_prime (hn : threshold ≤ N) (hr : r ∈ outer N)
    (hq : q ∈ sifted N r (primes r)) : q.Prime := by
  obtain ⟨hi, hs⟩ := mem_filter.mp hq
  apply prime_below_sq ((row_prime hr).one_lt.trans (mem_Ioc.mp hi).1) (q_lt_sq hn hr hq)
  intro ℓ hp hd
  exact le_of_not_gt fun hl => (hs ℓ (mem_filter.mpr ⟨mem_range.mpr hl, hp⟩)).1
    (Nat.modEq_zero_iff_dvd.mpr hd)

/-- The complementary form is a unit, a prime, or a product of two ordered primes. -/
def remainder (r p : ℕ) : Prop :=
  p = 1 ∨ (p.Prime ∧ r ≤ p) ∨
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ r ≤ a ∧ a ≤ b ∧ p = a * b

private theorem remainder_iff {p : ℕ} (hr : 2 < r) (hp : p < r ^ 3) :
    remainder r p ↔ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ p → r ≤ ℓ := by
  constructor
  · rintro (rfl | ⟨hp', hle⟩ | ⟨a, b, ha, hb, h₁, h₂, rfl⟩) ℓ hl hd
    · exact (hl.not_dvd_one hd).elim
    · rwa [(Nat.prime_dvd_prime_iff_eq hl hp').mp hd]
    · rcases hl.dvd_mul.mp hd with h | h
      · rwa [(Nat.prime_dvd_prime_iff_eq hl ha).mp h]
      · rw [(Nat.prime_dvd_prime_iff_eq hl hb).mp h]
        exact h₁.trans h₂
  intro hd
  have hpos : 0 < p := Nat.pos_of_ne_zero fun h =>
    hr.not_ge (hd 2 Nat.prime_two (h.symm ▸ dvd_zero 2))
  by_cases h : p = 1
  · exact Or.inl h
  by_cases hpr : p.Prime
  · exact Or.inr (Or.inl ⟨hpr, hd p hpr (dvd_refl p)⟩)
  have ha := Nat.minFac_prime h
  have h₁ := hd _ ha (Nat.minFac_dvd p)
  have h₂ := Nat.minFac_le_div hpos hpr
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd p)
  refine Or.inr (Or.inr ⟨p.minFac, p / p.minFac, ha, ?_, h₁, h₂, he.symm⟩)
  apply prime_below_sq (ha.one_lt.trans_le h₂) (r := r)
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le p.minFac)
    rw [he]
    exact hp.trans_le (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h₁)
  · exact fun ℓ hl hℓ => hd ℓ hl (hℓ.trans ⟨p.minFac, he.symm.trans (mul_comm _ _)⟩)

/-- The zero endpoint, possible only when r divides N, is struck out by 2. -/
theorem p_pos (hn : threshold ≤ N) (hr : r ∈ outer N)
    (hq : q ∈ sifted N r (primes r)) : 0 < N - r * q := by
  obtain ⟨hi, hs⟩ := mem_filter.mp hq
  have hle : r * q ≤ N := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (row_prime hr).pos).mp (mem_Ioc.mp hi).2
  have h₂ : 2 ∈ primes r := mem_filter.mpr ⟨mem_range.mpr (two_lt_row hn hr), Nat.prime_two⟩
  exact Nat.sub_pos_of_lt (hle.lt_of_ne fun he => (hs 2 h₂).2 (he ▸ Nat.ModEq.refl _))

theorem p_shape (hn : threshold ≤ N) (hr : r ∈ outer N)
    (hq : q ∈ sifted N r (primes r)) : remainder r (N - r * q) := by
  apply (remainder_iff (two_lt_row hn hr) ((Nat.sub_le N (r * q)).trans_lt (lt_cube hn hr))).mpr
  have hle : r * q ≤ N := (Nat.lt_of_sub_pos (p_pos hn hr hq)).le
  intro ℓ hp hd
  exact le_of_not_gt fun hl => ((mem_filter.mp hq).2 ℓ (mem_filter.mpr ⟨mem_range.mpr hl, hp⟩)).2
    ((Nat.modEq_iff_dvd' hle).mpr hd)

theorem p_one_or_two (hn : threshold ≤ N) (hr : r ∈ outer N)
    (hq : q ∈ sifted N r (primes r)) : N - r * q = 1 ∨ Two (N - r * q) := by
  rcases p_shape hn hr hq with h | ⟨hp, _⟩ | ⟨a, b, ha, hb, _, hab, he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr ⟨a, b, ha, hb, hab, he⟩)

/-- Prime arguments with the exact allowed factorizations of the second form. -/
def candidates (N r : ℕ) : Finset ℕ :=
  (N / r).primesLE.filter fun q => r < q ∧ remainder r (N - r * q)

theorem sifted_eq_candidates (hn : threshold ≤ N) (hr : r ∈ outer N) :
    sifted N r (primes r) = candidates N r := by
  ext q
  constructor
  · intro hq
    obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hu, q_prime hn hr hq⟩, hl, p_shape hn hr hq⟩
  · intro hq
    obtain ⟨hm, hl, hs⟩ := mem_filter.mp hq
    obtain ⟨hu, hp⟩ := Nat.mem_primesLE.mp hm
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hu⟩, ?_⟩
    intro ℓ hℓ
    obtain ⟨hi, hpr⟩ := mem_filter.mp hℓ
    have hlt := mem_range.mp hi
    constructor
    · exact fun h => (hlt.trans hl).ne ((Nat.prime_dvd_prime_iff_eq hpr hp).mp
        (Nat.modEq_zero_iff_dvd.mp h))
    · exact fun h => hlt.not_ge ((remainder_iff (two_lt_row hn hr)
        ((Nat.sub_le N (r * q)).trans_lt (lt_cube hn hr))).mp hs ℓ hpr h.dvd')

theorem card_sifted_le_pi (hn : threshold ≤ N) (hr : r ∈ outer N) :
    (sifted N r (primes r)).card ≤ (N / r).primeCounting - r.primeCounting := by
  rw [sifted_eq_candidates hn hr]
  have sub : candidates N r ⊆ (N / r).primesLE \ r.primesLE := by
    intro q hq
    obtain ⟨hm, hl, _⟩ := mem_filter.mp hq
    exact mem_sdiff.mpr ⟨hm, fun h => hl.not_ge (Nat.le_of_mem_primesLE h)⟩
  refine (card_le_card sub).trans ?_
  rcases le_total r (N / r) with h | h
  · rw [card_sdiff_of_subset (Nat.primesLE_mono h), Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  · rw [sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h)]
    exact Nat.zero_le _

/-- Keep the angular cut and discard the last possible strict argument. -/
def restricted (N r : ℕ) : Finset ℕ :=
  (candidates N r).filter fun q => r < N - r * q ∧ (q : ℝ) ^ b170 < r

/-- A row dividing N can only contribute the endpoint with prime remainder r. -/
theorem p_eq_of_dvd (hr : r ∈ outer N) (hd : r ∣ N) (hq : q ∈ Q16.Q N r) :
    N - r * q = r :=
  ((Nat.prime_dvd_prime_iff_eq (row_prime hr) (mem_filter.mp hq).2.2.2.1).mp
    (Nat.dvd_sub hd (dvd_mul_right r q))).symm

theorem row_bound (hn : threshold ≤ N) (hr : r ∈ outer N) :
    (Q16.Q N r).card ≤ (if r ∣ N then 0 else (restricted N r).card) + 1 := by
  let S := if r ∣ N then (∅ : Finset ℕ) else restricted N r
  have sub : Q16.Q N r ⊆ S ∪ {(N - 1) / r} := by
    intro q hq
    obtain ⟨_, _, hlt, _, hb⟩ := mem_filter.mp hq
    by_cases h : r < N - r * q
    · have hd : ¬ r ∣ N := fun he => h.ne' (p_eq_of_dvd hr he hq)
      apply mem_union_left
      rw [show S = restricted N r from ite_eq_right hd]
      refine mem_filter.mpr ⟨?_, h, hb⟩
      rw [← sifted_eq_candidates hn hr, U13.mem_sifted_iff hr (Subset.refl _) hq]
      exact fun he => h.asymm (mem_range.mp (mem_filter.mp he).1)
    · apply mem_union_right
      rw [mem_singleton]
      apply le_antisymm
      · rw [Nat.le_div_iff_mul_le (row_prime hr).pos, mul_comm]
        omega
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul (row_prime hr).pos, mul_comm, Nat.mul_succ]
        omega
  have hcard : S.card = if r ∣ N then 0 else (restricted N r).card := by
    unfold S
    split <;> rfl
  rw [← hcard]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_singleton]))

/-- Only nondivisor rows need a two-form estimate away from the endpoint. -/
theorem count_le_restricted (hn : threshold ≤ N) :
    (OffDiagonal.count N : ℝ) ≤
      (∑ r ∈ (U15.rows N).filter (fun r => ¬ r ∣ N), ((restricted N r).card : ℝ)) +
        H N / 10^100 := by
  rw [U15.count_eq, Nat.cast_sum, sum_filter]
  have h := sum_le_sum (s := U15.rows N) fun r hr => row_bound hn (mem_filter.mp hr).1
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, ite_not] at h' ⊢
  exact h'.trans (add_le_add le_rfl (Quadratic.rows_card hn))

theorem upper_of_restricted (hn : threshold ≤ N) {e : ℝ}
    (h : (∑ r ∈ (U15.rows N).filter (fun r => ¬ r ∣ N), ((restricted N r).card : ℝ)) ≤
      (Pricing.adjusted * Real.log (500000/349999) + e - 1/10^100) * H N) :
    Pricing.Upper N e := by
  unfold Pricing.Upper
  linarith only [count_le_restricted hn, h]

end Article169.V14
