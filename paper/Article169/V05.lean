import Article169.Quadratic

/-! Endpoint errors for residue classes in the quadratic upper sieve. -/

namespace Article169.V05
open Finset
open scoped Classical

variable {d N r ℓ : ℕ}

/-- The two endpoint rounding errors enter with opposite signs. -/
theorem modEq_Ioc_error (hd : 0 < d) (a b c : ℕ) :
    |(((Ioc a b).filter fun n => n ≡ c [MOD d]).card : ℝ) -
      ((b - a : ℕ) : ℝ) / d| < 1 := by
  by_cases hab : a ≤ b
  · let x := ((a : ℚ) - c) / d
    let y := ((b : ℚ) - c) / d
    have hxy : x ≤ y := by
      unfold x y
      gcongr
    have hc := Nat.Ioc_filter_modEq_card a b hd c
    rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hxy))] at hc
    have hq := congrArg (Int.cast : ℤ → ℚ) hc
    push_cast at hq
    have err : |(((Ioc a b).filter fun n => n ≡ c [MOD d]).card : ℚ) -
        ((b - a : ℕ) : ℚ) / d| < 1 := by
      rw [hq, Nat.cast_sub hab, show ((b : ℚ) - a) / d = y - x by
        unfold x y
        ring]
      change |(⌊y⌋ : ℚ) - ⌊x⌋ - (y - x)| < 1
      rw [abs_lt]
      constructor <;> linarith only [Int.floor_le x, Int.floor_le y,
        Int.lt_floor_add_one x, Int.lt_floor_add_one y]
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
      using (Rat.cast_lt (K := ℝ)).2 err
  · have hba := (lt_of_not_ge hab).le
    simp [Ioc_eq_empty_of_le hba, Nat.sub_eq_zero_of_le hba]

/-- For any set of representatives in [0, d), charge at most one per class.
Natural subtraction also covers empty intervals. -/
theorem classes_Ioc_error (hd : 0 < d) {S : Finset ℕ} (hS : S ⊆ range d) (a b : ℕ) :
    |(((Ioc a b).filter fun n => n % d ∈ S).card : ℝ) -
      ((b - a : ℕ) : ℝ) * S.card / d| ≤ S.card := by
  have main : ((b - a : ℕ) : ℝ) * S.card / d =
      ∑ _ ∈ S, ((b - a : ℕ) : ℝ) / d := by
    rw [sum_const, nsmul_eq_mul]
    ring
  rw [← sum_card_fiberwise_eq_card_filter (Ioc a b) S (fun n => n % d),
    Nat.cast_sum, main, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, (1 : ℝ) := by
      refine sum_le_sum fun c hc => ?_
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (hS hc))]
        using (modEq_Ioc_error hd a b c).le
    _ = _ := by simp

/-- A common multiple of all the local moduli suffices for periodicity. -/
theorem hit_Ioc_error (N r : ℕ) {t : Finset ℕ} (hd : 0 < d)
    (ht : ∀ p ∈ t, p ∣ d) (a b : ℕ) :
    |(((Ioc a b).filter fun n => Quadratic.hit N r n t).card : ℝ) -
      ((b - a : ℕ) : ℝ) * ((range d).filter fun n => Quadratic.hit N r n t).card / d| ≤
        ((range d).filter fun n => Quadratic.hit N r n t).card := by
  let S := (range d).filter fun n => Quadratic.hit N r n t
  have periodic (n : ℕ) : n % d ∈ S ↔ Quadratic.hit N r n t := by
    unfold S
    rw [mem_filter, mem_range, and_iff_right (Nat.mod_lt n hd)]
    unfold Quadratic.hit
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    have e := (Nat.mod_modEq n d).of_dvd (ht p hp)
    exact or_congr (e.dvd_iff dvd_rfl)
      ⟨fun h => (e.mul_left r).symm.trans h, fun h => (e.mul_left r).trans h⟩
  have h := classes_Ioc_error hd (S := S) (filter_subset _ _) a b
  simp_rw [periodic] at h
  exact h

/-- U14 gives exactly two classes for a prime away from N * r. -/
theorem hit_singleton_Ioc_error (hp : ℓ.Prime) (hn : ¬ ℓ ∣ N * r) (a b : ℕ) :
    |(((Ioc a b).filter fun n => Quadratic.hit N r n {ℓ}).card : ℝ) -
      ((b - a : ℕ) : ℝ) * 2 / ℓ| ≤ 2 := by
  have h := hit_Ioc_error N r (t := {ℓ}) hp.pos (by simp) a b
  rw [Quadratic.local_size hp hn, Nat.cast_ofNat] at h
  exact h

/-- Specialization to the strict sector used by the quadratic form. -/
theorem overlap_singleton_error (hp : ℓ.Prime) (hn : ¬ ℓ ∣ N * r) :
    |(Quadratic.overlap N r {ℓ} : ℝ) - ((N / r - r : ℕ) : ℝ) * 2 / ℓ| ≤ 2 :=
  hit_singleton_Ioc_error hp hn r (N / r)

end Article169.V05
