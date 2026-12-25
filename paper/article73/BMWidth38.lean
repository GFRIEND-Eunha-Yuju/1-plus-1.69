import EndJournal37

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Hydra051.Bridge38

/-- The translations satisfying the cusp congruence are exactly the multiples
of the positive width, including when the lower entry is zero. -/
theorem width_dvd (q : ℕ) (hq : 0 < q) (c : ℤ) :
    ∃ w : ℤ, 0 < w ∧ ∀ j : ℤ, (q : ℤ) ∣ c^2 * j ↔ w ∣ j := by
  obtain ⟨w, hw⟩ := gcd_dvd_left (q : ℤ) (c^2)
  have hn : gcd (q : ℤ) (c^2) * w ≠ 0 := by
    rw [← hw]
    positivity
  obtain ⟨hg, hw0⟩ := mul_ne_zero_iff.mp hn
  refine ⟨|w|, abs_pos.mpr hw0, fun j => ?_⟩
  calc
    (q : ℤ) ∣ c^2 * j ↔ (q : ℤ) ∣ gcd (q : ℤ) (c^2) * j := dvd_gcd_mul_iff_dvd_mul.symm
    _ ↔ gcd (q : ℤ) (c^2) * w ∣ gcd (q : ℤ) (c^2) * j := by rw [← hw]
    _ ↔ w ∣ j := mul_dvd_mul_iff_left hg
    _ ↔ |w| ∣ j := (abs_dvd w j).symm

#print axioms width_dvd

end GoldbachBelowTwo.Hydra051.Bridge38
