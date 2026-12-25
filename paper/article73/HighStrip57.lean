import GoldbachBelowTwo.External.V7Port.Spectral.Statements

/-! R57. Separation in the open high strip and uniqueness of an integral translate
in a half-open horizontal interval. No assumption on the source of the matrix. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped UpperHalfPlane
open GoldbachBelowTwo.V7Port.Spectral

namespace GoldbachBelowTwo.Hydra051.HighStrip57

/-- Above height `1 / q`, a lower-left entry of absolute value at least `q`
sends the point strictly below that height. -/
theorem im_smul_lt {q : ℝ} {M : SL2R} {w : ℍ} (hq : 1 ≤ q)
    (hc : q ≤ |ent M 1 0|) (hw : 1 / q < w.im) : (M • w).im < 1 / q := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ M
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hy : 1 < w.im * q := (div_lt_iff₀ hq0).mp hw
  have hd : w.im * q < Complex.normSq (UpperHalfPlane.denom g w) := by
    calc
      w.im * q < (w.im * q) ^ 2 := by nlinarith only [hy]
      _ ≤ (g 1 0 * w.im) ^ 2 := by
        change _ ≤ (ent M 1 0 * w.im) ^ 2
        rw [← sq_abs (ent M 1 0 * w.im), abs_mul, abs_of_pos w.im_pos, mul_comm w.im q]
        exact pow_le_pow_left₀ (mul_nonneg hq0.le w.im_pos.le)
          (mul_le_mul_of_nonneg_right hc w.im_pos.le) 2
      _ ≤ _ := UpperHalfPlane.c_mul_im_sq_le_normSq_denom g w
  have hd0 := (mul_pos w.im_pos hq0).trans hd
  rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
    Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul]
  exact (div_lt_div_iff₀ hd0 hq0).mpr (by rw [one_mul]; exact hd)

/-- Only a pointwise translation identity is needed, not a matrix normal form. -/
theorem smul_eq_of_translation {M : SL2R} {w : ℍ}
    (ht : ∃ k : ℤ, M • w = (k : ℝ) +ᵥ w)
    (hw : w.re ∈ Set.Ioc (0 : ℝ) 1) (hm : (M • w).re ∈ Set.Ioc (0 : ℝ) 1) :
    M • w = w := by
  obtain ⟨k, hk⟩ := ht
  rw [hk, UpperHalfPlane.vadd_re] at hm
  have hlo : (-1 : ℝ) < k := by linarith only [hw.2, hm.1]
  have hhi : (k : ℝ) < 1 := by linarith only [hw.1, hm.2]
  have h₀ : (-1 : ℤ) < k := by exact_mod_cast hlo
  have h₁ : k < 1 := by exact_mod_cast hhi
  have hk0 : k = 0 := by omega
  simpa [hk0] using hk

#print axioms im_smul_lt
#print axioms smul_eq_of_translation

end GoldbachBelowTwo.Hydra051.HighStrip57
