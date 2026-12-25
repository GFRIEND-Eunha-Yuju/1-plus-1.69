import ThetaBase60
/-! Complete the two squares on a residue lattice before applying Poisson summation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane
open Real
namespace GoldbachBelowTwo.Hydra051.ThetaBase60
open SeedMeasure60
variable {q : ℕ} [NeZero q]

def AA (q : ℕ) (y : ℝ) : ℝ := (q : ℝ)^2 * y

def BB (q : ℕ) (y : ℝ) : ℝ := (q : ℝ)^2 / y

def aa (r : Res q) : ℝ := (r.1.val : ℝ) / q

def bb (r : Res q) (x : ℝ) (n : ℤ) : ℝ :=
  ((r.2.val : ℝ) + ((r.1.val : ℝ) + (q : ℝ) * n) * x) / q

/-- The second Gaussian shift depends on the first integer coordinate. -/
theorem square (r : Res q) (z : ℍ) (n m : ℤ) :
    form z ((r.1.val : ℤ) + (q : ℤ) * n, (r.2.val : ℤ) + (q : ℤ) * m) =
      ((n : ℝ) + aa r)^2 * AA q z.im + ((m : ℝ) + bb r z.re n)^2 * BB q z.im := by
  have hform (a b : ℤ) : form z (a, b) =
      (((a : ℝ) * z.re + (b : ℝ))^2 + ((a : ℝ) * z.im)^2) / z.im := by
    unfold form
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq, Complex.mul_re, Complex.mul_im]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hy := z.im_pos
  rw [hform]
  unfold aa bb AA BB
  push_cast
  field_simp
  ring

/-- The two Gaussian normalizations give exactly the residue of the lattice. -/
theorem rootAB (q : ℕ) [NeZero q] {y : ℝ} (hy : 0 < y) :
    (√(AA q y) * √(BB q y))⁻¹ = res q := by
  have ha : 0 ≤ AA q y := mul_nonneg (sq_nonneg _) hy.le
  have hab : AA q y * BB q y = ((q : ℝ)^2)^2 := by
    unfold AA BB
    field_simp
  rw [← Real.sqrt_mul ha, hab, Real.sqrt_sq (sq_nonneg _), res, one_div]

#print axioms square
#print axioms rootAB
end GoldbachBelowTwo.Hydra051.ThetaBase60
