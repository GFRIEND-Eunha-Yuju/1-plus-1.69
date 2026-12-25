import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Data.PNat.Defs

/-! Dilation and sign of the lattice summand, and the Dirichlet series at the
original modulus. No primitivity of the vector or of the character is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane
open DirichletCharacter
namespace GoldbachBelowTwo.Hydra051.ScalePair60

/-- The real nonnegative base is raised to the principal complex power. -/
def f (z : ℍ) (s : ℂ) (v : ℤ × ℤ) : ℂ :=
  ((z.im : ℂ) / (↑‖(v.1 : ℂ) * (z : ℂ) + v.2‖ ^ 2 : ℂ)) ^ s

lemma f_ofReal (z : ℍ) (s : ℂ) (v : ℤ × ℤ) :
    f z s v = ((↑(z.im / ‖(v.1 : ℂ) * (z : ℂ) + v.2‖ ^ 2) : ℂ) ^ s) := by
  rw [f, Complex.ofReal_div, Complex.ofReal_pow]

/-- A positive content contributes exactly the factor `n ^ (2*s)` downstairs.
In particular the zero vector causes no exception, even at `s = 0`. -/
theorem f_smul (z : ℍ) (s : ℂ) (v : ℤ × ℤ) {n : ℕ} (hn : 0 < n) :
    f z s (n • v) = f z s v / (n : ℂ) ^ (2 * s) := by
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hv : ((n • v).1 : ℂ) * (z : ℂ) + (n • v).2 =
      (n : ℂ) * ((v.1 : ℂ) * (z : ℂ) + v.2) := by
    change (↑(n • v.1) : ℂ) * (z : ℂ) + ↑(n • v.2) = _
    rw [nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      mul_add, mul_assoc]
  rw [f_ofReal, f_ofReal, hv, norm_mul, Complex.norm_natCast, mul_pow, mul_comm ((n : ℝ)^2),
    div_mul_eq_div_div, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (div_nonneg z.im_pos.le (sq_nonneg _)) (sq_nonneg _),
    sq (n : ℝ), Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg n),
    Complex.ofReal_natCast, two_mul, Complex.cpow_add _ _ hc]

/-- Coordinate form for parametrizations using integer multiplication. -/
theorem f_mul (z : ℍ) (s : ℂ) (v : ℤ × ℤ) {n : ℕ} (hn : 0 < n) :
    f z s ((n : ℤ) * v.1, (n : ℤ) * v.2) = f z s v / (n : ℂ) ^ (2 * s) := by
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  exact f_smul z s v hn

theorem f_neg (z : ℍ) (s : ℂ) (v : ℤ × ℤ) : f z s (-v) = f z s v := by
  have hv : ((-v).1 : ℂ) * (z : ℂ) + (-v).2 = -((v.1 : ℂ) * (z : ℂ) + v.2) := by
    change (↑(-v.1) : ℂ) * (z : ℂ) + ↑(-v.2) = _
    rw [Int.cast_neg, Int.cast_neg, neg_mul, neg_add]
  rw [f, f, hv, norm_neg]

variable {q : ℕ} [NeZero q]

/-- Remove the zero index of `LSeries.term` before expanding the term. This also
works at modulus one, without requiring that the character vanish at zero. -/
theorem hasSum_LFunction_pos (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : {n : ℕ // 0 < n} ↦ χ (n.val : ZMod q) / (n.val : ℂ) ^ (2 * s))
      (LFunction χ (2 * s)) := by
  have h2 : 1 < (2 * s).re := by rw [two_mul, Complex.add_re]; linarith
  let a : ℕ → ℂ := fun n ↦ χ (n : ZMod q)
  have h : HasSum (LSeries.term a (2 * s)) (LFunction χ (2 * s)) := by
    rw [LFunction_eq_LSeries χ h2]
    exact (DirichletCharacter.LSeriesSummable_of_one_lt_re χ h2).LSeriesHasSum
  have hsub : Function.support (LSeries.term a (2 * s)) ⊆ Set.Ioi (0 : ℕ) := by
    intro n hn
    exact Nat.pos_of_ne_zero (by rintro rfl; exact hn (LSeries.term_zero a _))
  refine ((hasSum_subtype_iff_of_support_subset hsub).mpr h).congr_fun fun n ↦ ?_
  exact (LSeries.term_of_ne_zero (Nat.ne_of_gt n.property) a (2 * s)).symm

/-- The same sum in positive-natural notation. -/
theorem hasSum_LFunction (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ+ ↦ χ (n.val : ZMod q) / (n.val : ℂ) ^ (2 * s))
      (LFunction χ (2 * s)) :=
  hasSum_LFunction_pos χ hs

#print axioms f_smul
#print axioms f_mul
#print axioms f_neg
#print axioms hasSum_LFunction_pos
#print axioms hasSum_LFunction
end GoldbachBelowTwo.Hydra051.ScalePair60
