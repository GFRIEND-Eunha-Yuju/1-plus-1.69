import ThetaBase60
import NormSum60

/-! Positivity and powers of the quadratic form on each nonzero residue fibre. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane
namespace GoldbachBelowTwo.Hydra051.ThetaBase60
open SeedMeasure60
variable {q : ℕ} [NeZero q]

/-- Even the zero residue fibre excludes the zero vector by definition of `Rows`. -/
theorem lam_pos (r : Res q) (z : ℍ) (v : Rows r) : 0 < lam r z v := by
  unfold lam form
  refine div_pos (pow_pos (norm_pos_iff.mpr ?_) 2) z.im_pos
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, Complex.zero_im] at hi
  have ha : v.val.val.1 = 0 :=
    Int.cast_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right z.im_pos.ne')
  have hb : v.val.val.2 = 0 := by simpa [ha] using h
  exact v.val.property (Prod.ext ha hb)

/-- Positive real bases make inversion compatible with the principal complex power. -/
theorem lam_pow (r : Res q) (z : ℍ) (v : Rows r) (s : ℂ) :
    (lam r z v : ℂ) ^ (-s) = ScalePair60.f z s v.val.val := by
  rw [Complex.cpow_neg, ← Complex.inv_cpow_ofReal_nonneg (lam_pos r z v).le,
    ← Complex.ofReal_inv, lam, form, inv_div, ScalePair60.f_ofReal]

/-- Restrict the absolutely summable lattice series to one fibre and take norms. -/
theorem lam_sum (r : Res q) (z : ℍ) (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun v : Rows r ↦ lam r z v ^ (-σ)) := by
  have h : Summable (fun v : Rows r ↦ ScalePair60.f z (σ : ℂ) v.val.val) :=
    (NormSum60.summable_nonzero z (s := (σ : ℂ)) hσ).comp_injective Subtype.val_injective
  refine h.norm.congr fun v ↦ ?_
  rw [← lam_pow r z v, Complex.norm_cpow_eq_rpow_re_of_pos (lam_pos r z v),
    Complex.neg_re, Complex.ofReal_re]

#print axioms lam_pos
#print axioms lam_pow
#print axioms lam_sum

end GoldbachBelowTwo.Hydra051.ThetaBase60
