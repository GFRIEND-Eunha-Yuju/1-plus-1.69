import MatrixGL58
import ForumPrime40

/-! The two prime Hecke charts as a sum of mathlib's raw GL₂ slashes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups ModularForm
open GoldbachBelowTwo.V7Port.Spectral Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Hecke57

variable {p : ℕ}

private lemma pack_pos (hp : p.Prime) (i : Slot p) : 0 < (mat hp i).det.val := by
  rw [mat_det]
  exact_mod_cast hp.pos

private lemma pack_none (hp : p.Prime) (z : ℍ) :
    mat hp none • z = affineMap p 0 1 z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (pack_pos hp none), coe_affine hp.pos Nat.one_pos]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, mat_val, rep]

private lemma pack_some (hp : p.Prime) (j : Fin p) (z : ℍ) :
    mat hp (some j) • z = affineMap 1 j.val p z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (pack_pos hp (some j)), coe_affine Nat.one_pos hp.pos]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, mat_val, rep]

/-- The determinant factor is p^(k-1) before scaling. The translated charts
have denominator p, whereas the dilation chart has denominator one. -/
theorem pack (hp : p.Prime) (k : ℤ) (f : ℍ → ℂ) :
    Forum40.doubleCoset k p f =
      (((p : ℝ) ^ (1 - (k : ℝ)/2) : ℝ) : ℂ) • ∑ i : Slot p, (f ∣[k] mat hp i) := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have detScale : (((p : ℝ) ^ (1 - (k : ℝ)/2) : ℝ) : ℂ) * ((p : ℝ) : ℂ) ^ (k - 1) =
      (((p : ℝ) ^ ((k : ℝ)/2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Real.rpow_intCast, ← Real.rpow_add h,
      Int.cast_sub, Int.cast_one, show 1 - (k : ℝ)/2 + (k - 1) = k/2 by ring]
  have denScale : (((p : ℝ) ^ ((k : ℝ)/2) : ℝ) : ℂ) * ((p : ℝ) : ℂ) ^ (-k) =
      (((p : ℝ) ^ (-(k : ℝ)/2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Real.rpow_intCast, ← Real.rpow_add h,
      Int.cast_neg, show (k : ℝ)/2 + -k = -k/2 by ring]
  funext z
  have scaled (i : Slot p) :
      (((p : ℝ) ^ (1 - (k : ℝ)/2) : ℝ) : ℂ) * (f ∣[k] mat hp i) z =
      ((((p : ℝ) ^ ((k : ℝ)/2) : ℝ) : ℂ) * UpperHalfPlane.denom (mat hp i) z ^ (-k)) *
        f (mat hp i • z) := by
    rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos (pack_pos hp i),
      ContinuousAlgEquiv.refl_apply, mat_det, abs_of_pos h, ← detScale]
    ac_rfl
  rw [Forum40.doubleCoset, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fintype.sum_option,
    ← Fin.sum_univ_eq_sum_range (fun b => f (affineMap 1 b p z)) p, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · have hd : UpperHalfPlane.denom (mat hp none) z = 1 := by
      simp [UpperHalfPlane.denom, mat_val, rep]
    rw [scaled, hd, one_zpow, mul_one, pack_none]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hd : UpperHalfPlane.denom (mat hp (some j)) z = ((p : ℝ) : ℂ) := by
      simp [UpperHalfPlane.denom, mat_val, rep]
    rw [scaled, hd, denScale, pack_some]

/-- At weight zero the normalized operator is the unweighted sum of pullbacks. -/
theorem pack_zero (hp : p.Prime) (f : ℍ → ℂ) (z : ℍ) :
    Forum40.doubleCoset 0 p f z = ∑ i : Slot p, f (mat hp i • z) := by
  rw [Forum40.doubleCoset, Fintype.sum_option,
    ← Fin.sum_univ_eq_sum_range (fun b => f (affineMap 1 b p z)) p]
  simp [pack_none, pack_some]

#print axioms pack
#print axioms pack_zero
end GoldbachBelowTwo.Hydra051.Hecke57
