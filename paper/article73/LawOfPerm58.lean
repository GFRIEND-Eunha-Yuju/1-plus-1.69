import Law57
import HydraJoint051
import ReturnTwo57
import Interior57
import Exchange57
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! R58. A permutation of the paired sheets gives the law for the original area. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace GoldbachBelowTwo.Hydra051.Hecke57

/-- The permutation need not be an involution: only its paired products must act trivially.
The two returns count the matrices of both signs, not their projective classes. -/
theorem law_of_perm {p q : ℕ} (hq : 1 ≤ q) (M : Slot p → GL (Fin 2) ℝ) (Z : GL (Fin 2) ℝ)
    (hz : ∀ z : ℍ, Z • z = z) (e : Equiv.Perm (Slot p × GG q))
    (he : ∀ t, ((e t).2.val : GL (Fin 2) ℝ) * M (e t).1 *
      ((t.2.val : GL (Fin 2) ℝ) * M t.1) = Z) : Law q (areaAt q) M Z := by
  intro F G hf hg hx
  have inj : Function.Injective (fun g : SL(2,ℤ) ↦ fun i j : Fin 2 ↦ g i j) := by
    intro a b hab
    ext i j
    exact congrFun (congrFun hab i) j
  letI : Countable SL(2,ℤ) := inj.countable
  let D : Set ℍ := ⋃ a ∈ repsAt q, (fun w : ℍ ↦ a • w) '' ModularGroup.fd
  have hd : MeasurableSet D := by
    refine (repsAt q).measurableSet_biUnion fun a _ ↦ ?_
    exact (measurableEmbedding_const_smul (a : GL (Fin 2) ℝ)).measurableSet_image'
      ModularGroup.isClosed_fd.measurableSet
  let A (t : Slot p × GG q) : GL (Fin 2) ℝ := (t.2.val : GL (Fin 2) ℝ) * M t.1
  have hinv (t : Slot p × GG q) (z : ℍ) : A (e t) • (A t • z) = z := by
    rw [← mul_smul, show A (e t) * A t = Z from he t, hz]
  have hcount (i : Slot p) : ∀ᵐ z : ℍ,
      ∑' γ : GG q, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A (i, γ) • z) = 2 := by
    have ht := ReturnTwo57.two (repsAt_ok hq) Interior57.fd_ae
    simp only [A, mul_smul]
    exact (measurePreserving_smul (M i) (volume : Measure ℍ)).quasiMeasurePreserving.ae ht
  refine Exchange57.balance hd A e hinv hcount F G hf hg ?_
  intro t z
  -- Move the leftmost group element across the paired product, without commuting Z.
  have hi : (((e t).2⁻¹).val : GL (Fin 2) ℝ) = ((e t).2.val : GL (Fin 2) ℝ)⁻¹ :=
    map_inv (Matrix.SpecialLinearGroup.mapGL ℝ) (e t).2.val
  have hδ : M (e t).1 * ((t.2.val : GL (Fin 2) ℝ) * M t.1) =
      (((e t).2⁻¹).val : GL (Fin 2) ℝ) * Z := by
    rw [hi, ← he t, mul_assoc ((e t).2.val : GL (Fin 2) ℝ) (M (e t).1), inv_mul_cancel_left]
  unfold A
  rw [mul_smul]
  exact hx t.1 (e t).1 t.2 (e t).2⁻¹ hδ z

#check law_of_perm
#print axioms law_of_perm

end GoldbachBelowTwo.Hydra051.Hecke57
