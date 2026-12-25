import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! R57. Exchange of a countable family of twofold covers of the upper half-plane. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace GoldbachBelowTwo.Hydra051.Exchange57

/-- The two cuts impose `z ∈ D` and `a • z ∈ D`, respectively. -/
private def cell (D : Set ℍ) (a : GL (Fin 2) ℝ) (f : ℍ → ℝ≥0∞) (z : ℍ) : ℝ≥0∞ :=
  D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a • z) * D.indicator f z

private lemma measurable_cell {D : Set ℍ} (hd : MeasurableSet D) (a : GL (Fin 2) ℝ)
    {f : ℍ → ℝ≥0∞} (hf : Measurable f) : Measurable (cell D a f) := by
  have hχ : Measurable (D.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator hd
  exact (hχ.comp (measurePreserving_smul a (volume : Measure ℍ)).measurable).mul (hf.indicator hd)

/-- Change variables on the whole plane, interchanging the cuts without boundary assumptions. -/
private lemma swap_cell {D : Set ℍ} (hd : MeasurableSet D) {a b : GL (Fin 2) ℝ}
    (hinv : ∀ z : ℍ, b • (a • z) = z) {f g : ℍ → ℝ≥0∞} (hg : Measurable g)
    (hx : ∀ z, f z = g (a • z)) :
    (∫⁻ z, cell D a f z) = ∫⁻ z, cell D b g z := by
  have hp := measurePreserving_smul a (volume : Measure ℍ)
  rw [← hp.lintegral_comp (measurable_cell hd b hg)]
  apply lintegral_congr
  intro z
  unfold cell
  rw [hinv z]
  by_cases hz : z ∈ D <;> by_cases ha : a • z ∈ D <;> simp [hz, ha, hx z]

/-- The row multiplicity is needed only almost everywhere, separately for each row. -/
private lemma sum_cells {I J : Type} [Fintype I] [Countable J] {D : Set ℍ}
    (hd : MeasurableSet D) (A : I × J → GL (Fin 2) ℝ)
    (hcount : ∀ i, ∀ᵐ z : ℍ, ∑' j, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A (i, j) • z) = 2)
    (F : I → ℍ → ℝ≥0∞) (hf : ∀ i, Measurable (F i)) :
    (∑' t : I × J, ∫⁻ z, cell D (A t) (F t.1) z) = 2 * ∑ i, ∫⁻ z in D, F i z := by
  rw [tsum_prod', tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← lintegral_tsum (f := fun j : J ↦ cell D (A (i, j)) (F i))
    (fun j ↦ (measurable_cell hd (A (i, j)) (hf i)).aemeasurable),
    ← lintegral_indicator hd (F i), ← lintegral_const_mul 2 ((hf i).indicator hd)]
  apply lintegral_congr_ae
  filter_upwards [hcount i] with z hz
  simp only [cell, ENNReal.tsum_mul_right, hz]

/-- Paired changes of variables preserve the total mass, including infinite mass. -/
theorem balance {I J : Type} [Fintype I] [Countable J] {D : Set ℍ} (hd : MeasurableSet D)
    (A : I × J → GL (Fin 2) ℝ) (e : Equiv.Perm (I × J))
    (hinv : ∀ t z, A (e t) • (A t • z) = (z : ℍ))
    (hcount : ∀ i, ∀ᵐ z : ℍ, ∑' j, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (A (i, j) • z) = 2)
    (F G : I → ℍ → ℝ≥0∞) (hf : ∀ i, Measurable (F i)) (hg : ∀ i, Measurable (G i))
    (hx : ∀ t z, F t.1 z = G (e t).1 (A t • z)) :
    (∑ i, ∫⁻ z in D, F i z) = ∑ i, ∫⁻ z in D, G i z := by
  apply (ENNReal.mul_right_inj (show (2 : ℝ≥0∞) ≠ 0 from two_ne_zero) ENNReal.ofNat_ne_top).mp
  rw [← sum_cells hd A hcount F hf, ← sum_cells hd A hcount G hg]
  calc
    _ = ∑' t : I × J, ∫⁻ z, cell D (A (e t)) (G (e t).1) z :=
      tsum_congr fun t ↦ swap_cell hd (hinv t) (hg (e t).1) (hx t)
    _ = _ := e.tsum_eq (fun t ↦ ∫⁻ z, cell D (A t) (G t.1) z)

#check balance
#print axioms balance

end GoldbachBelowTwo.Hydra051.Exchange57
