import EKBlockTransfer051
import RayInvert051

/-! # Regularity and two-ray inversion on the actual joint Maaß span

Only the rows selected by the two finite sets are needed. Their spectral
parameters may differ; the argument does not assert an eigen-equation on
an arbitrary span. The `BasisAt` wrappers use just its `cusp` projection.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups ContDiff
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
open RaySum

variable {T F : Maa} {s t : Finset ℕ} {z : ℕ} {K L : HolData}

/-- The full integral Gamma-zero invariance and open-chart smoothness are
preserved by linear combinations, without any choice of row coordinates. -/
theorem span_invariant_smooth
    (hT : ∀ i ∈ s, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i))
    (hF : ∀ i ∈ t, ∃ κ : ℂ, IsMaassCuspForm z κ (F.form i))
    {w : ℍ → ℂ} (hw : w ∈ space T F s t) :
    (∀ γ ∈ CongruenceSubgroup.Gamma0 z, ∀ y : ℍ, w (γ • y) = w y) ∧
    ContDiffOn ℝ ∞ (↑ₕ w) UpperHalfPlane.upperHalfPlaneSet := by
  unfold space at hw
  induction hw using Submodule.span_induction with
  | mem v hv =>
    rcases hv with (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨_, hi⟩ := hT i.val i.property
      exact ⟨hi.invariant, hi.smooth⟩
    · obtain ⟨_, hi⟩ := hF i.val i.property
      exact ⟨hi.invariant, hi.smooth⟩
  | zero =>
    refine ⟨fun _ _ _ ↦ rfl, ?_⟩
    change ContDiffOn ℝ ∞ (fun _ : ℂ ↦ (0 : ℂ)) _
    exact contDiffOn_const
  | add u v _ _ hu hv =>
    refine ⟨?_, hu.2.add hv.2⟩
    intro γ hγ y
    simp only [Pi.add_apply, hu.1 γ hγ, hv.1 γ hγ]
  | smul c u _ hu =>
    refine ⟨?_, hu.2.const_smul c⟩
    intro γ hγ y
    simp only [Pi.smul_apply, hu.1 γ hγ]

/-- The two fields in the real-action API, for each actual span element. -/
theorem span_regular_of_rows
    (hT : ∀ i ∈ s, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i))
    (hF : ∀ i ∈ t, ∃ κ : ℂ, IsMaassCuspForm z κ (F.form i))
    (w : space T F s t) :
    (∀ y : ℍ, w.val (rayGamma z • y) = w.val y) ∧
    (∀ y : ℍ, DifferentiableAt ℝ (↑ₕ w.val) (y : ℂ)) := by
  obtain ⟨hinv, hs⟩ := span_invariant_smooth hT hF w.property
  refine ⟨?_, diff_of_smooth hs⟩
  intro y
  rw [rayGamma_eq_rayMatrix, hinv _ (Calibration.rayMatrix_mem z)]

/-- No positivity of the level, fibre fullness or expansion input is required. -/
theorem span_regular (hT : (table T K).BasisAt z) (hF : (table F L).BasisAt z)
    (w : space T F s t) :
    (∀ y : ℍ, w.val (rayGamma z • y) = w.val y) ∧
    (∀ y : ℍ, DifferentiableAt ℝ (↑ₕ w.val) (y : ℂ)) :=
  span_regular_of_rows (fun i _ ↦ ⟨_, hT.cusp i⟩) (fun i _ ↦ ⟨_, hF.cusp i⟩) w

/-- The horizontal derivative is the concrete `RaySum.dx`, not a new witness. -/
theorem span_inversion_of_rows (hz : 0 < z)
    (hT : ∀ i ∈ s, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i))
    (hF : ∀ i ∈ t, ∃ κ : ℂ, IsMaassCuspForm z κ (F.form i))
    (w : space T F s t) : Inversion hz w.val (dx w.val) := by
  obtain ⟨hi, hd⟩ := span_regular_of_rows hT hF w
  exact inversion_of_mobius hz hi hd

/-- Two-ray inversion from the two actual books, with possibly different `HolData`. -/
theorem span_inversion (hz : 0 < z) (hT : (table T K).BasisAt z)
    (hF : (table F L).BasisAt z) (w : space T F s t) : Inversion hz w.val (dx w.val) := by
  obtain ⟨hi, hd⟩ := span_regular hT hF w
  exact inversion_of_mobius hz hi hd

#print axioms span_invariant_smooth
#print axioms span_regular_of_rows
#print axioms span_regular
#print axioms span_inversion_of_rows
#print axioms span_inversion

end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
