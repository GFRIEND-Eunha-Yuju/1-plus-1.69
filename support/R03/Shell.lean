import JournalFinal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17

open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace Independent

open EKUnique (box squareCol)

/-- Restrict first to strictly positive parameters. The box at U = 1 has zero mass. -/
theorem shell_restrict (U : ℝ) :
    plusMeasure.restrict (box Complex.ofReal U) = volume.restrict (Ioc 0 (U - 1)) := by
  rw [plusMeasure, Measure.restrict_restrict' measurableSet_Ioi]
  congr 1
  ext t
  simp only [mem_inter_iff, box, mem_ofPred_eq, Complex.ofReal_re, mem_Ioi, mem_Ioc]
  constructor
  · rintro ⟨hb, ht⟩
    rw [abs_of_pos ht] at hb
    exact ⟨ht, by linarith⟩
  · rintro ⟨ht, hb⟩
    rw [abs_of_pos ht]
    exact ⟨by linarith, ht⟩

/-- Fold the two halves of a real interval with no loss in the integral. -/
theorem shell_fold {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hf : IntegrableOn f (Icc (-r) r)) :
    IntegrableOn f (Ioc 0 r) ∧ IntegrableOn (fun t ↦ f (-t)) (Ioc 0 r) ∧
    IntegrableOn (fun t ↦ f t + f (-t)) (Ioc 0 r) ∧
    (∫ t in Ioc 0 r, f t + f (-t)) = ∫ t in Icc (-r) r, f t := by
  have hp : IntegrableOn f (Ioc 0 r) :=
    hf.mono_set fun _ ht ↦ ⟨(neg_nonpos.mpr hr).trans ht.1.le, ht.2⟩
  have hn : IntegrableOn f (Ioc (-r) 0) :=
    hf.mono_set fun _ ht ↦ ⟨ht.1.le, ht.2.trans hr⟩
  have hc : IntegrableOn f (Ico (-r) 0) :=
    hf.mono_set fun _ ht ↦ ⟨ht.1, ht.2.le.trans hr⟩
  have he : (Neg.neg : ℝ → ℝ) ⁻¹' Ico (-r) 0 = Ioc 0 r := by
    ext t
    simp [and_comm]
  have hm : MeasurePreserving (Neg.neg : ℝ → ℝ) (volume.restrict (Ioc 0 r))
      (volume.restrict (Ico (-r) 0)) := by
    rw [← he]
    exact (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Ico
  have hneg : IntegrableOn (fun t ↦ f (-t)) (Ioc 0 r) :=
    (hm.integrable_comp hc.1).mpr hc
  have hi : (∫ t in Ioc 0 r, f (-t)) = ∫ t in Ico (-r) 0, f t :=
    hm.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
  refine ⟨hp, hneg, hp.add hneg, ?_⟩
  rw [integral_add hp hneg, hi, integral_Ico_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hr) hr,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hn hp, add_comm]

variable {I J : Type} [Fintype I] [Fintype J] {C : ℝ}

private theorem shell_nonneg (L : ℝ → I → ℂ) (t : ℝ) : 0 ≤ squareCol L t :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Use the unshifted radius U for the hypothesis, even when U - 1 is below one. -/
theorem shellWindow (L : ℝ → I → ℂ)
    (hw : ∀ V : ℝ, 1 ≤ V → IntegrableOn (squareCol L) (Icc (-V) V) ∧
      (∫ t in Icc (-V) V, squareCol L t) ≤ C * V ^ 2) :
    ∀ U : ℝ, 1 ≤ U →
      IntegrableOn (fun t ↦ squareCol L t + squareCol L (-t)) (box Complex.ofReal U) plusMeasure ∧
      (∫ t in box Complex.ofReal U, squareCol L t + squareCol L (-t) ∂plusMeasure) ≤ C * U ^ 2 := by
  intro U hU
  obtain ⟨hi, hb⟩ := hw U hU
  have hs : Icc (-(U - 1)) (U - 1) ⊆ Icc (-U) U :=
    Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨_, _, hsum, heq⟩ := shell_fold (sub_nonneg.mpr hU) (hi.mono_set hs)
  unfold IntegrableOn
  rw [shell_restrict]
  refine ⟨hsum, heq.le.trans (le_trans ?_ hb)⟩
  exact integral_mono_measure (Measure.restrict_mono hs le_rfl)
    (Eventually.of_forall (shell_nonneg L)) hi

/-- Each branch, their sum, and the identified column satisfy the same window bound. -/
theorem shellFour (L : ℝ → I → ℂ) (D : ℝ → J → ℂ)
    (hw : ∀ V : ℝ, 1 ≤ V → IntegrableOn (squareCol L) (Icc (-V) V) ∧
      (∫ t in Icc (-V) V, squareCol L t) ≤ C * V ^ 2)
    (hD : ∀ t, squareCol D t = squareCol L t + squareCol L (-t))
    (U : ℝ) (hU : 1 ≤ U) :
    (IntegrableOn (squareCol L) (box Complex.ofReal U) plusMeasure ∧
      (∫ t in box Complex.ofReal U, squareCol L t ∂plusMeasure) ≤ C * U ^ 2) ∧
    (IntegrableOn (fun t ↦ squareCol L (-t)) (box Complex.ofReal U) plusMeasure ∧
      (∫ t in box Complex.ofReal U, squareCol L (-t) ∂plusMeasure) ≤ C * U ^ 2) ∧
    (IntegrableOn (fun t ↦ squareCol L t + squareCol L (-t)) (box Complex.ofReal U) plusMeasure ∧
      (∫ t in box Complex.ofReal U, squareCol L t + squareCol L (-t) ∂plusMeasure) ≤ C * U ^ 2) ∧
    (IntegrableOn (squareCol D) (box Complex.ofReal U) plusMeasure ∧
      (∫ t in box Complex.ofReal U, squareCol D t ∂plusMeasure) ≤ C * U ^ 2) := by
  have hs : Icc (-(U - 1)) (U - 1) ⊆ Icc (-U) U :=
    Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨hp, hn, _, _⟩ := shell_fold (sub_nonneg.mpr hU) ((hw U hU).1.mono_set hs)
  have h := shellWindow L hw U hU
  unfold IntegrableOn at h ⊢
  rw [shell_restrict] at h ⊢
  rw [funext hD]
  refine ⟨⟨hp, le_trans ?_ h.2⟩, ⟨hn, le_trans ?_ h.2⟩, h, h⟩
  · exact integral_mono hp h.1 fun t ↦ le_add_of_nonneg_right (shell_nonneg L (-t))
  · exact integral_mono hn h.1 fun t ↦ le_add_of_nonneg_left (shell_nonneg L t)

/-- The index types and their enumerations need no relation beyond the squared-column identity. -/
theorem contEstimate_of_symmetric (L : ℝ → I → ℂ) (D : ℝ → J → ℂ)
    (hw : ∀ V : ℝ, 1 ≤ V → IntegrableOn (squareCol L) (Icc (-V) V) ∧
      (∫ t in Icc (-V) V, squareCol L t) ≤ C * V ^ 2)
    (hD : ∀ t, squareCol D t = squareCol L t + squareCol L (-t)) :
    ContEstimate D := by
  have hC : 0 ≤ C := by
    have h : 0 ≤ ∫ t in Icc (-1 : ℝ) 1, squareCol L t := integral_nonneg (shell_nonneg L)
    simpa using h.trans (hw 1 le_rfl).2
  exact ⟨C, hC, fun U hU ↦ (shellFour L D hw hD U hU).2.2.2⟩

#print axioms shell_restrict
#print axioms shell_fold
#print axioms shellWindow
#print axioms shellFour
#print axioms contEstimate_of_symmetric

end GoldbachBelowTwo.Hydra051.Independent
