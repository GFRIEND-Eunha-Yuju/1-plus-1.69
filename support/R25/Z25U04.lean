import CuspPatch24
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R25
open R24
open R23
open R22
open R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Lemma04

/-- Cut the real parameter by both its size and a measurable version of the fibre norm. -/
theorem measurable_cut_bounded {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (B : ℝ → α → ℂ)
    (hm : AEStronglyMeasurable (fun p : ℝ × α ↦ B p.1 p.2) (volume.prod μ))
    (hi : ∀ᵐ t : ℝ, Integrable (B t) μ) :
    ∃ S : ℕ → Set ℝ, AECover volume atTop S ∧
      ∀ N : ℕ, MeasurableSet (S N) ∧ S N ⊆ Icc (-(N : ℝ)) N ∧
        Integrable (fun p : ℝ × α ↦ B p.1 p.2) ((volume.restrict (S N)).prod μ) := by
  let cost : ℝ → ℝ := fun t ↦ ∫ z, ‖B t z‖ ∂μ
  have hc : AEStronglyMeasurable cost volume := hm.norm.integral_prod_right'
  let S : ℕ → Set ℝ := fun N ↦ Icc (-(N : ℝ)) N ∩ {t | hc.mk cost t ≤ N}
  have hs : AECover volume atTop S := by
    refine ⟨ae_of_all _ (fun t ↦ ?_), fun N ↦ measurableSet_Icc.inter
      (measurableSet_le hc.measurable_mk measurable_const)⟩
    have h : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually (eventually_ge_atTop (-t)), h.eventually (eventually_ge_atTop t),
      h.eventually (eventually_ge_atTop (hc.mk cost t))] with n a b c
    exact ⟨⟨neg_le.mp a, b⟩, c⟩
  refine ⟨S, hs, fun N ↦ ⟨hs.measurableSet N, inter_subset_left, ?_⟩⟩
  refine (integrable_prod_iff (hm.mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl))).mpr ⟨ae_restrict_of_ae hi, ?_⟩
  have hb : IntegrableOn (fun _ : ℝ ↦ (N : ℝ)) (S N) :=
    (continuous_const.integrableOn_Icc (a := -(N : ℝ)) (b := (N : ℝ))).mono_set inter_subset_left
  refine hb.mono' hc.restrict ?_
  filter_upwards [ae_restrict_mem (hs.measurableSet N), ae_restrict_of_ae hc.ae_eq_mk] with t ht he
  have hn : 0 ≤ cost t := integral_nonneg fun z ↦ norm_nonneg _
  change ‖cost t‖ ≤ (N : ℝ)
  rw [Real.norm_of_nonneg hn, he]
  exact ht.2

/-- Almost everywhere integrable fibres give joint integrability on a cover of the real line. -/
theorem measurable_cut {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (B : ℝ → α → ℂ)
    (hm : AEStronglyMeasurable (fun p : ℝ × α ↦ B p.1 p.2) (volume.prod μ))
    (hi : ∀ᵐ t : ℝ, Integrable (B t) μ) :
    ∃ S : ℕ → Set ℝ, AECover volume atTop S ∧
      ∀ N : ℕ, Integrable (fun p : ℝ × α ↦ B p.1 p.2) ((volume.restrict (S N)).prod μ) := by
  obtain ⟨S, hs, hS⟩ := measurable_cut_bounded μ B hm hi
  exact ⟨S, hs, fun N ↦ (hS N).2.2⟩

#print axioms measurable_cut_bounded
#print axioms measurable_cut

end Lemma04
end R25
end GoldbachBelowTwo.Hydra051.Independent
