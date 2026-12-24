import FrontR25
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
namespace R26
open R25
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

/-- The diagonal is null for the restricted product even for an arbitrary window. -/
theorem off_diag (S : Set ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict S).prod (volume.restrict S), p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
  exact Eventually.of_forall fun x ↦
    ((volume.restrict S).ae_ne x).mono fun _ hy ↦ hy.symm

/-- Almost every pair under the restricted product lies in the window in both coordinates. -/
theorem mem_prod (S : Set ℝ) (hS : MeasurableSet S) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict S).prod (volume.restrict S), p.1 ∈ S ∧ p.2 ∈ S := by
  apply (Measure.ae_prod_iff_ae_ae (hS.prod hS)).2
  have h : ∀ᵐ x ∂volume.restrict S, x ∈ S := ae_restrict_mem hS
  exact h.mono fun _ hx ↦ h.mono fun _ hy ↦ ⟨hx, hy⟩

/-- A pointwise limit on distinct pairs in the window suffices for a product-a.e. limit. -/
theorem prod_limit_off_diag {ι E : Type*} {l : Filter ι} {L : ℝ × ℝ → Filter E}
    {f : ι → ℝ × ℝ → E} {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Tendsto (fun n ↦ f n (x, y)) l (L (x, y))) :
    ∀ᵐ p ∂(volume.restrict S).prod (volume.restrict S), Tendsto (fun n ↦ f n p) l (L p) := by
  filter_upwards [mem_prod S hS, off_diag S] with p hp hne
  exact h p.1 hp.1 p.2 hp.2 hne

/-- Convert iterated a.e. convergence into product-a.e. convergence for a measurable event. -/
theorem prod_limit_of_ae_ae {ι E : Type*} {l : Filter ι} {L : ℝ × ℝ → Filter E}
    {f : ι → ℝ × ℝ → E} {S : Set ℝ}
    (hm : MeasurableSet {p | Tendsto (fun n ↦ f n p) l (L p)})
    (h : ∀ᵐ x ∂volume.restrict S, ∀ᵐ y ∂volume.restrict S,
      Tendsto (fun n ↦ f n (x, y)) l (L (x, y))) :
    ∀ᵐ p ∂(volume.restrict S).prod (volume.restrict S), Tendsto (fun n ↦ f n p) l (L p) :=
  (Measure.ae_prod_iff_ae_ae hm).2 h

/-- For measurable sequences and a fixed limit filter, measurability follows automatically.
The sectional convergence assumption need only hold for distinct pairs in the window. -/
theorem prod_limit {E : Type*} [MeasurableSpace E] {L : Filter E}
    [L.IsCountablyGenerated] [L.IsMeasurablyGenerated]
    {f : ℕ → ℝ × ℝ → E} {S : Set ℝ} (hS : MeasurableSet S) (hf : ∀ n, Measurable (f n))
    (h : ∀ᵐ x ∂volume.restrict S, x ∈ S → ∀ᵐ y ∂volume.restrict S,
      y ∈ S → x ≠ y → Tendsto (fun n ↦ f n (x, y)) atTop L) :
    ∀ᵐ p ∂(volume.restrict S).prod (volume.restrict S), Tendsto (fun n ↦ f n p) atTop L := by
  refine prod_limit_of_ae_ae (f := f) (L := fun _ ↦ L) (measurableSet_tendsto L hf) ?_
  have hmem : ∀ᵐ x ∂volume.restrict S, x ∈ S := ae_restrict_mem hS
  filter_upwards [hmem, h, Measure.ae_ae_of_ae_prod (off_diag S)] with x hx hlim hne
  filter_upwards [hmem, hlim hx, hne] with y hy hxy hneq
  exact hxy hy hneq

#print axioms off_diag
#print axioms mem_prod
#print axioms prod_limit_off_diag
#print axioms prod_limit_of_ae_ae
#print axioms prod_limit

end Lemma04
end R26
end GoldbachBelowTwo.Hydra051.Independent
