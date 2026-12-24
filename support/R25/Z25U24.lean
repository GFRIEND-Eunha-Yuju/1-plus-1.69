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

namespace Lemma24

private theorem reflect_bound {S : Set ℝ}
    (h : ∃ N : ℕ, S ⊆ Icc (-(N : ℝ)) N) :
    ∃ N : ℕ, ((fun t : ℝ => -t) ⁻¹' S) ⊆ Icc (-(N : ℝ)) N := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  intro t ht
  have hb : -t ∈ Icc (-(N : ℝ)) N := hN ht
  exact ⟨by simpa only [neg_neg] using neg_le_neg hb.2,
    by simpa only [neg_neg] using neg_le_neg hb.1⟩

theorem pos_to_neg {S : Set ℝ} (hs : MeasurableSet S)
    (h : ∃ N : ℕ, S ⊆ Icc (-(N : ℝ)) N) (hp : S ⊆ Ioi 0) :
    MeasurableSet ((fun t : ℝ => -t) ⁻¹' S) ∧
    (∃ N : ℕ, ((fun t : ℝ => -t) ⁻¹' S) ⊆ Icc (-(N : ℝ)) N) ∧
    ((fun t : ℝ => -t) ⁻¹' S) ⊆ (Ioi 0)ᶜ := by
  refine ⟨hs.preimage measurable_id.neg, reflect_bound h, ?_⟩
  intro t ht
  have hpos : 0 < -t := hp ht
  exact not_lt_of_ge (neg_pos.mp hpos).le

theorem neg_to_pos {S : Set ℝ} (hs : MeasurableSet S)
    (h : ∃ N : ℕ, S ⊆ Icc (-(N : ℝ)) N) (hn : S ⊆ (Ioi 0)ᶜ) :
    MeasurableSet ((fun t : ℝ => -t) ⁻¹' (S \ {0})) ∧
    (∃ N : ℕ, ((fun t : ℝ => -t) ⁻¹' (S \ {0})) ⊆ Icc (-(N : ℝ)) N) ∧
    ((fun t : ℝ => -t) ⁻¹' (S \ {0})) ⊆ Ioi 0 := by
  refine ⟨(hs.diff (measurableSet_singleton 0)).preimage measurable_id.neg,
    reflect_bound ?_, ?_⟩
  · obtain ⟨N, hN⟩ := h
    exact ⟨N, fun _ ht => hN ht.1⟩
  · intro t ht
    have hle : -t ≤ 0 := le_of_not_gt (hn ht.1)
    have hne : -t ≠ 0 := ht.2
    exact neg_neg_iff_pos.mp (lt_of_le_of_ne hle hne)

theorem restrict_sdiff_zero {S : Set ℝ} :
    Measure.restrict (volume : Measure ℝ) (S \ {0}) = volume.restrict S :=
  Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton 0))

#print axioms pos_to_neg
#print axioms neg_to_pos
#print axioms restrict_sdiff_zero

end Lemma24
end R25
end GoldbachBelowTwo.Hydra051.Independent
