import FloorR29
import Z29U23
import SeparationR29
import Z29U24
import Z29U22
import FinalR28
import UnitGateR27
import GreenFrontR26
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
namespace R29
open R28
open R27
open R26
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
namespace Lemma40

attribute [local instance] Packet24.finite_area

lemma bounded_agree (K : Set ℍ) (hk : IsCompact K) {H : ℍ → ℂ} (hc : Continuous H)
    {q : ℕ} [NeZero q] (hi : Space23.invariant q H) :
    ∃ G : ℍ → ℂ, Continuous G ∧ Space23.invariant q G ∧ Integrable G (areaAt q) ∧
      Set.EqOn G H K := by
  obtain ⟨B, hB, hK⟩ := (hk.image hc).isBounded.exists_pos_norm_le
  have hpos (z : ℍ) : 0 < max B ‖H z‖ := hB.trans_le (le_max_left _ _)
  let G : ℍ → ℂ := fun z ↦ (B / max B ‖H z‖) • H z
  have hG : Continuous G :=
    (continuous_const.div (continuous_const.max hc.norm) (fun z ↦ (hpos z).ne')).smul hc
  refine ⟨G, hG, ?_, ?_, ?_⟩
  · intro γ hγ z
    dsimp only [G]
    rw [hi γ hγ z]
  · have : IsFiniteMeasure (areaAt q) := R6.area_finite (NeZero.pos q)
    refine (integrable_const B).mono' hG.aestronglyMeasurable (ae_of_all _ ?_)
    intro z
    have hn : 0 ≤ B / max B ‖H z‖ := (div_pos hB (hpos z)).le
    dsimp only [G]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (le_max_right B ‖H z‖) hn).trans_eq
      (div_mul_cancel₀ B (hpos z).ne')
  · intro z hz
    have hzB : ‖H z‖ ≤ B := hK _ (Set.mem_image_of_mem H hz)
    dsimp only [G]
    rw [max_eq_left hzB, div_self hB.ne', one_smul]

#print axioms bounded_agree

end Lemma40
end R29
end GoldbachBelowTwo.Hydra051.Independent
