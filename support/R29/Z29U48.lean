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
namespace Lemma48

/-- Every integer occurs as the shift of a normalized cusp translation. -/
theorem gen {q : ℕ} {σ : SL2R} (h : IsScalingMatrix q σ) (m : ℤ) :
    ∃ t : SL2R, ent t 1 0 = 0 ∧ R13.J01.dil t = 1 ∧ R13.J01.shift t = m ∧
      InGamma0 q (σ * t * σ⁻¹) := by
  let t : SL2R := ⟨!![1, (m : ℝ); 0, 1], by simp [Matrix.det_fin_two]⟩
  have hu : ent t 1 0 = 0 := rfl
  have hd : ent t 1 1 = 1 := rfl
  have hb : ent t 0 1 = (m : ℝ) := rfl
  refine ⟨t, hu, ?_, ?_, ((h t).mpr ⟨m, hu, hb, Or.inl ⟨rfl, hd⟩⟩).2⟩
  · rw [R13.J01.dil, hd, one_zpow]
  · rw [R13.J01.shift, hb, hd, div_one]

/-- Both possible diagonal signs in the cusp stabilizer give integral shifts. -/
theorem period {q : ℕ} {σ : SL2R} (h : IsScalingMatrix q σ) {t : SL2R}
    (hu : ent t 1 0 = 0) (hm : InGamma0 q (σ * t * σ⁻¹)) :
    ∃ m : ℤ, R13.J01.shift t = m := by
  obtain ⟨b, _, hb, ⟨_, hd⟩ | ⟨_, hd⟩⟩ := (h t).mp ⟨hu, hm⟩
  · exact ⟨b, by rw [R13.J01.shift, hb, hd, div_one]⟩
  · exact ⟨-b, by rw [R13.J01.shift, hb, hd, div_neg, div_one, Int.cast_neg]⟩

#print axioms gen
#print axioms period

end Lemma48
end R29
end GoldbachBelowTwo.Hydra051.Independent
