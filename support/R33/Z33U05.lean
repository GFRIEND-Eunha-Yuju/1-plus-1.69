import SourcesR32
import Z30U24
import FinalR30
import FinalR29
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
namespace R33
open R32 R31
open R30
open R29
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
namespace Lemma05
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Uniform decay of the dual tail suffices for joint continuity at varying heights. -/
theorem lambda_any {q : ℕ} [NeZero q] (r : SeedMeasure60.Res q)
    {X : Type} [TopologicalSpace X] [CompactSpace X] (z : X → ℍ) (hz : Continuous z)
    (h : JointHeat60.UniformRapid
      (fun x t ↦ (ThetaBase60.dual r (z x) t : ℂ) - (ThetaBase60.res q : ℂ))) :
    Continuous (fun p : X × ℂ ↦ (ThetaBase60.pair r (z p.1)).Λ₀ p.2) := by
  obtain ⟨hf, hg, hθ⟩ := ThetaBase60.family r z hz
  have h₁ := JointHeat60.continuous_integral_Ioi_one (hf.sub continuousOn_const) hθ
  have h₂ := JointHeat60.continuous_integral_Ioi_one (hg.sub continuousOn_const) h
  have hh : Continuous (fun p : X × ℂ ↦ (p.1, 1 - p.2)) :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  refine (h₁.add (h₂.comp hh)).congr fun p ↦ ?_
  exact (ThetaSplit60.Λ₀_split (ThetaBase60.pair r (z p.1)) rfl rfl p.2).symm

#print axioms lambda_any

end Lemma05
end R33
end GoldbachBelowTwo.Hydra051.Independent
