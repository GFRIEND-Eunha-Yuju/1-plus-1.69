import GridR30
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
namespace R30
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
namespace ParamR30
open R18.ClassicalTrace R29.FanR29 R27.AtlasR27
attribute [local instance] Incident.fin Packet24.finite_area CollarR26.finite_x
variable {q : ℕ} [NeZero q] {J : Incident q} (P : Fans J) {H : ℍ → ℂ}

set_option maxHeartbeats 420000 in
theorem lift_chart {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (g : Y → ℍ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => g (f x)) := hg.comp hf
theorem cont (g : SL(2,ℤ)) (d : ℕ) (hd : 0 < d) :
    Continuous (fun p : ℝ × ℝ => g • FanR29.high d hd p.2 (2*Real.pi*p.1)) := by
  have hz : Continuous (fun p : ℝ × ℝ => FanR29.high d hd p.2 (2 * Real.pi * p.1)) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun p : ℝ × ℝ => D18.xy p.2 (d * Real.exp (2 * Real.pi * p.1)))
    unfold D18.xy
    fun_prop
  have hg : Continuous (fun z : ℍ => g • z) := by
    change Continuous (fun z : ℍ => (g : GL (Fin 2) ℝ) • z)
    exact continuous_const_smul _
  exact hg.comp hz

set_option maxHeartbeats 420000 in
theorem joint (i : SL(2,ℤ)) (d : ℕ) (hd : 0 < d) (t : ℝ → ℝ) (ht : Measurable t) :
    Measurable (fun p : ℝ × ℝ => i • FanR29.high d hd (t p.2) (2 * Real.pi * p.1)) :=
  lift_chart (fun p : ℝ × ℝ => (p.1,t p.2))
    (fun p : ℝ × ℝ => i • FanR29.high d hd p.2 (2*Real.pi*p.1))
    (measurable_fst.prodMk (ht.comp measurable_snd)) (cont i d hd).measurable
#print axioms lift_chart
#print axioms cont
#print axioms joint
end ParamR30
end R30
end GoldbachBelowTwo.Hydra051.Independent
