import ParamR30
import Z30U13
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
namespace CoordinateR30
open R18.ClassicalTrace R29.FanR29 R27.AtlasR27
attribute [local instance] Incident.fin Packet24.finite_area CollarR26.finite_x
variable {q : ℕ} [NeZero q] {J : Incident q} (P : Fans J) {H : ℍ → ℂ}

open GridR30
variable {P} (C : Cuts P)
theorem slice (l : J.ι) : Measurable (fun p : ℝ × ℝ => GridR30.line C l p.1 p.2) :=
  Lemma13.finite_eval (C.k l) (C.mkIndex l)
    (fun k p => (P.e ⟨l,k⟩).val • FanR29.high (P.n l) (P.pos l) (C.t l p.2) (2*Real.pi*p.1))
    (fun k => ParamR30.joint (P.e ⟨l,k⟩).val (P.n l) (P.pos l) (C.t l) (C.mt l))

theorem meas : Measurable (GridR30.chart C) :=
  Lemma13.cross_meas (fun l p => GridR30.line C l p.1 p.2) (slice C)

theorem on_line (l : J.ι) (u : ℝ) : Measurable (GridR30.line C l u) :=
  ParamR30.lift_chart (fun x : ℝ => (u,x)) (fun p : ℝ × ℝ => GridR30.line C l p.1 p.2)
    (measurable_const.prodMk measurable_id) (slice C l)

theorem same (r : Base J.ι) (x : ℝ) :
    ∃ γ : SL2R, InGamma0 q γ ∧ GridR30.chart C (r,x) = γ • OrbitR27.point J r x :=
  GridR30.orbit C ((Fintype.equivFin J.ι).symm r.1) r.2 x
#print axioms slice
#print axioms meas
#print axioms on_line
#print axioms same
end CoordinateR30
end R30
end GoldbachBelowTwo.Hydra051.Independent
