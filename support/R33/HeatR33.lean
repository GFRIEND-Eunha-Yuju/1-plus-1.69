import Z33U01
import Z33U02
import Z33U03
import Z33U04
import Z33U05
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
namespace HeatR33
open SeedMeasure60 ThetaBase60
variable {q : ℕ} [NeZero q]

theorem dual_any (r : Res q) {X : Type} [TopologicalSpace X] [CompactSpace X]
    (z : X → ℍ) (hz : Continuous z) :
    JointHeat60.UniformRapid (fun x t ↦ (ThetaBase60.dual r (z x) t:ℂ) - (res q:ℂ)) := by
  obtain ⟨L,hL,h⟩ := Lemma03.boundAB q z hz
  obtain ⟨p,C,hp,hc,he⟩ := Lemma01.uniform hL
  have hr : 0 < res q := by
    rw [← rootAB q (zero_lt_one : (0:ℝ) < 1)]
    obtain ⟨ha,hb⟩ := coeff_pos q (zero_lt_one : (0:ℝ) < 1)
    positivity
  apply Lemma04.rate (D:=res q * ((1+C)*C+C)) hp (by positivity)
  filter_upwards [Lemma02.theta_raw hp hc he, eventually_gt_atTop (0:ℝ)] with t ht hpos x
  obtain ⟨ha,hb⟩ := coeff_pos q (z x).im_pos
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ThetaBase60.dual, lattice_sum r _ hpos,
    ← rootAB q (z x).im_pos]
  exact ht _ _ ha hb (h x).1 (h x).2 _ _

def U (r : Res q) : Review208.Series := fun z ↦ ThetaMellin60.U (ThetaBase60.pair r z)
theorem entire (r : Res q) (z : ℍ) : Differentiable ℂ (U r z) := ThetaMellin60.entire_U _
theorem cont (r : Res q) {X : Type} [TopologicalSpace X] [CompactSpace X]
    (z : X → ℍ) (hz : Continuous z) : Continuous (fun p : X × ℂ => U r (z p.1) p.2) :=
  ThetaMellin60.continuous_U (fun x ↦ ThetaBase60.pair r (z x))
    (Lemma05.lambda_any r z hz (dual_any r z hz)) continuous_const
    (show Continuous (fun _ : X ↦ (1:ℂ) * (res q:ℂ)) from continuous_const)
theorem eval (r : Res q) (z : ℍ) (s : HalfPlane) :
    U r z s.1 = s.1*(s.1-1)*SeedMeasure60.Z r z s :=
  ThetaMellin60.eval (ThetaBase60.pair r z) rfl s.2 (ThetaBase60.mellin_Z r z s)
#print axioms dual_any
#print axioms cont
#print axioms eval
end HeatR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
