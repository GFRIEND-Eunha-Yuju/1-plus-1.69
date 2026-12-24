import CoordinateR30
import Z30U04
import Z30U07
import Z30U16
import Z30U21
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
namespace HorizontalR30
open R18.ClassicalTrace R29.FanR29 R27.AtlasR27
attribute [local instance] Incident.fin Packet24.finite_area CollarR26.finite_x
variable {q : ℕ} [NeZero q] {J : Incident q} (P : Fans J) {H : ℍ → ℂ}

open GridR30
variable {P} (C : Cuts P)
def mean (C : Cuts P) (H : ℍ → ℂ) (l : J.ι) (u : ℝ) :=
  ∫ x,H (GridR30.line C l u x) ∂CollarR26.dx
theorem row (hc : Continuous H) (hb : ∃ B : ℝ, ∀ z, ‖H z‖ ≤ B) (l : J.ι) (u : ℝ) :
    mean C H l u = ∑ k : Fin (P.n l),StripR29.rowAvg P H (P.e ⟨l,k⟩) u := by
  obtain ⟨B,hB⟩ := hb
  have hm := hc.measurable.comp (CoordinateR30.on_line C l u)
  have hp : Function.Periodic (fun x => H (GridR30.line C l u x)) 1 :=
    fun x => congrArg H (GridR30.periodic C l u x)
  unfold mean
  rw [R29.Lemma20.integral_dx]
  refine (Lemma04.segments _ hm ⟨B,fun x => hB _⟩ hp (P.n l) (P.pos l) (P.c l)).symm.trans ?_
  exact Finset.sum_congr rfl fun j _ => Lemma16.horizontal_rows P l (C.k l) (C.t l)
    (C.at_coord l) H u j

theorem cont (hc : Continuous H) (hb : ∃ B : ℝ, ∀ z, ‖H z‖ ≤ B) (l : J.ι) :
    Continuous (mean C H l) := by
  rw [show mean C H l = _ from funext (row C hc hb l)]
  exact Lemma21.horizontal_cont P l hc

theorem strip (hc : Continuous H) (hb : ∃ B : ℝ, ∀ z, ‖H z‖ ≤ B) (N : ℕ) :
    (∫ r, (∫ x, H (GridR30.chart C (r,x)) ∂CollarR26.dx)
      ∂(VolumeR27.cyl J.ι).restrict {r | 0 < r.2 ∧ r.2 ≤ (N : ℝ)}) =
    StackR29.tower P H N - StackR29.tower P H 0 := by
  refine (Lemma07.shell (mean C H) (cont C hc hb) N).trans ?_
  rw [Lemma21.tower_diff P hc]
  simp_rw [row C hc hb]
#print axioms row
#print axioms cont
#print axioms strip
end HorizontalR30
end R30
end GoldbachBelowTwo.Hydra051.Independent
