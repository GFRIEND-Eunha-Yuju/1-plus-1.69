import ConstantR27
import Z27U20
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
namespace R27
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
namespace BalanceR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ConstantR27
variable (P : Scattering ι) (j k : ι) (t s : ℝ)
def stripMain (l : ι) (x : ℝ) :=
  (2*(Real.pi:ℂ)) * (value P j l t x * conj (value P k l s x))

theorem nice (l : ι) (a b : ℝ) : IntervalIntegrable (stripMain P j k t s l) volume a b := by
  apply Continuous.intervalIntegrable
  unfold stripMain value FourierR26.osc
  fun_prop

theorem difference (M N : ℕ) :
    ((t:ℂ)^2 - (s:ℂ)^2) * (∑ l, ∫ x in (M:ℝ)..N, stripMain P j k t s l x) =
      FluxR26.flux P j k N t s - FluxR26.flux P j k M t s := by
  unfold FluxR26.flux
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := Lemma20.green_ode (value P j l t) (value P k l s) (ConstantR27.slope P j l t) (ConstantR27.slope P k l s) t s M N (d1 P j l t) (d1 P k l s)
    (d2 P j l t) (d2 P k l s)
  simpa only [stripMain,FluxR26.boundary,FluxR26.normal,value,ConstantR27.slope] using h

#print axioms nice
#print axioms difference
end BalanceR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
