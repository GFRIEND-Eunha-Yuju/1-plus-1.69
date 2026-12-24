import AxisR33
import LowerR33
import Z33U19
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
namespace WavesR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open ExplicitR33 LowerR33 AxisR33
theorem all_heights (A : Frame q true) (h : Remainder A.J) (j l : A.J.ι) (y : ℝ) :
    mean A.J j l y = fun t => PlaneR32.wave0 (coeff A.J) j l t y := by
  apply AxisR33.extend (regular A.J j l y) (analytic_wave A.J j l y)
  filter_upwards [CylR32.average (CylR32.slabs (tail A h)) j, agree A.J j] with t he hr ht
  have hv := he ht ((Fintype.equivFin A.J.ι) l,y)
  simp only [hr,Equiv.symm_apply_apply] at hv
  exact hv

theorem all_unitary (A : Frame q true) (h : Remainder A.J) (j k : A.J.ι) :
    ∀ t, (∑ l, coeff A.J j l t * conj (coeff A.J k l t)) = delta j k := by
  let F := fun (l : A.J.ι) (t : ℝ) => coeff A.J j l t * conj (coeff A.J k l t)
  have hF (l : A.J.ι) (t : ℝ) : AnalyticAt ℝ (F l) t :=
    (analytic A.J j l t).mul
      ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (analytic A.J k l t))
  have ha (t : ℝ) : AnalyticAt ℝ (fun x => ∑ l, F l x) t := by
    have e := Finset.analyticAt_sum (𝕜:=ℝ) (f:=F) (c:=t) Finset.univ (fun l _ => hF l t)
    have eq : (fun x => ∑ l, F l x) = ∑ l, F l := by
      funext x
      simp only [Finset.sum_apply]
    rw [eq]
    exact e
  have v : (fun x => ∑ l, F l x) = (fun _ : ℝ => delta j k) :=
    AxisR33.extend ha (fun _ => analyticAt_const)
      (Lemma19.unitary_ae A (CylR32.slabs (tail A h)) j k)
  exact fun t => congrFun v t

#print axioms all_heights
#print axioms all_unitary
end WavesR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
