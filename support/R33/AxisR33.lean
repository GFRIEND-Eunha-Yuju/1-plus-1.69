import ExplicitR33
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
namespace AxisR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open ExplicitR33 R26.FourierR26
theorem extend {f g : ℝ → ℂ} (hf : ∀ t, AnalyticAt ℝ f t)
    (hg : ∀ t, AnalyticAt ℝ g t)
    (e : ∀ᵐ t : ℝ, 0 < t → f t = g t) : f = g := by
  have he : f =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] g := (ae_restrict_iff' measurableSet_Ioi).2 e
  have h : Set.EqOn f g (Set.Ioi (0:ℝ)) :=
    Measure.eqOn_open_of_ae_eq he isOpen_Ioi
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hg x).continuousAt.continuousWithinAt)
  exact AnalyticOnNhd.eq_of_eventuallyEq (𝕜:=ℝ) (fun x _ => hf x) (fun x _ => hg x)
    (z₀:=1) (Filter.eventually_of_mem (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))
      (fun _ hx => h hx))

theorem oscA (x t : ℝ) : AnalyticAt ℝ (FourierR26.osc x) t := by
  have hd : AnalyticAt ℝ (fun u : ℝ => 2 * Real.pi * x * u) t :=
    (analyticAt_const (v:=2 * Real.pi * x)).mul (analyticAt_id)
  have hm : AnalyticAt ℝ (fun u : ℝ => ((2 * Real.pi * x * u : ℝ):ℂ) * Complex.I) t :=
    ((Complex.ofRealCLM.analyticAt _).comp hd).mul analyticAt_const
  have h : AnalyticAt ℂ Complex.exp (((2 * Real.pi * x * t : ℝ):ℂ) * Complex.I) :=
    analyticAt_cexp
  let g : ℝ → ℂ := fun u => ((2 * Real.pi * x * u : ℝ):ℂ) * Complex.I
  have hm' : AnalyticAt ℝ g t := hm
  have hh : AnalyticAt ℝ Complex.exp (g t) := h.restrictScalars
  exact hh.comp hm'

theorem analytic_wave (J : Incident q) (j l : J.ι) (y t : ℝ) :
    AnalyticAt ℝ (fun u => PlaneR32.wave0 (coeff J) j l u y) t := by
  unfold PlaneR32.wave0 PlaneR32.value
  exact analyticAt_const.mul ((analyticAt_const.mul (oscA y t)).add
    ((analytic J j l t).mul (oscA (-y) t)))

#print axioms extend
#print axioms oscA
#print axioms analytic_wave
end AxisR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
