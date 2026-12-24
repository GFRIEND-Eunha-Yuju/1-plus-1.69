
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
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
namespace R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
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
namespace FirstR40
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open RepR39 StripR39 Reading23
variable {n : ℕ}

def density (q : ℕ) [NeZero q] (n : ℕ) (X : ℍ → ℂ) (y : ℝ) :=
  hor q false n X y * (Real.sqrt y : ℂ) / (y:ℂ)^2

theorem integral (hn : 0 < n) (hx : Auto q X) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ioi 0) :
    IntegrableOn (fun y => g y • density q n X y) (Ioi (0:ℝ)) ∧
    Reading23.pairing q X (Period21.series q n false (fun x => (g (x/(2*Real.pi*n)):ℂ))) =
    ∫ y in Ioi (0:ℝ), g y • density q n X y := by
  let H := fun x => (g (x/(2*Real.pi*n)):ℂ)
  have hh : FoldPairs.test H := R39.Lemma10.rescale hn g hg hc hs
  have e (y : ℝ) : StripR39.weight q false n X H y = g y • density q n X y := by
    unfold StripR39.weight density H
    have hpos : 0 < 2*Real.pi*n := by positivity
    simp only [Period21.shape,Bool.false_eq_true,↓reduceIte,mul_div_cancel_left₀ y hpos.ne',
      map_mul,Complex.conj_ofReal,Complex.real_smul]
    ring
  refine ⟨?_,?_⟩
  · refine (R39.Lemma09.slice_int _ (StripR39.strip false hn hh hx)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [← e]
    exact congrArg (fun a : ℂ => a / (y:ℂ)^2) (Reading23.horizontal q false n X H hy)
  · have he := (unfold_l2 false hn hh hx).2
    simp_rw [e] at he
    exact he

theorem locally (hn : 0 < n) (hx : Auto q X) :
    LocallyIntegrableOn (density q n X) (Ioi 0) volume :=
  R39.Lemma11.local_int _ fun g hg hc hs => (integral hn hx g hg hc hs).1

#print axioms integral
#print axioms locally

theorem separates (hn : 0 < n) (hx : Auto q X) :
    (∀ H, FoldPairs.test H → Reading23.pairing q X (Period21.series q n false H) = 0) ↔
    ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), hor q false n X y = 0 := by
  constructor
  · intro he
    apply R39.Lemma12.distribution_zero_weighted (hor q false n X) (locally hn hx)
    intro g hg hc hs
    exact (integral hn hx g hg hc hs).2.symm.trans
      (he _ (R39.Lemma10.rescale hn g hg hc hs))
  · intro he H hh
    rw [(unfold_l2 false hn hh hx).2]
    apply integral_eq_zero_of_ae
    exact he.mono fun y e => by simp [StripR39.weight,e]


#print axioms separates
end FirstR40
end R40
end GoldbachBelowTwo.Hydra051.Independent
