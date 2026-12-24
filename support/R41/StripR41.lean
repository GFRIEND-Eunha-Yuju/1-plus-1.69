import Z41U09
import Z41U10
import PublishedR40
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
namespace R41
open R40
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
namespace StripR41
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

variable {G : ℍ → ℂ}

def weight (σ : SL2R) (G : ℍ → ℂ) (s : ℂ) (w : ℍ) :=
  (w.im : ℂ) ^ s * conj (G (σ • w))

theorem major (J : Incident q) (j : J.ι) (hg : RepR39.Auto q G)
    (s w : HalfPlane) (hw : w.val = (s.val.re : ℂ))
    (hi : Integrable (fun z ↦ J.E j z w.val * conj (G z)) (areaAt q)) :
    Integrable (fun z ↦ ∑' i : Cosets (J.hs j),
      ‖weight (J.σ j) G s.val (Cosets21.point i z)‖) (areaAt q) := by
  have h (z : ℍ) := Lemma10.major J j hg.inv s w hw z
  refine hi.norm.congr (Eventually.of_forall fun z => ?_)
  change ‖J.E j z w.val * conj (G z)‖ = ∑' i : Cosets (J.hs j),
    ‖((Cosets21.point i z).im : ℂ) ^ s.val * conj (G (J.σ j • Cosets21.point i z))‖
  rw [(h z).tsum_eq, norm_mul, Complex.norm_conj]
  have e : J.E j z w.val = ((J.E j z w.val).re : ℂ) := by
    apply HasSum.unique ((J.cont j z).2 w)
    refine (Complex.hasSum_ofReal.mpr (R34.Lemma11.positive J j s w hw z)).congr_fun ?_
    intro i
    refine Quotient.inductionOn i ?_
    intro γ
    simp only [cosetTerm, Quotient.lift_mk, hw]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (UpperHalfPlane.im_pos _),
      ← Complex.ofReal_cpow (UpperHalfPlane.im_pos _).le]
  exact congrArg (· * ‖G z‖) (by
    conv_lhs => rw [e]
    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ((R34.Lemma11.positive J j s w hw z).nonneg fun _ => norm_nonneg _)])

theorem strip (J : Incident q) (j : J.ι) (hg : RepR39.Auto q G)
    (hi : ∀ s, Integrable (fun z ↦ J.E j z s * conj (G z)) (areaAt q))
    (s : HalfPlane) :
    IntegrableOn (weight (J.σ j) G s.val) Measure22.strip ∧
    (∫ z, J.E j z s.val * conj (G z) ∂areaAt q) =
      ∫ z in Measure22.strip, weight (J.σ j) G s.val z := by
  obtain ⟨w, hw⟩ := R34.Lemma11.major s
  have hm : Measurable (weight (J.σ j) G s.val) := Lemma09.meas _ hg.meas s.val
  have hp := Lemma09.periodic (J.hs j) hg.inv s.val
  have ha (z : ℍ) := (Lemma10.major J j hg.inv s w hw z).summable
  have hk := R39.Lemma01.back_strip (J.hs j) hm hp ha (major J j hg s w hw (hi _))
  refine ⟨hk, Eq.trans ?_ (Unfold23.from_strip (J.hs j) hm hp ha hk).2⟩
  exact integral_congr_ae (Eventually.of_forall fun z => (Lemma10.sum J j hg.inv s z).tsum_eq.symm)

#print axioms major
#print axioms strip

end StripR41
end R41
end GoldbachBelowTwo.Hydra051.Independent
