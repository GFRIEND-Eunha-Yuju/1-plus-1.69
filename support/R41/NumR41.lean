import Z41U02
import Z41U03
import Z41U04
import Z41U06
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
namespace NumR41
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

variable {G : ℍ → ℂ} {i : IndexB q}

theorem inv (j : A.J.ι) (he : A.J.E j = Regular60.E i)
    (γ : SL2R) (hγ : InGamma0 q γ) (z : ℍ) (s : ℂ) :
    Regular60.N i (γ • z) s = Regular60.N i z s :=
  congrFun (Lemma03.eq_of_ae_spectral _ _ (Lemma04.entire_N i _)
    (Lemma04.entire_N i _) (Lemma04.invariant_num A j i he γ hγ z)) s

theorem integrable (j : A.J.ι) (he : A.J.E j = Regular60.E i)
    (hg : Integrable G (areaAt q)) (hk : Small24.CompactMod q G) (s : ℂ) :
    Integrable (fun z ↦ A.J.E j z s * conj (G z)) (areaAt q) := by
  have h := Lemma06.cut_integrable (GlobalR33.joint_N i) (inv (A := A) j he) hk hg s
  rw [he]
  refine (h.div_const (Packet60.D q s)).congr (Eventually.of_forall fun z => ?_)
  change Regular60.N i z s * conj (G z) / Packet60.D q s =
    Regular60.N i z s / Packet60.D q s * conj (G z)
  ring

theorem entire (j : A.J.ι) (he : A.J.E j = Regular60.E i)
    (hg : Integrable G (areaAt q)) (hk : Small24.CompactMod q G) :
    Differentiable ℂ (fun s ↦ ∫ z, Regular60.N i z s * conj (G z) ∂areaAt q) :=
  Lemma02.entire _ (GlobalR33.joint_N i) (Lemma04.entire_N i) G hg
    (Lemma06.cut_bound (GlobalR33.joint_N i) (inv (A := A) j he) hk)

theorem extend (j : A.J.ι) (he : A.J.E j = Regular60.E i)
    (hg : Integrable G (areaAt q)) (hk : Small24.CompactMod q G)
    (hp : ∀ s, (∫ z, Regular60.E i z s * conj (G z) ∂areaAt q) =
      (∫ z, Regular60.N i z s * conj (G z) ∂areaAt q) / Packet60.D q s)
    (hz : ∀ᵐ t ∂volume.restrict (side o), Columns23.e A.J G t j = 0) (s : ℂ) :
    (∫ z, A.J.E j z s * conj (G z) ∂areaAt q) = 0 := by
  have h := Lemma03.identity _ (entire (A := A) j he hg hk) o
  rw [he, hp, h _ s, zero_div]
  filter_upwards [hz] with t ht
  unfold Columns23.e Reading23.pairing at ht
  rw [he, hp] at ht
  exact (div_eq_zero_iff.mp ht).resolve_right (Regular60.denominator q t)

#print axioms inv
#print axioms integrable
#print axioms entire
#print axioms extend

end NumR41
end R41
end GoldbachBelowTwo.Hydra051.Independent
