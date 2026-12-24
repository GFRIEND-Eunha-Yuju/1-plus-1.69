import Z42U01
import Z42U02
import Z42U03
import Z42U05
import PairedR41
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
namespace R42
open R41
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
namespace ModesR42
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

def integral (F : ℍ → ℂ) (σ : SL2R) (m : ℤ) (y : ℝ) :=
  ∫ x in Ico (0:ℝ) 1, F (σ • Strip22.point x y) * eAdd (-(m:ℝ)*x)

def radial (t : ℂ) (n : ℕ) (y : ℝ) := W0 (Complex.I*t) (4*Real.pi*n*y)

def coeff (F : ℍ → ℂ) (σ : SL2R) (t : ℂ) (b : Bool) (n : ℕ) :=
  limUnder atTop fun y => integral F σ (Kuz.signed b n) y / radial t n y

variable {n : ℕ}

theorem limit (f : ℍ → ℂ) (σ : SL2R) {t : ℂ} {v : ℝ} (hv : 0 < v)
    (he : 1/4+t^2=(v:ℂ)) (b : Bool) (hn : 0 < n) {c : ℂ}
    (h : ∀ y, 0 < y → integral f σ (Kuz.signed b n) y = c * radial t n y) :
    Tendsto (fun y => integral f σ (Kuz.signed b n) y / radial t n y) atTop (𝓝 c) := by
  refine (Lemma05.recover (radial t n) (Lemma03.eventually_ne hv he n hn) c).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [h y hy]

theorem disc (C : Spatial.CuspBasis q) (i : ℕ) (w b : Bool) (hn : 0 < n) :
    coeff (C.form i) (TwoCusps.chart q w) (spec (C.ev i)) b n =
      Fiber.rho C (TwoCusps.chart q w) i (Kuz.signed b n) :=
  (limit _ _ (C.positive i) (spec_sq _) b hn (Lemma01.canonical C i n hn w b)).limUnder_eq

theorem wave (J : Incident q) (j : J.ι) (w b : Bool) (hn : 0 < n) :
    ∀ᵐ t : ℝ, coeff (fun z => J.E j z (spectral t)) (TwoCusps.chart q w) t b n =
      (if w then J.Y else J.X) t j (Kuz.signed b n) := by
  filter_upwards [Lemma02.eis J j n hn w b] with t ht
  have e : 1/4+(t:ℂ)^2=((1/4 + t^2:ℝ):ℂ) := by push_cast; rfl
  exact (limit (fun z => J.E j z (spectral t)) _ (by positivity) e b hn ht).limUnder_eq

theorem common (J : Incident q) : ∀ᵐ t : ℝ, ∀ j : J.ι, ∀ w b n, 0 < n →
    coeff (fun z => J.E j z (spectral t)) (TwoCusps.chart q w) t b n =
      (if w then J.Y else J.X) t j (Kuz.signed b n) := by
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun w => ae_all_iff.mpr fun b =>
    ae_all_iff.mpr fun n => ?_
  by_cases hn : 0 < n
  · exact (wave J j w b hn).mono fun _ ht _ => ht
  · exact ae_of_all _ fun _ h => (hn h).elim

#print axioms limit
#print axioms disc
#print axioms wave
#print axioms common

end ModesR42
end R42
end GoldbachBelowTwo.Hydra051.Independent
