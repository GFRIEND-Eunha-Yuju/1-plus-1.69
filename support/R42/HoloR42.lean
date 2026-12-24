import Z42U04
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
namespace HoloR42
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

def raw (q : ℕ) [NeZero q] (w : Bool) (H : HolData) (k : ℕ) (i : Fin (H.dim k)) (n : ℕ) :=
  ∫ u in (0:ℝ)..1, 1 / Function.Periodic.qParam 1 (u + (1:ℝ) * Complex.I) ^ n *
    slashH (TwoCusps.chart q w) k (H.form k i) ⟨u + (1:ℝ)*Complex.I, by norm_num⟩

def psi (q : ℕ) [NeZero q] (w : Bool) (H : HolData) (k : ℕ) (i : Fin (H.dim k)) (n : ℕ) :=
  raw q w H k i n / holoScale k n

variable {H : HolData} {k n : ℕ}

theorem raw_eq (w : Bool) (hk : Even k) (h2 : 2 ≤ k)
    (a : B2.AreaHol q H) (i : Fin (H.dim k)) (n : ℕ) :
    raw q w H k i n = PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
      (slashH (TwoCusps.chart q w) k (H.form k i))) :=
  (Lemma04.horizontal w k hk h2 a i n (t:=1) one_pos).symm

theorem psi_eq (w : Bool) (hk : Even k) (h2 : 2 ≤ k)
    (a : B2.AreaHol q H) (i : Fin (H.dim k)) (hn : 0 < n) :
    psi q w H k i n = psiQ k (H.form k i) (TwoCusps.chart q w) n := by
  rw [psi,raw_eq w hk h2 a i n,Lemma04.scale w k hk h2 a i n hn,
    mul_div_cancel_right₀ _ (B7.scale_ne k hn)]

theorem identity (hk : Even k) (h2 : 2 ≤ k)
    (a : B2.AreaHol q H) (i : Fin (H.dim k)) (n : ℕ) :
    raw q false H k i n = PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (H.form k i)) := by
  have h : slashH 1 k (H.form k i) = H.form k i := by
    funext z
    simp [slashH, ent]
  rw [raw_eq false hk h2 a i n]
  change PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH 1 k (H.form k i))) = _
  rw [h]

#print axioms psi_eq
#print axioms identity
end HoloR42
end R42
end GoldbachBelowTwo.Hydra051.Independent
