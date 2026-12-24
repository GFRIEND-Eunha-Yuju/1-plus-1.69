import GroundR42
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
namespace WindowR42
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open R11.H10 R11.Moves R11.Sampling R14 R13 R16 R17 R42.GateR42

def Input : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n →
    ∀ X : ℝ, 0 < X → ∀ g : ℝ → ℝ, B17.Piece (Ioo X (2 * X)) g → (∀ x, g x ≤ 1) →
    ∀ c : AdmC q, (∀ d : AdmC q, d ≠ c → g (node q 1 n d) = 0) →
      GateR42.At q true b 1 n (B17.liftReal g)

theorem restrict (p : GateR42.AtFricke) : Input := by
  intro q inst b n hn X hX g hg _ _ _
  exact p q b n hn _ (hg.nnOn (fun _ hx => lt_trans hX hx.1)).1.1

theorem single (p : Input) : K10.SingleWindow := by
  intro q inst b n hn X hX g hg top c off
  have hf := (hg.nnOn (fun _ hx => lt_trans hX hx.1)).1.1
  obtain ⟨C,H,J,a,e⟩ := GateR42.row one_pos hn hf (p q b n hn X hX g hg top c off)
  have z := (R17.Printed.equation_iff C H J true b 1 n (B17.liftReal g)).mp e
  rw [TwoCusps.identity, TwoCusps.at_W C H J a b one_pos hn] at z
  have v : Kuz.geo q b 1 n (B17.liftReal g) =
      Moves.side C H J b (B17.liftReal g) 1 n := z
  refine ⟨C,H,J,a,?_⟩
  rw [geo_eq_tsum, tsum_eq_single c] at v
  · exact v
  · intro d hd
    change geoWeight q b 1 n d * (g (node q 1 n d) : ℂ) = 0
    rw [off d hd,Complex.ofReal_zero,mul_zero]

theorem trace (p : Input) (s : Mixed18.SieveInfty) : Concrete23 := by
  obtain ⟨D,h⟩ := s
  apply (Minimal.trace_iff ⟨D,(Rotate.theorem2 D).mpr h⟩).mpr
  exact K10.first_of_single Proven.topa (Rotate.sieve D h) (single p)

theorem iff_trace (a : DuoR42.Hol) (b : DuoR42.Maa) : Input ↔ Concrete23 :=
  ⟨fun p => trace p (GroundR42.sieve a b),
    fun v => restrict ((GroundR42.iff_fricke a b).mpr v)⟩

theorem data (p : Input) (a : DuoR42.Hol) (b : DuoR42.Maa) (w : GateR42.AtInfinity) :
    T17Data ∧ F07Data :=
  GroundR42.data ((GroundR42.iff_fricke a b).mpr ((iff_trace a b).mp p)) a b w

#print axioms restrict
#print axioms single
#print axioms trace
#print axioms iff_trace
#print axioms data
end WindowR42
end R42
end GoldbachBelowTwo.Hydra051.Independent
