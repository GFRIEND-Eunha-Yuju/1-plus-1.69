import GramR43
import SelectedR42
import PhaseR42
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
namespace R43
open R42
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
namespace WindowR43
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open R11.H10 R11.Sampling R11.Moves
variable {h n : ℕ} {b : Bool} {f g : ℝ → ℂ}

open R28.Lemma42 R28.Lemma44 R42.QuadR42 R42.DuoR42

open GramR43

def price (x : ℝ) := (Complex.cosh (Real.pi * spec x)).re

theorem row (D : Original.Bases) (q : ℕ) [NeZero q] (j n : ℕ) (z : ℂ) :
    z * (mode D q j n * (2 * (Real.sqrt (n:ℝ) : ℂ))) =
      (2*z) * H17.coeff (D q) 1 j n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [H17.coeff]
  have id : mode D q j n = Kuz.Fiber.rho (D q) 1 j n :=
    ModesR42.disc (D q) j false false hn
  rw [id,H17.coeff,Int.natAbs_natCast]
  ring

theorem grouped (D : Original.Bases) (q : ℕ) [NeZero q] (K N : ℝ) (a : ℕ → ℂ) :
    maaSum D q K N a = ∑ x ∈ (windowDI D q K).image (D q).ev,
      (∑' j : H17.Block (D q) x, GramR43.energy (D q) (dyadic N) (fun n => 2*a n) j) /
      price x := by
  let F := GramR43.energy (D q) (dyadic N) (fun n => 2*a n)
  let G := fun i => F i / price ((D q).ev i)
  have e : maaSum D q K N a = ∑ i ∈ windowDI D q K, G i := by
    unfold maaSum
    simp_rw [row D q]
    rfl
  rw [e, R15.L07.sum_blocks (D q) G (windowDI D q K) (fun x => ‖spec x‖ ≤ K)
    (mem_windowDI D q K)]
  apply Finset.sum_congr rfl
  intro x _
  rw [← tsum_div_const]
  refine tsum_congr fun j => ?_
  have eq : (D q).ev j = x := j.property
  dsimp only [G,F]
  rw [eq]

theorem maa (D E : Original.Bases) : maaSum D = maaSum E := by
  funext q inst K N a
  rw [grouped,grouped,GramR43.image_eq D E]
  simp only [GramR43.block_energy (D q) (E q)]

theorem hol (D E : Original.Bases) : holSum D = holSum E := by
  rw [DuoR42.hol_eq,DuoR42.hol_eq,R37.Lemma20.independent_hol D E]

#print axioms row
#print axioms grouped
#print axioms maa
#print axioms hol
end WindowR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
