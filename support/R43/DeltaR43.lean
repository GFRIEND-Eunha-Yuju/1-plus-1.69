import Z43U11
import Z43U12
import Z43U13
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
namespace DeltaR43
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

def Near (q n : ℕ) (T ε : ℝ) : Prop :=
  (n : ℝ) ^ (1 + ε / 2) ≤ (q : ℝ) * T ^ 2 +
      ((q : ℝ) * n * T) ^ ε * Real.sqrt (q.gcd n) * Real.sqrt n

theorem nonneg (q n : ℕ) (T ε : ℝ) (ht : 1 ≤ T) : 0 ≤ reduced q n T ε := by
  have : 0 ≤ T := by linarith
  unfold reduced
  positivity

theorem delta {A : MomentDI} (a : EstimateDI A) (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
    ∀ n : ℕ, 1 ≤ n → Near q n T ε →
    A q T ((n : ℝ) / 2) (fun j ↦ if j = n then 1 else 0) ≤ M * reduced q n T ε := by
  obtain ⟨C,c⟩ := a (ε/2) (half_pos he)
  have hp : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max C 1 * 2,by positivity,?_⟩
  intro q inst T hT n hn h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have x := c q T hT ((n:ℝ) / 2) (by linarith) (fun j ↦ if j = n then 1 else 0)
  rw [Lemma11.cost q T (ε/2) hn] at x
  rw [mul_assoc]
  exact x.trans ((mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Lemma13.low hn hT he h) hp.le))

theorem maass {D : Original.Bases} (a : EstimateDI (maaSum D)) (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
    ∀ n : ℕ, 1 ≤ n → Near q n T ε → mc D q T n ≤ M * reduced q n T ε := by
  obtain ⟨C,c,h⟩ := delta a ε he
  refine ⟨C,c,?_⟩
  intro q inst T hT n hn w
  rw [← Lemma11.maass_delta D q T hn]
  exact h q T hT n hn w

theorem holomorphic {D : Original.Bases} (a : EstimateDI (holSum D)) (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
    ∀ n : ℕ, 1 ≤ n → Near q n T ε → hc q (D.atQ q).H T n ≤ M * reduced q n T ε := by
  obtain ⟨C,c,h⟩ := delta a ε he
  refine ⟨C/(4*Real.pi),by positivity,?_⟩
  intro q inst T hT n hn w
  have y := h q T hT n hn w
  rw [Lemma12.hol_delta D q T hn] at y
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 4*Real.pi),mul_comm]
  exact y

#print axioms delta
#print axioms maass
#print axioms holomorphic
end DeltaR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
