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
namespace Lemma09
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open WitnessMove Paper39 P39

theorem match_t (D : Original.Bases) (q : ℕ) [NeZero q] (i : ℕ) :
    (D.atQ q).S.t i = spec ((D q).ev i) :=
  (congrFun (D.atQ q).branch i).trans
    (congrArg spec (congrFun (R10.G15.level_data (D q)).1 i))

theorem match_window (D : Original.Bases) (q : ℕ) [NeZero q] (T : ℝ) (hT : 1 ≤ T) :
    mc17 ((D.atQ q).S.base (D.atQ q).H).discrete T = R28.Lemma42.windowDI D q T := by
  ext i
  rw [R9.F02.mem_window _ _ hT, match_t, R28.Lemma42.mem_windowDI]

theorem match_rho (D : Original.Bases) (q : ℕ) [NeZero q] (i : ℕ) (n : ℤ)
    (hn : n ≠ 0) :
    (D.atQ q).S.F.rhoW i 1 n = Fiber.rho (D q) 1 i n :=
  Fiber.read (D q) 1 (charts (NeZero.pos q)).1 i hn

/-- The recovered coefficient uses the zero convention at the missing mode. -/
theorem match_rho_normalized (D : Original.Bases) (q : ℕ) [NeZero q] (i : ℕ) (n : ℤ) :
    (if n = 0 then 0 else (D.atQ q).S.F.rhoW i 1 n) = Fiber.rho (D q) 1 i n := by
  by_cases hn : n = 0
  · subst n
    simp [Fiber.rho, R10.G09.coeff]
  · rw [ite_eq_right hn, match_rho D q i n hn]

/-- Exact remaining condition for the unmodified stored column. -/
theorem match_rho_all_iff (D : Original.Bases) (q : ℕ) [NeZero q] (i : ℕ) :
    (∀ n : ℤ, (D.atQ q).S.F.rhoW i 1 n = Fiber.rho (D q) 1 i n) ↔
      (D.atQ q).S.F.rhoW i 1 0 = 0 := by
  constructor
  · intro h
    exact (h 0).trans (by simp [Fiber.rho, R10.G09.coeff])
  · intro h n
    rw [← match_rho_normalized]
    split
    · subst n
      exact h
    · rfl

/-- The two equalities guaranteed by `at_level` allow any stored zero mode.
This concerns admissible witnesses, without identifying the chosen one. -/
theorem level_zero_mode_free (D : Original.Bases) (q : ℕ) [NeZero q] (c : ℂ) :
    ∃ A : R7.Level q, A.S.F.ev = (D q).ev ∧ A.S.F.form = (D q).form ∧
      ∀ i : ℕ, A.S.F.rhoW i 1 0 = c := by
  have reset {t : ℂ} {r : ℤ → ℂ} {g : ℍ → ℂ} (h : B9.Fourier t r g) :
      B9.Fourier t (fun n ↦ if n = 0 then c else r n) g := by
    intro w
    have step (j : ℕ) :
        B9.wave t (fun n ↦ if n = 0 then c else r n) w (j+1) = B9.wave t r w (j+1) := by
      have hn : (↑(j+1) : ℤ) ≠ 0 := by omega
      simp only [B9.wave, ite_eq_right hn, ite_eq_right (neg_ne_zero.mpr hn)]
    simp_rw [step]
    exact h w
  let A := D.atQ q
  let F : Maa := { A.S.F with rhoW := fun i σ n ↦ if n = 0 then c else A.S.F.rhoW i σ n }
  let S : R6.Bare q :=
    ⟨F, A.S.spectrum, ⟨A.S.rows.positive, A.S.rows.fourier, A.S.rows.gram, A.S.rows.dense⟩,
      A.S.t, A.S.eig, fun i ↦ reset (A.S.left i), fun i ↦ reset (A.S.right i)⟩
  let B : R7.Level q := { A with
    S := S
    branch := A.branch
    spatial := fun σ hσ i ↦ reset (A.spatial σ hσ i) }
  exact ⟨B, (R10.G15.level_data (D q)).1, (R10.G15.level_data (D q)).2, fun _ ↦ rfl⟩

#print axioms match_t
#print axioms match_window
#print axioms match_rho
#print axioms match_rho_normalized
#print axioms match_rho_all_iff
#print axioms level_zero_mode_free

end Lemma09
end R42
end GoldbachBelowTwo.Hydra051.Independent
