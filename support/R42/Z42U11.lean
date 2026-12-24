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
namespace Lemma11
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The coefficient normalization contributes exactly four times the frequency. -/
theorem maass_norm_sq (n : ℕ) (z : ℂ) :
    ‖(2 * (Real.sqrt n : ℂ)) * z‖^2 = 4 * ((n : ℝ) * ‖z‖^2) := by
  rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_assoc]
  norm_num

/-- The identity holds for every cutoff and frequency, even at frequency zero. -/
theorem maass_sum (D : Original.Bases) (q : ℕ) [NeZero q] (T : ℝ) (n : ℕ) :
    (∑ j ∈ mc17 ((D.atQ q).S.base (D.atQ q).H).discrete T,
      ‖(2 * (Real.sqrt n : ℂ)) * (D.atQ q).S.F.rhoW j 1 n‖^2 /
        (Complex.cosh (Real.pi * (D.atQ q).S.t j)).re) =
    4 * (∑ j ∈ mc17 ((D.atQ q).S.base (D.atQ q).H).discrete T,
      (n : ℝ) * ‖(D.atQ q).S.F.rhoW j 1 n‖^2 /
        (Complex.cosh (Real.pi * (D.atQ q).S.t j)).re) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [maass_norm_sq, mul_div_assoc]

/-- Rescale the uniform constant independently of the level, cutoff and frequency. -/
theorem uniform_maass (D : Original.Bases) :
    R28.Lemma44.FirstInfinity D ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
          (∑ j ∈ mc17 ((D.atQ q).S.base (D.atQ q).H).discrete T,
            ‖(2 * (Real.sqrt n : ℂ)) * (D.atQ q).S.F.rhoW j 1 n‖^2 /
              (Complex.cosh (Real.pi * (D.atQ q).S.t j)).re) ≤
            M * R28.Lemma44.reduced q n T ε := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  constructor
  · intro h ε hε
    obtain ⟨M, hM, bound⟩ := h ε hε
    refine ⟨4 * M, mul_pos h4 hM, ?_⟩
    intro q _ T hT n hn
    rw [maass_sum, mul_assoc (4 : ℝ) M]
    exact mul_le_mul_of_nonneg_left (bound q T hT n hn) h4.le
  · intro h ε hε
    obtain ⟨M, hM, bound⟩ := h ε hε
    refine ⟨M / 4, div_pos hM h4, ?_⟩
    intro q _ T hT n hn
    rw [div_mul_eq_mul_div, le_div_iff₀' h4, ← maass_sum D q T n]
    exact bound q T hT n hn

#print axioms maass_norm_sq
#print axioms maass_sum
#print axioms uniform_maass

end Lemma11
end R42
end GoldbachBelowTwo.Hydra051.Independent
