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
namespace R35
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
namespace Lemma03
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem no_growth {f : ℝ → ℝ} {u A m : ℝ} (hu : 0 < f u)
    (bd : ∀ v, u ≤ v → f v ≤ A * Real.exp (m * v))
    (step : ∀ v, u ≤ v → Real.exp (m + 1) * f v ≤ f (v + 1)) : False := by
  have iter (n : ℕ) : Real.exp ((m + 1) * (n : ℝ)) * f u ≤ f (u + n) := by
    induction n with
    | zero => simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul, add_zero, le_refl]
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_comm ((m + 1) * (n : ℝ)),
        Real.exp_add, mul_assoc, ← add_assoc u]
      exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans
        (step (u + n) (le_add_of_nonneg_right (Nat.cast_nonneg n)))
  obtain ⟨n, hn⟩ := exists_nat_gt (A * Real.exp (m * u) / f u)
  have hbig : A * Real.exp (m * u) < Real.exp (n : ℝ) * f u := by
    apply (div_lt_iff₀ hu).mp
    exact hn.trans_le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  apply (not_lt_of_ge ((iter n).trans (bd (u + n) (le_add_of_nonneg_right (Nat.cast_nonneg n)))))
  calc
    A * Real.exp (m * (u + n)) = (A * Real.exp (m * u)) * Real.exp (m * n) := by
      rw [mul_add, Real.exp_add, mul_assoc]
    _ < (Real.exp (n : ℝ) * f u) * Real.exp (m * n) :=
      mul_lt_mul_of_pos_right hbig (Real.exp_pos _)
    _ = Real.exp ((m + 1) * (n : ℝ)) * f u := by
      rw [add_mul, one_mul, Real.exp_add, mul_comm _ (Real.exp (m * n)), mul_assoc]

#print axioms no_growth

end Lemma03
end R35
end GoldbachBelowTwo.Hydra051.Independent
