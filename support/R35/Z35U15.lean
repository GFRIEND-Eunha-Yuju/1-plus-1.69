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
namespace Lemma15
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open HurwitzZeta Real

/-- The zero-shift cosine kernel has a global inverse-square bound after removing its
constant mode. The quadratic term in the exponential series gives a summable fourth power. -/
theorem kernel : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → cosKernel 0 x - 1 ≤ C * x⁻¹ ^ 2 := by
  have hs : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 4)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 4)⁻¹) 1).2
        (Real.summable_nat_pow_inv.mpr (by decide))
  have hp : 0 < ∑' n : ℕ, (((n : ℝ) + 1) ^ 4)⁻¹ :=
    hs.tsum_pos (fun n ↦ by positivity) 0 (by norm_num)
  refine ⟨(4 / π ^ 2) * (∑' n : ℕ, (((n : ℝ) + 1) ^ 4)⁻¹), mul_pos (by positivity) hp, ?_⟩
  intro x hx
  have h0 : HasSum (fun n : ℕ ↦ 2 * Real.exp (-π * ((n : ℝ) + 1) ^ 2 * x))
      (cosKernel 0 x - 1) := by
    simpa using hasSum_nat_cosKernel₀ 0 hx
  refine hasSum_le ?_ h0 ((hs.hasSum.mul_left (4 / π ^ 2)).mul_right (x⁻¹ ^ 2))
  intro n
  have ht : 0 < π * ((n : ℝ) + 1) ^ 2 * x := by positivity
  have he : (π * ((n : ℝ) + 1) ^ 2 * x) ^ 2 / 2 ≤ Real.exp (π * ((n : ℝ) + 1) ^ 2 * x) := by
    linarith only [ht, Real.quadratic_le_exp_of_nonneg ht.le]
  rw [neg_mul, neg_mul, Real.exp_neg]
  calc
    _ ≤ 2 * ((π * ((n : ℝ) + 1) ^ 2 * x) ^ 2 / 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) he) (by norm_num)
    _ = _ := by
      field_simp
      ring

#print axioms kernel

end Lemma15
end R35
end GoldbachBelowTwo.Hydra051.Independent
