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
namespace Lemma17
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open HurwitzZeta ThetaBase60

/-- A pointwise dual theta bound from a quadratic inverse bound on the cosine kernel. -/
theorem dual {q : ℕ} [NeZero q] (r : SeedMeasure60.Res q) {C L : ℝ}
    (hc : 0 < C) (hl : 0 < L)
    (kernel : ∀ x : ℝ, 0 < x → cosKernel 0 x - 1 ≤ C * x⁻¹ ^ 2)
    {z : ℍ} {Y t : ℝ} (hy : 1 ≤ Y) (ht : 1 ≤ t)
    (ha : ThetaBase60.AA q z.im ≤ L * Y) (hb : ThetaBase60.BB q z.im ≤ L * Y) :
    |ThetaBase60.dual r z t - ThetaBase60.res q| ≤
      ThetaBase60.res q * ((1 + C * L ^ 2) * (C * L ^ 2) + C * L ^ 2) * Y ^ 4 * t⁻¹ ^ 2 := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  obtain ⟨hA, hB⟩ := coeff_pos q z.im_pos
  let E := C * L ^ 2 * Y ^ 2 * t⁻¹ ^ 2
  have bound (A : ℝ) (h : 0 < A) (h' : A ≤ L * Y) : cosKernel 0 (t / A) - 1 ≤ E := by
    calc
      _ ≤ C * (t / A)⁻¹ ^ 2 := kernel _ (div_pos ht0 h)
      _ = C * (A * t⁻¹) ^ 2 := by rw [inv_div, div_eq_mul_inv]
      _ ≤ C * (L * Y * t⁻¹) ^ 2 := by gcongr
      _ = E := by unfold E; ring
  have hE : 0 ≤ E := by unfold E; positivity
  have hY : 1 ≤ Y ^ 2 := one_le_pow₀ hy
  have hsmall : E ≤ C * L ^ 2 * Y ^ 2 :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht))
  have hfactor : 1 + E ≤ (1 + C * L ^ 2) * Y ^ 2 := by
    rw [add_mul, one_mul]
    exact add_le_add hY hsmall
  rw [ThetaBase60.dual, lattice_sum r _ ht0, ← rootAB q z.im_pos]
  refine (ThetaSmall60.theta_error hA hB ht0 _ _ (bound _ hA ha) (bound _ hB hb)).trans ?_
  calc
    _ ≤ (Real.sqrt (AA q z.im) * Real.sqrt (BB q z.im))⁻¹ *
        (((1 + C * L ^ 2) * Y ^ 2) * E + Y ^ 2 * E) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hfactor hE)
        (le_mul_of_one_le_left hE hY)) (by positivity)
    _ = _ := by unfold E; ring

#print axioms dual

end Lemma17
end R35
end GoldbachBelowTwo.Hydra051.Independent
