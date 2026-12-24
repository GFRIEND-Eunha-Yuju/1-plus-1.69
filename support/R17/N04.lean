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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace N04

/-- Splitting the translated phase loses only the integral phase n * k. -/
theorem split (a c d x y : ℝ) (m n k : ℤ) (hc : c ≠ 0) :
    let z := x + (k : ℝ) + d / c
    eAdd ((m : ℝ) * (a / c - z / (c ^ 2 * (z ^ 2 + y ^ 2)))) * eAdd (-(n : ℝ) * x) =
      eAdd (((m : ℝ) * a + (n : ℝ) * d) / c) *
        eAdd (-((m : ℝ) * z) / (c ^ 2 * (z ^ 2 + y ^ 2)) - (n : ℝ) * z) := by
  intro z
  have hdiv : ((m : ℝ) * a + (n : ℝ) * d) / c =
      (m : ℝ) * (a / c) + (n : ℝ) * (d / c) := by
    apply (div_eq_iff hc).2
    rw [add_mul, mul_assoc, mul_assoc (n : ℝ), div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hc]
  have shift (u : ℝ) : eAdd (u + ((n * k : ℤ) : ℝ)) = eAdd u := by
    rw [Kl.eAdd_add, HoloAL.eAdd_intCast, mul_one]
  rw [← Kl.eAdd_add, ← Kl.eAdd_add, hdiv]
  symm
  rw [← shift]
  apply congrArg eAdd
  rw [Int.cast_mul]
  dsimp only [z]
  ring

/-- Orthogonality of the integral Fourier modes on the unit interval. -/
theorem delta (m n : ℤ) :
    (∫ x in (0 : ℝ)..1, eAdd ((m : ℝ) * x) * eAdd (-(n : ℝ) * x)) =
      if m = n then (1 : ℂ) else 0 := by
  have phase (x : ℝ) :
      eAdd ((m : ℝ) * x) * eAdd (-(n : ℝ) * x) = eAdd (((m - n : ℤ) : ℝ) * x) := by
    rw [← Kl.eAdd_add, Int.cast_sub, sub_eq_add_neg, add_mul]
  simp_rw [phase]
  by_cases h : m = n
  · subst n
    simp [eAdd, intervalIntegral.integral_const]
  · rw [ite_eq_right h]
    exact R6.C15.integral_mode_ne_zero (sub_ne_zero.mpr h)

#print axioms split
#print axioms delta

end N04
end R17
end GoldbachBelowTwo.Hydra051.Independent
