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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace L13
open Paper39 WitnessMove P39

/-- The squared scale contributes exactly one extra factor of 4π at each even weight. -/
theorem weight_normalization {k : ℕ} (hk : 2 ≤ k) (ek : Even k) (n : ℕ) (z : ℂ) :
    ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
        ((n : ℝ) * ‖z / (n : ℂ) ^ (k / 2)‖ ^ 2) =
      4 * Real.pi * (((k - 1).factorial : ℝ) *
        ‖z / (((4 * Real.pi * n : ℝ) : ℂ) ^ (k / 2))‖ ^ 2 * n) := by
  have he : k / 2 * 2 = k - 1 + 1 := by
    obtain ⟨d, hd⟩ := ek
    omega
  have hp : 0 < 4 * Real.pi := by positivity
  conv_rhs =>
    rw [Complex.ofReal_mul (4 * Real.pi) (n : ℝ), Complex.ofReal_natCast, mul_pow,
      div_mul_eq_div_div_swap, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hp.le, div_pow, ← pow_mul, he,
      pow_succ (4 * Real.pi) (k - 1), ← div_div,
      ← mul_div_assoc, div_mul_eq_mul_div, mul_div_cancel₀ _ hp.ne']
  ring

/-- The BHM diagonal equals 4π times the holomorphic sum in R9.Original.Point. -/
theorem qMoment_eq_four_pi_mul_hc17 (H : HolData) (F : Maa) (N n : ℕ) (hn : 0 < n) :
    B5.qMoment H N n = 4 * Real.pi *
      (∑ i ∈ hc17 (table F H) N, ((i.1.val - 1).factorial : ℝ) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (H.form i.1.val i.2)) /
          holoScale i.1.val n‖ ^ 2 * n) := by
  rw [← G14.third_sum (N : ℝ) n F H, Nat.floor_natCast]
  refine (G16.diagonal H N hn).symm.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hr, ek⟩ := Finset.mem_filter.mp hk
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    weight_normalization (Finset.mem_Icc.mp hr).1 ek n
      (PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (H.form k i)))

/-- The holomorphic window at height one contains no weights, for any frequency. -/
theorem hc17_sum_one (H : HolData) (F : Maa) (n : ℕ) :
    (∑ i ∈ hc17 (table F H) 1, ((i.1.val - 1).factorial : ℝ) *
      ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (H.form i.1.val i.2)) /
        holoScale i.1.val n‖ ^ 2 * n) = 0 := by
  rw [← G14.third_sum (1 : ℝ) n F H]
  simp

#print axioms weight_normalization
#print axioms qMoment_eq_four_pi_mul_hc17
#print axioms hc17_sum_one
end L13
end R15
end GoldbachBelowTwo.Hydra051.Independent
