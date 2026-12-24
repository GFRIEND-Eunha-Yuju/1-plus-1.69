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
namespace R21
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

namespace Cell10

open R19.Heights19

/-- On a positive slice, the product of the two heights is exactly r² / 4. -/
theorem slice_eq_zero_of_sq_lt {b : ℝ → ℝ → ℂ} {a r : ℝ}
    (hsupp : ∀ u w : ℝ, 0 < u → 0 < w → b u w ≠ 0 → a ≤ u * w)
    (hr : 0 < r) (hlt : r ^ 2 < 4 * a) (s : ℝ) :
    slice b r s = 0 := by
  unfold Heights19.slice
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro w hw
  have hw' : 0 < w := hw
  have hz : b (Jacobian19.lower r w) w = 0 := by
    by_contra hn
    have hu : 0 < Jacobian19.lower r w := by unfold Jacobian19.lower; positivity
    have hp : Jacobian19.lower r w * w = r ^ 2 / 4 := by
      unfold Jacobian19.lower
      field_simp
    have h := hsupp _ _ hu hw' hn
    rw [hp] at h
    linarith only [h, hlt]
  rw [hz, zero_mul, zero_div]

/-- Vanishing of the slices below the threshold suffices on the whole geometric path. -/
theorem geometric_eq_zero_of_slice {B : ℝ → ℝ → ℂ} {a x : ℝ}
    (hzero : ∀ r : ℝ, 0 < r → r ^ 2 < 4 * a → ∀ s : ℝ, slice B r s = 0)
    (hx : 0 < x) (hlt : x ^ 2 < 4 * a) : geometric B x = 0 := by
  have hz (s : ℝ) : slice B (x / Real.sqrt (1 + s ^ 2)) s = 0 := by
    apply hzero _ (by positivity) _ s
    rw [div_pow, Real.sq_sqrt (by positivity)]
    exact lt_of_le_of_lt (div_le_self (sq_nonneg x) (le_add_of_nonneg_right (sq_nonneg s))) hlt
  simp only [Heights19.geometric, hz, zero_div, integral_zero]

theorem geometric_eq_zero_of_sq_lt {b : ℝ → ℝ → ℂ} {a x : ℝ}
    (hsupp : ∀ u w : ℝ, 0 < u → 0 < w → b u w ≠ 0 → a ≤ u * w)
    (hx : 0 < x) (hlt : x ^ 2 < 4 * a) : geometric b x = 0 :=
  geometric_eq_zero_of_slice (fun _ hr h ↦ slice_eq_zero_of_sq_lt hsupp hr h) hx hlt

variable {ι : Type*} {B : ℝ → ℝ → ℂ} {b : ι → ℝ → ℝ → ℂ} {a x : ℝ}

/-- The summed packet needs no support hypothesis of its own. -/
theorem geometric_eq_zero_of_hasSum_of_sq_lt
    (hsum : ∀ r : ℝ, 0 < r → ∀ s : ℝ, HasSum (fun i ↦ slice (b i) r s) (slice B r s))
    (hsupp : ∀ i u w, 0 < u → 0 < w → b i u w ≠ 0 → a ≤ u * w)
    (hx : 0 < x) (hlt : x ^ 2 < 4 * a) : geometric B x = 0 := by
  refine geometric_eq_zero_of_slice ?_ hx hlt
  intro r hr hr' s
  apply (hsum r hr s).unique
  simp only [fun i ↦ slice_eq_zero_of_sq_lt (hsupp i) hr hr' s, hasSum_zero]

/-- Pass a countable slice expansion through the geometric integral. The common lower
product bound confines every integrand to the same compact interval in s. -/
theorem hasSum_geometric [Countable ι] {C : ι → ℝ}
    (hsum : ∀ r : ℝ, 0 < r → ∀ s : ℝ, HasSum (fun i ↦ slice (b i) r s) (slice B r s))
    (hC : Summable C) (hC0 : ∀ i, 0 ≤ C i)
    (hbound : ∀ i r, 0 < r → ∀ s, ‖slice (b i) r s‖ ≤ 4 * C i)
    (ha : 0 < a) (hsupp : ∀ i u w, 0 < u → 0 < w → b i u w ≠ 0 → a ≤ u * w)
    (hx : 0 < x)
    (hcont : ∀ i, Continuous (fun s : ℝ ↦ slice (b i) (x / Real.sqrt (1 + s ^ 2)) s)) :
    HasSum (fun i ↦ geometric (b i) x) (geometric B x) := by
  let R := Real.sqrt (x ^ 2 / (4 * a))
  let K := Icc (-R) R
  have hout (s : ℝ) (hs : s ∉ K) : (x / Real.sqrt (1 + s ^ 2)) ^ 2 < 4 * a := by
    have h : x ^ 2 / (4 * a) < s ^ 2 := by
      by_contra! hle
      exact hs ((Real.sq_le (by positivity)).mp hle)
    rw [div_pow, Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)]
    have h' := (div_lt_iff₀ (by positivity : 0 < 4 * a)).mp h
    linarith only [h', ha]
  let bound := fun i : ι ↦ K.indicator (fun _ : ℝ ↦ 4 * C i)
  unfold Heights19.geometric
  refine MeasureTheory.hasSum_integral_of_dominated_convergence
    (F := fun i s ↦ slice (b i) (x / Real.sqrt (1 + s ^ 2)) s / (Real.sqrt (1 + s ^ 2) : ℂ))
    bound ?_ ?_ ?_ ?_ ?_
  · intro i
    apply Continuous.aestronglyMeasurable
    exact (hcont i).div (by fun_prop) (fun s ↦ Complex.ofReal_ne_zero.mpr (by positivity))
  · intro i
    filter_upwards with s
    dsimp only [bound]
    by_cases hs : s ∈ K
    · rw [Set.indicator_of_mem hs, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by positivity)]
      exact (hbound i _ (by positivity) s).trans
        (le_mul_of_one_le_right (mul_nonneg (by norm_num) (hC0 i))
          (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg s))))
    · rw [Set.indicator_of_notMem hs, slice_eq_zero_of_sq_lt (hsupp i) (by positivity)
        (hout s hs) s, zero_div, norm_zero]
  · filter_upwards with s
    by_cases hs : s ∈ K
    · simpa only [bound, Set.indicator_of_mem hs] using hC.mul_left 4
    · simp [bound, hs]
  · have heq : (fun s ↦ ∑' i, bound i s) =
        K.indicator (fun _ : ℝ ↦ ∑' i, 4 * C i) := by
      funext s
      by_cases hs : s ∈ K <;> simp [bound, hs]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  · filter_upwards with s
    exact (hsum _ (by positivity) s).div_const _

#print axioms slice_eq_zero_of_sq_lt
#print axioms geometric_eq_zero_of_slice
#print axioms geometric_eq_zero_of_sq_lt
#print axioms geometric_eq_zero_of_hasSum_of_sq_lt
#print axioms hasSum_geometric

end Cell10
end R21
end GoldbachBelowTwo.Hydra051.Independent
