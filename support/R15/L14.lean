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

namespace L14

open WitnessMove Paper39 P39

/-- A unit sample at index `n`. -/
def deltaAt (n j : ℕ) : ℂ := if j = n then 1 else 0

/-- A band containing the sample evaluates a linear sum exactly. -/
theorem sum_delta_mul_of_mem {N : ℝ} {n : ℕ} (hn : n ∈ dyadic N) (b : ℕ → ℂ) :
    (∑ j ∈ dyadic N, deltaAt n j * b j) = b n := by
  rw [Finset.sum_eq_single_of_mem n hn]
  · simp [deltaAt]
  · intro j _ hj
    simp [deltaAt, hj]

/-- The band norm is one even if the sample is not at the right endpoint. -/
theorem bandNorm_delta_of_mem {N : ℝ} {n : ℕ} (hn : n ∈ dyadic N) :
    bandNorm N (deltaAt n) = 1 := by
  rw [bandNorm, Finset.sum_eq_single_of_mem n hn]
  · simp [deltaAt]
  · intro j _ hj
    simp [deltaAt, hj]

theorem mem_dyadic_half {n : ℕ} (hn : 0 < n) : n ∈ dyadic ((n : ℝ) / 2) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (dyadic_ends n (show (1 : ℝ) / 2 ≤ (n : ℝ) / 2 by linarith)).mpr
    ⟨by linarith, by linarith⟩

/-- At half the index the sample lies precisely on the included upper edge. -/
theorem delta_half {n : ℕ} (hn : 0 < n) :
    bandNorm ((n : ℝ) / 2) (deltaAt n) = 1 ∧
      ∀ j : ℕ, deltaAt n j ≠ 0 →
        (n : ℝ) / 2 < (j : ℝ) ∧ (j : ℝ) ≤ 2 * ((n : ℝ) / 2) := by
  refine ⟨bandNorm_delta_of_mem (mem_dyadic_half hn), ?_⟩
  intro j hj
  have h : j = n := by
    by_contra hne
    exact hj (ite_eq_right hne)
  subst j
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor <;> linarith

/-- Keep the exact scaling factor for a real scale and real exponent. -/
theorem diagonal_le_scaled {x q T d p : ℝ} (hx : 0 ≤ x) (hq : 0 < q) (hd : 0 < d)
    (h : x ^ p ≤ q * T ^ 2) :
    T ^ 2 + 1 / q * (x / d) ^ p ≤ (1 + 1 / d ^ p) * T ^ 2 := by
  have hb : x ^ p / q ≤ T ^ 2 := (div_le_iff₀ hq).mpr (by rw [mul_comm]; exact h)
  rw [Real.div_rpow hx hd.le, one_div_mul_eq_div, div_right_comm, add_mul, one_mul,
    one_div_mul_eq_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hb (Real.rpow_nonneg hd.le p))

/-- The half-scale bound improves to 3/2, including the endpoint ε = 0. -/
theorem diagonal_le_three_halves {x q T ε : ℝ} (hx : 0 ≤ x) (hq : 0 < q) (hε : 0 ≤ ε)
    (h : x ^ (1 + ε) ≤ q * T ^ 2) :
    T ^ 2 + 1 / q * (x / 2) ^ (1 + ε) ≤ (3 / 2 : ℝ) * T ^ 2 := by
  have hp : (2 : ℝ) ≤ 2 ^ (1 + ε) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (1 : ℝ) ≤ 1 + ε by linarith)
  have hi : (1 : ℝ) / 2 ^ (1 + ε) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hp
  refine (diagonal_le_scaled hx hq (by norm_num : (0 : ℝ) < 2) h).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hi]) (sq_nonneg T)

/-- The diagonal estimate in natural-index and natural-modulus form. -/
theorem diagonal_le {n q : ℕ} {T ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (h : (n : ℝ) ^ (1 + ε) ≤ (q : ℝ) * T ^ 2) :
    T ^ 2 + 1 / (q : ℝ) * ((n : ℝ) / 2) ^ (1 + ε) ≤ 2 * T ^ 2 := by
  refine (diagonal_le_three_halves (Nat.cast_nonneg n) (Nat.cast_pos.mpr hq) hε.le h).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg T)

#print axioms sum_delta_mul_of_mem
#print axioms bandNorm_delta_of_mem
#print axioms mem_dyadic_half
#print axioms delta_half
#print axioms diagonal_le_scaled
#print axioms diagonal_le_three_halves
#print axioms diagonal_le

end L14
end R15
end GoldbachBelowTwo.Hydra051.Independent
