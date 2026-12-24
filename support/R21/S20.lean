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

namespace Cell20

variable {ι : Type*} [Fintype ι] {L R : ℕ → ℂ} {X Y : ℝ → ι → ℂ} {A B : ℝ}

/-- Young's inequality with a free real parameter for a single spectral coefficient. -/
lemma coeff_young (u : ℝ) (z w : ℂ) :
    2 * u * ‖conj z * w‖ ≤ u ^ 2 * ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_mul, Complex.norm_conj]
  linarith only [sq_nonneg (u * ‖z‖ - ‖w‖)]

/-- Young's inequality for a finite fiber, with the norm outside the pairing. -/
lemma fiber_young (u : ℝ) (x y : ι → ℂ) :
    2 * u * ‖∑ j, conj (x j) * y j‖ ≤
      u ^ 2 * (∑ j, ‖x j‖ ^ 2) + ∑ j, ‖y j‖ ^ 2 := by
  by_cases hu : 0 ≤ u
  · calc
      _ ≤ 2 * u * ∑ j, ‖conj (x j) * y j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ coeff_young u (x j) (y j)
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * u ≤ 0)
      (norm_nonneg _)).trans (by positivity)

/-- Absolute convergence on the discrete spectrum, independently of the energy caps. -/
theorem summable_norm_spectral_mul
    (hL : Summable fun i ↦ ‖L i‖ ^ 2) (hR : Summable fun i ↦ ‖R i‖ ^ 2) :
    Summable fun i ↦ ‖conj (L i) * R i‖ := by
  refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) ?_ (hL.add hR)
  intro i
  linarith only [coeff_young 1 (L i) (R i), norm_nonneg (conj (L i) * R i)]

/-- Convergence of the discrete complex pairing itself. -/
theorem summable_spectral_mul
    (hL : Summable fun i ↦ ‖L i‖ ^ 2) (hR : Summable fun i ↦ ‖R i‖ ^ 2) :
    Summable fun i ↦ conj (L i) * R i :=
  Summable.of_norm (summable_norm_spectral_mul hL hR)

/-- Integrability of the complex pairing from coordinate measurability and total energies. -/
theorem integrable_spectral_pair
    (hmX : ∀ j, AEMeasurable (fun t ↦ X t j) volume)
    (hmY : ∀ j, AEMeasurable (fun t ↦ Y t j) volume)
    (hX : Integrable fun t ↦ ∑ j, ‖X t j‖ ^ 2)
    (hY : Integrable fun t ↦ ∑ j, ‖Y t j‖ ^ 2) :
    Integrable fun t ↦ ∑ j, conj (X t j) * Y t j := by
  refine (hX.add hY).mono' ?_ (ae_of_all _ fun t ↦ ?_)
  · apply AEMeasurable.aestronglyMeasurable
    exact Finset.aemeasurable_fun_sum _ fun j _ ↦
      (Complex.continuous_conj.measurable.comp_aemeasurable (hmX j)).mul (hmY j)
  · change ‖∑ j, conj (X t j) * Y t j‖ ≤ (∑ j, ‖X t j‖ ^ 2) + ∑ j, ‖Y t j‖ ^ 2
    linarith only [fiber_young 1 (X t) (Y t), norm_nonneg (∑ j, conj (X t j) * Y t j)]

/-- Removing the continuous weight costs at most the factor 4π in the squared energy. -/
lemma unweight_energy {d c a : ℝ} (hd : 0 ≤ d)
    (h : d + 1 / (4 * Real.pi) * c ≤ a ^ 2) :
    d + c ≤ 4 * Real.pi * a ^ 2 := by
  have hk : 1 ≤ 4 * Real.pi := by linarith only [Real.two_le_pi]
  have hp : 0 < 4 * Real.pi := by linarith only [hk]
  calc
    _ ≤ 4 * Real.pi * d + c := add_le_add (le_mul_of_one_le_left hd hk) le_rfl
    _ = 4 * Real.pi * (d + 1 / (4 * Real.pi) * c) := by
      rw [mul_add, ← mul_assoc (4 * Real.pi) (1 / _) c, mul_one_div, div_self hp.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le

/-- Recover the geometric mean without dividing by either cap, even when a cap vanishes. -/
lemma bound_of_young {s p q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : p ≤ 4 * Real.pi * A ^ 2) (hq : q ≤ 4 * Real.pi * B ^ 2)
    (h : ∀ u : ℝ, 2 * u * s ≤ u ^ 2 * p + q) :
    s ≤ 4 * Real.pi * A * B := by
  have hpoly (u : ℝ) :
      0 ≤ 4 * Real.pi * A ^ 2 * (u * u) + (-2 * s) * u + 4 * Real.pi * B ^ 2 := by
    linarith only [h u, mul_le_mul_of_nonneg_left hp (sq_nonneg u), hq]
  have hdisc := discrim_le_zero hpoly
  unfold discrim at hdisc
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hdisc]

/-- The unweighted absolute spectral pairing is bounded by 4πAB from weighted Parseval
bounds. The integral hypotheses use the sum of squared coordinate norms. -/
theorem weighted_spectral_estimate
    (hL : Summable fun i ↦ ‖L i‖ ^ 2) (hR : Summable fun i ↦ ‖R i‖ ^ 2)
    (hmX : ∀ j, AEMeasurable (fun t ↦ X t j) volume)
    (hmY : ∀ j, AEMeasurable (fun t ↦ Y t j) volume)
    (hX : Integrable fun t ↦ ∑ j, ‖X t j‖ ^ 2)
    (hY : Integrable fun t ↦ ∑ j, ‖Y t j‖ ^ 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hLX : (∑' i, ‖L i‖ ^ 2) + 1 / (4 * Real.pi) * (∫ t, ∑ j, ‖X t j‖ ^ 2) ≤ A ^ 2)
    (hRY : (∑' i, ‖R i‖ ^ 2) + 1 / (4 * Real.pi) * (∫ t, ∑ j, ‖Y t j‖ ^ 2) ≤ B ^ 2) :
    (∑' i, ‖conj (L i) * R i‖) + (∫ t, ‖∑ j, conj (X t j) * Y t j‖) ≤
      4 * Real.pi * A * B := by
  have hd := summable_norm_spectral_mul hL hR
  have hc := (integrable_spectral_pair hmX hmY hX hY).norm
  refine bound_of_young hA hB (unweight_energy (tsum_nonneg fun i ↦ sq_nonneg _) hLX)
    (unweight_energy (tsum_nonneg fun i ↦ sq_nonneg _) hRY) ?_
  intro u
  have hd' := (hd.mul_left (2 * u)).tsum_le_tsum
    (fun i ↦ coeff_young u (L i) (R i)) ((hL.mul_left (u ^ 2)).add hR)
  rw [hd.tsum_mul_left, (hL.mul_left (u ^ 2)).tsum_add hR, hL.tsum_mul_left] at hd'
  have hc' := integral_mono (hc.const_mul (2 * u)) ((hX.const_mul (u ^ 2)).add hY)
    (fun t ↦ fiber_young u (X t) (Y t))
  rw [integral_const_mul, integral_add' (hX.const_mul (u ^ 2)) hY, integral_const_mul] at hc'
  linarith only [hd', hc']

/-- Passing from coordinate L² to the finite fiber's squared Euclidean norm. -/
lemma integrable_energy_of_memLp (hX : ∀ j, MemLp (fun t ↦ X t j) 2 volume) :
    Integrable fun t ↦ ∑ j, ‖X t j‖ ^ 2 := by
  exact integrable_finsetSum _ fun j _ ↦
    (memLp_two_iff_integrable_sq_norm (hX j).aestronglyMeasurable).mp (hX j)

/-- Coordinate L² version. Apply `Summable.of_norm` to the first conclusion for the complex
series and `Integrable.norm` to the second for the absolute integral. -/
theorem weighted_spectral_of_memLp
    (hL : Summable fun i ↦ ‖L i‖ ^ 2) (hR : Summable fun i ↦ ‖R i‖ ^ 2)
    (hX : ∀ j, MemLp (fun t ↦ X t j) 2 volume)
    (hY : ∀ j, MemLp (fun t ↦ Y t j) 2 volume)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hLX : (∑' i, ‖L i‖ ^ 2) + 1 / (4 * Real.pi) * (∫ t, ∑ j, ‖X t j‖ ^ 2) ≤ A ^ 2)
    (hRY : (∑' i, ‖R i‖ ^ 2) + 1 / (4 * Real.pi) * (∫ t, ∑ j, ‖Y t j‖ ^ 2) ≤ B ^ 2) :
    (Summable fun i ↦ ‖conj (L i) * R i‖) ∧
    (Integrable fun t ↦ ∑ j, conj (X t j) * Y t j) ∧
    (∑' i, ‖conj (L i) * R i‖) + (∫ t, ‖∑ j, conj (X t j) * Y t j‖) ≤
      4 * Real.pi * A * B := by
  have hmX := fun j ↦ (hX j).aemeasurable
  have hmY := fun j ↦ (hY j).aemeasurable
  have eX := integrable_energy_of_memLp hX
  have eY := integrable_energy_of_memLp hY
  exact ⟨summable_norm_spectral_mul hL hR, integrable_spectral_pair hmX hmY eX eY,
    weighted_spectral_estimate hL hR hmX hmY eX eY hA hB hLX hRY⟩

#print axioms coeff_young
#print axioms fiber_young
#print axioms summable_norm_spectral_mul
#print axioms summable_spectral_mul
#print axioms integrable_spectral_pair
#print axioms unweight_energy
#print axioms bound_of_young
#print axioms weighted_spectral_estimate
#print axioms integrable_energy_of_memLp
#print axioms weighted_spectral_of_memLp

end Cell20
end R21
end GoldbachBelowTwo.Hydra051.Independent
