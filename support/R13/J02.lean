import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J02

variable {q : ℕ} {U σ : SL2R}

/-- For determinant one the same scalar clears the inverse entries. -/
theorem normalized_inv
    (hU : ∃ r : ℝ, r ≠ 0 ∧ ∀ i j, ∃ n : ℤ, r * ent U i j = n) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ i j, ∃ n : ℤ, r * ent U⁻¹ i j = n := by
  obtain ⟨r, hr, h⟩ := hU
  obtain ⟨e00, e01, e10, e11⟩ := lsEnt_inv U
  refine ⟨r, hr, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · change ∃ n : ℤ, r * ent U⁻¹ 0 0 = n
    rw [e00]
    exact h 1 1
  · obtain ⟨n, hn⟩ := h 0 1
    refine ⟨-n, ?_⟩
    change r * ent U⁻¹ 0 1 = ((-n : ℤ) : ℝ)
    rw [e01, mul_neg, hn, Int.cast_neg]
  · obtain ⟨n, hn⟩ := h 1 0
    refine ⟨-n, ?_⟩
    change r * ent U⁻¹ 1 0 = ((-n : ℤ) : ℝ)
    rw [e10, mul_neg, hn, Int.cast_neg]
  · change ∃ n : ℤ, r * ent U⁻¹ 1 1 = n
    rw [e11]
    exact h 0 0

/-- The image of a scaling cusp has nonzero integral projective coordinates.
This includes the point at infinity and permits either sign of the scalar. -/
theorem rational_mul (hσ : IsScalingMatrix q σ)
    (hU : ∃ r : ℝ, r ≠ 0 ∧ ∀ i j, ∃ n : ℤ, r * ent U i j = n) :
    ∃ A C : ℤ, (A ≠ 0 ∨ C ≠ 0) ∧
      ent (U * σ) 0 0 * C = ent (U * σ) 1 0 * A := by
  obtain ⟨a, c, hn, he⟩ := Review200.PrintedRaw.rational_cusp hσ
  obtain ⟨r, hr, h⟩ := hU
  choose m hm using h
  let v (i : Fin 2) : ℤ := m i 0 * a + m i 1 * c
  have hv (i : Fin 2) : (v i : ℝ) = r * (ent U i 0 * a + ent U i 1 * c) := by
    simp only [v, Int.cast_add, Int.cast_mul, ← hm]
    ring
  refine ⟨v 0, v 1, ?_, ?_⟩
  · by_contra! hz
    have h0 := hv 0
    have h1 := hv 1
    rw [hz.1, Int.cast_zero] at h0
    rw [hz.2, Int.cast_zero] at h1
    have hd := Review200.PrintedRaw.det_one U
    rcases hn with ha | hc
    · apply mul_ne_zero hr (Int.cast_ne_zero.mpr ha : (a : ℝ) ≠ 0)
      linear_combination -(ent U 1 1) * h0 + (ent U 0 1) * h1 - (r * a) * hd
    · apply mul_ne_zero hr (Int.cast_ne_zero.mpr hc : (c : ℝ) ≠ 0)
      linear_combination (ent U 1 0) * h0 - (ent U 0 0) * h1 - (r * c) * hd
  · rw [hv, hv, lsEnt_mul, lsEnt_mul]
    linear_combination r * (ent U 0 0 * ent U 1 1 - ent U 0 1 * ent U 1 0) * he

variable [NeZero q]

/-- A representative supplied by the incident cover at the image cusp. -/
theorem incident_pullback (J : Incident q) (hσ : IsScalingMatrix q σ)
    (hU : ∃ r : ℝ, r ≠ 0 ∧ ∀ i j, ∃ n : ℤ, r * ent U i j = n) :
    ∃ (j : J.ι) (γ : SL2R), InGamma0 q γ ∧
      ent (σ⁻¹ * U⁻¹ * γ * J.σ j) 1 0 = 0 := by
  obtain ⟨a, c, hn, he⟩ := rational_mul hσ hU
  obtain ⟨j, γ, hγ, hj⟩ := J.hc a c hn
  refine ⟨j, γ, hγ, ?_⟩
  rw [← mul_inv_rev, mul_assoc, lsEnt_mul, (lsEnt_inv (U * σ)).2.2.1,
    (lsEnt_inv (U * σ)).2.2.2]
  rcases hn with ha | hc
  · apply mul_right_cancel₀ (Int.cast_ne_zero.mpr ha : (a : ℝ) ≠ 0)
    linear_combination (ent (γ * J.σ j) 0 0) * he - (ent (U * σ) 0 0) * hj
  · apply mul_right_cancel₀ (Int.cast_ne_zero.mpr hc : (c : ℝ) ≠ 0)
    linear_combination (ent (γ * J.σ j) 1 0) * he - (ent (U * σ) 1 0) * hj

/-- Reverse the triangular equality and invert the level group element. -/
theorem incident_pushforward (J : Incident q) (hσ : IsScalingMatrix q σ)
    (hU : ∃ r : ℝ, r ≠ 0 ∧ ∀ i j, ∃ n : ℤ, r * ent U i j = n) :
    ∃ (j : J.ι) (γ : SL2R), InGamma0 q γ ∧
      ent ((J.σ j)⁻¹ * γ * U * σ) 1 0 = 0 := by
  obtain ⟨j, γ, hγ, he⟩ := incident_pullback J hσ hU
  refine ⟨j, γ⁻¹, inGamma0_inv hγ, ?_⟩
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using Projective59.reverse he

/-- The inverse correspondence needs no additional integrality assumption. -/
theorem incident_inverse (J : Incident q) (hσ : IsScalingMatrix q σ)
    (hU : ∃ r : ℝ, r ≠ 0 ∧ ∀ i j, ∃ n : ℤ, r * ent U i j = n) :
    ∃ (j : J.ι) (γ : SL2R), InGamma0 q γ ∧
      ent ((J.σ j)⁻¹ * γ * U⁻¹ * σ) 1 0 = 0 :=
  incident_pushforward J hσ (normalized_inv hU)

#print axioms normalized_inv
#print axioms rational_mul
#print axioms incident_pullback
#print axioms incident_pushforward
#print axioms incident_inverse

end J02
end R13
end GoldbachBelowTwo.Hydra051.Independent
