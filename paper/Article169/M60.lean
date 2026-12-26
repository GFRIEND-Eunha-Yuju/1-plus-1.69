import Article169.M50

/-! Integrating finite weighted layers against the derivative of a power. -/
noncomputable section
set_option autoImplicit false

namespace Article169.M60
open Article169.M50 Finset Real MeasureTheory

private theorem step_eq (a c : ℝ) (j : ℕ) :
    (fun u : ℝ => (j : ℝ) * u^(j-1) * (if a ≤ u then c else 0)) =
      (Set.Ici a).indicator (fun u => (j : ℝ) * u^(j-1) * c) := by
  funext u
  simp only [Set.indicator, Set.mem_Ici, mul_ite, mul_zero]

private theorem step_integrable (a c T : ℝ) (j : ℕ) :
    IntervalIntegrable (fun u => (j : ℝ) * u^(j-1) * (if a ≤ u then c else 0))
      volume 0 T := by
  rw [step_eq, intervalIntegrable_iff]
  have hc : Continuous (fun u : ℝ => (j : ℝ) * u^(j-1) * c) := by fun_prop
  exact (intervalIntegrable_iff.mp (hc.intervalIntegrable 0 T)).indicator measurableSet_Ici

/-- Finite signed layers are integrable for arbitrary thresholds and endpoints. -/
theorem layer_integrable (s : Finset ℕ) (f x : ℕ → ℝ) (T : ℝ) (j : ℕ) :
    IntervalIntegrable (fun u => (j : ℝ) * u^(j-1) *
      (∑ p ∈ s, if x p ≤ u then f p else 0)) volume 0 T := by
  have h := IntervalIntegrable.sum s
    (f := fun p u => (j : ℝ) * u^(j-1) * (if x p ≤ u then f p else 0))
    (fun p _ => step_integrable (x p) (f p) T j)
  convert h using 1
  funext u
  rw [Finset.sum_apply, mul_sum]

private theorem step_integral {a T : ℝ} (c : ℝ) {j : ℕ} (hT : 0 < T) (hj : 1 ≤ j)
    (ha : 0 ≤ a ∧ a ≤ T) :
    (∫ u in (0 : ℝ)..T, (j : ℝ) * u^(j-1) * (if a ≤ u then c else 0)) =
      c * (T^j - a^j) := by
  have he : Set.Icc 0 T ∩ Set.Ici a = Set.Icc a T := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ha.1.trans h.1, h.2⟩, h.1⟩⟩
  rw [step_eq, intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ici, he, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha.2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hj]
  rw [show ((j-1 : ℕ) : ℝ) + 1 = j by exact_mod_cast Nat.sub_add_cancel hj,
    mul_div_cancel₀ _ (show (j : ℝ) ≠ 0 by positivity), mul_comm]

/-- A point at height x contributes from x through T, including the threshold. -/
theorem layer_integral (s : Finset ℕ) (f x : ℕ → ℝ) {T : ℝ} {j : ℕ}
    (hT : 0 < T) (hj : 1 ≤ j) (hx : ∀ p ∈ s, 0 ≤ x p ∧ x p ≤ T) :
    (∫ u in (0 : ℝ)..T, (j : ℝ) * u^(j-1) *
      (∑ p ∈ s, if x p ≤ u then f p else 0)) =
      ∑ p ∈ s, f p * (T^j - (x p)^j) := by
  simp only [mul_sum]
  rw [intervalIntegral.integral_finsetSum
    (f := fun p u => (j : ℝ) * u^(j-1) * (if x p ≤ u then f p else 0))
    (s := s) (fun p _ => step_integrable (x p) (f p) T j)]
  exact sum_congr rfl fun p hp => step_integral (f p) hT hj (hx p hp)

end Article169.M60
