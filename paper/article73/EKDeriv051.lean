import EKLimit051

/-! # Real argument derivatives of the V7 half-line integral for K_{2it}

The moment index counts powers of `-cosh u`. The domination is local in the
positive argument and independent of the real order parameter `t`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter Topology GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.EKLimit

/-- The original integrand with the multiplier for `j` real argument derivatives. -/
def kSlice (t : ℝ) (j : ℕ) (x u : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (2 * Complex.I * t * u) *
    (-(Real.cosh u : ℂ)) ^ j

/-- Signed moments, with exactly the measure and domain of the V7 definition. -/
def kMoment (t : ℝ) (j : ℕ) (x : ℝ) : ℂ := ∫ u in Ioi (0 : ℝ), kSlice t j x u

theorem kMoment_zero (t : ℝ) : kMoment t 0 = besselK (2 * Complex.I * t) := by
  funext x
  simp only [kMoment, kSlice, pow_zero, mul_one, besselK]

private theorem kSlice_continuous (t : ℝ) (j : ℕ) (x : ℝ) : Continuous (kSlice t j x) := by
  unfold kSlice
  fun_prop

private theorem kSlice_hasDerivAt (t : ℝ) (j : ℕ) (x u : ℝ) :
    HasDerivAt (fun y ↦ kSlice t j y u) (kSlice t (j + 1) x u) x := by
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y * Real.cosh u))
      (Real.exp (-x * Real.cosh u) * (-Real.cosh u)) x := by
    simpa using ((hasDerivAt_id' x).neg.mul_const (Real.cosh u)).exp
  have h := (he.ofReal_comp.mul_const (Complex.cosh (2 * Complex.I * t * u))).mul_const
    ((-(Real.cosh u : ℂ)) ^ j)
  unfold kSlice
  convert h using 1
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, pow_succ]
  ring

/-- Reserve `exp (-a * cosh u)` for integrability and absorb every polynomial factor
into the remaining exponential, uniformly for `y ≥ 2a`. -/
theorem kSlice_bound (t : ℝ) (j : ℕ) {a y u : ℝ} (ha : 0 < a) (hy : 2 * a ≤ y)
    (hu : 0 < u) : ‖kSlice t j y u‖ ≤
      (j.factorial : ℝ) / a ^ j * Real.exp (-a * Real.cosh u) := by
  have hc := Real.cosh_pos u
  have hf : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have ho : ‖Complex.cosh (2 * Complex.I * t * u)‖ ≤ 1 := by
    simpa using norm_cosh_order_le (t : ℂ) hu
  have hp : Real.cosh u ^ j ≤ (j.factorial : ℝ) / a ^ j * Real.exp (a * Real.cosh u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha j), mul_comm _ (a ^ j), ← mul_pow,
      mul_comm (j.factorial : ℝ)]
    exact (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (a * Real.cosh u) (by positivity) j)
  rw [kSlice, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    norm_pow, norm_neg, Complex.norm_of_nonneg hc.le]
  calc
    _ ≤ Real.exp (-y * Real.cosh u) * ((j.factorial : ℝ) / a ^ j * Real.exp (a * Real.cosh u)) :=
      mul_le_mul (mul_le_of_le_one_right (Real.exp_pos _).le ho) hp (by positivity)
        (Real.exp_pos _).le
    _ = (j.factorial : ℝ) / a ^ j * Real.exp (-y * Real.cosh u + a * Real.cosh u) := by
      rw [mul_left_comm, ← Real.exp_add]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hc.le

theorem kSlice_integrable (t : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (kSlice t j x) (Ioi (0 : ℝ)) := by
  have ha : 0 < x / 2 := by positivity
  refine ((inner_integrable ha).integrable.const_mul ((j.factorial : ℝ) / (x / 2) ^ j)).mono'
    (kSlice_continuous t j x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact kSlice_bound t j ha (by linarith) hu

/-- Each differentiation is justified on a fixed neighbourhood of the given `x > 0`. -/
theorem kMoment_hasDerivAt (t : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (kMoment t j) (kMoment t (j + 1) x) x := by
  let a := x / 4
  have ha : 0 < a := by unfold a; positivity
  have hs : Ioi (2 * a) ∈ 𝓝 x := Ioi_mem_nhds (by unfold a; linarith)
  have hB := (inner_integrable ha).integrable.const_mul (((j + 1).factorial : ℝ) / a ^ (j + 1))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kSlice t j)
    (F' := kSlice t (j + 1)) hs
    (.of_forall fun y ↦ (kSlice_continuous t j y).aestronglyMeasurable)
    (kSlice_integrable t j hx).integrable (kSlice_continuous t (j + 1) x).aestronglyMeasurable
    ?_ hB (.of_forall fun u y _ ↦ kSlice_hasDerivAt t j y u)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  intro y hy
  exact kSlice_bound t (j + 1) ha (le_of_lt hy) hu

/-- Only positive arguments are used when identifying derivatives with moments. -/
theorem iteratedDeriv_besselK_real (t : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (besselK (2 * Complex.I * t)) x = kMoment t j x := by
  induction j generalizing x with
  | zero => rw [iteratedDeriv_zero, kMoment_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (kMoment_hasDerivAt t j hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ih hy

/-- First derivative with respect to the real argument, not the order. -/
theorem besselK_real_hasDerivAt (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselK (2 * Complex.I * t))
      (∫ u in Ioi (0 : ℝ), (Real.exp (-x * Real.cosh u) : ℂ) *
        Complex.cosh (2 * Complex.I * t * u) * (-(Real.cosh u : ℂ))) x := by
  have h := kMoment_hasDerivAt t 0 hx
  rw [kMoment_zero] at h
  simpa only [kMoment, kSlice, Nat.zero_add, pow_one] using h

/-- Second derivative of the actual V7 kernel; the square has positive sign. -/
theorem besselK_real_hasDerivAt_deriv (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (besselK (2 * Complex.I * t)))
      (∫ u in Ioi (0 : ℝ), (Real.exp (-x * Real.cosh u) : ℂ) *
        Complex.cosh (2 * Complex.I * t * u) * (Real.cosh u : ℂ) ^ 2) x := by
  have h : HasDerivAt (deriv (besselK (2 * Complex.I * t))) (kMoment t 2 x) x := by
    apply (kMoment_hasDerivAt t 1 hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simpa only [iteratedDeriv_one] using iteratedDeriv_besselK_real t 1 hy
  simpa only [kMoment, kSlice, neg_sq] using h

private theorem kMoment_contDiffOn (t : ℝ) (n j : ℕ) :
    ContDiffOn ℝ n (kMoment t j) (Ioi (0 : ℝ)) := by
  have hd (i : ℕ) : DifferentiableOn ℝ (kMoment t i) (Ioi (0 : ℝ)) :=
    fun _ hx ↦ (kMoment_hasDerivAt t i hx).differentiableAt.differentiableWithinAt
  induction n generalizing j with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using (hd j).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hd j, by simp, (ih (j + 1)).congr ?_⟩
    exact fun _ hx ↦ (kMoment_hasDerivAt t j hx).deriv

/-- The real-argument kernel is C² throughout the open positive half-line. -/
theorem besselK_real_contDiffOn (t : ℝ) :
    ContDiffOn ℝ 2 (besselK (2 * Complex.I * t)) (Ioi (0 : ℝ)) := by
  simpa only [kMoment_zero, Nat.cast_ofNat] using kMoment_contDiffOn t 2 0

#print axioms kMoment_zero
#print axioms kSlice_bound
#print axioms kSlice_integrable
#print axioms kMoment_hasDerivAt
#print axioms iteratedDeriv_besselK_real
#print axioms besselK_real_hasDerivAt
#print axioms besselK_real_hasDerivAt_deriv
#print axioms besselK_real_contDiffOn

end GoldbachBelowTwo.Hydra051.EKLimit
