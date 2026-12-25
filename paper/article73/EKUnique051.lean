import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Resolvent uniqueness for the even spectrum.  No positivity is imposed on the
    density. The positive reference measure need not be finite or atomless.
    The tests can be restricted to any nonzero positive sequence tending to zero. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKUnique
open MeasureTheory Filter Topology Set
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ} {f : α → ℂ}

private theorem bounded_test (hf : Integrable f μ) {g : α → ℝ}
    (hg : Measurable g) {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) :
    Integrable (fun x => g x • f x) μ := by
  refine (hf.norm.const_mul C).mono' (hg.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem test_lim (hf : Integrable f μ) {g : ℕ → α → ℝ} {v : α → ℝ}
    (hg : ∀ j, Measurable (g j)) {C : ℝ} (hb : ∀ j, ∀ᵐ x ∂μ, ‖g j x‖ ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => g j x) atTop (𝓝 (v x)))
    (he : ∀ j, (∫ x, g j x • f x ∂μ) = 0) : (∫ x, v x • f x ∂μ) = 0 := by
  have ht : Tendsto (fun j => ∫ x, g j x • f x ∂μ) atTop (𝓝 (∫ x, v x • f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * ‖f x‖)
      (fun j => (hg j).aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (hf.norm.const_mul C) ?_ ?_
    · intro j
      filter_upwards [hb j] with x hx
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · filter_upwards [hl] with x hx
      exact hx.smul tendsto_const_nhds
  exact tendsto_nhds_unique ht (by simp only [he]; exact tendsto_const_nhds)

private theorem unit_pow {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) (k : ℕ) : ‖x^k‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (pow_nonneg h.1 k)]
  exact pow_le_one₀ h.1 h.2

/-- A countable number of resolvent tests suffice. The argument works before
    pushing forward, even if X is noninjective (in which case only the lumped
    density, not f itself, is determined). -/
theorem moments (hf : Integrable f μ) (hX : Measurable X)
    (hI : ∀ᵐ x ∂μ, X x ∈ Icc (0 : ℝ) 1) {z : ℕ → ℝ}
    (hz : ∀ j, 0 < z j) (hz0 : Tendsto z atTop (𝓝 0))
    (he : ∀ j, (∫ x, (1 / (1 + z j * X x)) • f x ∂μ) = 0) :
    ∀ k : ℕ, (∫ x, X x ^ k • f x ∂μ) = 0 := by
  let R (k j : ℕ) (x : α) := X x ^ k / (1 + z j * X x)
  have hm (k j : ℕ) : Measurable (R k j) :=
    (hX.pow_const k).div (measurable_const.add (measurable_const.mul hX))
  have hb (k j : ℕ) : ∀ᵐ x ∂μ, ‖R k j x‖ ≤ 1 := by
    filter_upwards [hI] with x hx
    have hd : 1 ≤ 1 + z j * X x := le_add_of_nonneg_right (mul_nonneg (hz j).le hx.1)
    rw [show R k j x = _ from rfl, norm_div, Real.norm_of_nonneg (zero_le_one.trans hd)]
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)).mpr (by simpa using (unit_pow hx k).trans hd)
  have pass (k : ℕ) (hh : ∀ j, (∫ x, R k j x • f x ∂μ) = 0) :
      (∫ x, X x ^ k • f x ∂μ) = 0 := by
    refine test_lim hf (hm k) (hb k) ?_ hh
    refine Eventually.of_forall fun x => ?_
    have ht : Tendsto (fun j => 1 + z j * X x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hz0.mul_const (X x))
    simpa [R, Pi.div_def] using (tendsto_const_nhds (x := X x ^ k)).div ht one_ne_zero
  have hr : ∀ k j, (∫ x, R k j x • f x ∂μ) = 0 := by
    intro k
    induction k with
    | zero => simpa [R] using he
    | succ k ih =>
      intro j
      have hi := bounded_test hf (hX.pow_const k) (hI.mono fun _ hx => unit_pow hx k)
      have hr := bounded_test hf (hm k j) (hb k j)
      have hc : z j • (∫ x, R (k+1) j x • f x ∂μ) = 0 := by
        rw [← integral_smul]
        calc
          _ = ∫ x, X x ^ k • f x - R k j x • f x ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hI] with x hx
            have hd : 0 < 1 + z j * X x := add_pos_of_pos_of_nonneg zero_lt_one
              (mul_nonneg (hz j).le hx.1)
            rw [smul_smul, ← sub_smul]
            congr 1
            dsimp only [R]
            field_simp
            ring
          _ = 0 := by rw [integral_sub hi hr, pass k ih, ih j, sub_zero]
      exact (smul_eq_zero.mp hc).resolve_left (hz j).ne'
  exact fun k => pass k (hr k)

/-- Weierstrass approximation, retaining the arbitrary measurable parameter X. -/
theorem continuous_tests (hf : Integrable f μ) (hX : Measurable X)
    (hI : ∀ᵐ x ∂μ, X x ∈ Icc (0 : ℝ) 1)
    (hm : ∀ k : ℕ, (∫ x, X x ^ k • f x ∂μ) = 0)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    (∫ x, g (X x) • f x ∂μ) = 0 := by
  have hp (p : Polynomial ℝ) : Integrable (fun x => p.eval (X x) • f x) μ := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (p.continuous.continuousOn : ContinuousOn (fun x => p.eval x) (Icc (0 : ℝ) 1))
    exact bounded_test hf (p.continuous.measurable.comp hX) (hI.mono fun x hx => hC _ hx)
  have he (p : Polynomial ℝ) : (∫ x, p.eval (X x) • f x ∂μ) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q ip iq =>
      simp only [Polynomial.eval_add, add_smul]
      rw [integral_add (hp p) (hp q), ip, iq, add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_smul]
      rw [integral_smul, hm n, smul_zero]
  let ε (j : ℕ) := (1 : ℝ) / (j + 1 : ℝ)
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  choose p hnear using fun j => exists_polynomial_near_of_continuousOn 0 1 g hg (ε j) (hε j)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine test_lim (g := fun j x => (p j).eval (X x)) (C := 1+C) hf
    (fun j => (p j).continuous.measurable.comp hX) ?_ ?_ (fun j => he (p j))
  · intro j
    filter_upwards [hI] with x hx
    have h1 : ε j ≤ 1 := by
      exact div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hd : ‖(p j).eval (X x) - g (X x)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; exact (hnear j _ hx).le.trans h1
    exact (norm_le_insert' _ _).trans (add_le_add hd (by simpa using hC _ hx))
  · filter_upwards [hI] with x hx
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => by
      rw [Real.norm_eq_abs]; exact (hnear j _ hx).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- The compact resolvent transform separates integrable complex densities. -/
theorem unique_seq {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ)
    (hI : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) {z : ℕ → ℝ}
    (hz : ∀ j, 0 < z j) (hz0 : Tendsto z atTop (𝓝 0))
    (he : ∀ j, (∫ x, (1 / (1 + z j * x)) • f x ∂μ) = 0) :
    ∀ᵐ x ∂μ, f x = 0 := by
  have hm := moments hf measurable_id hI hz hz0 he
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable ?_
  intro g hg _
  exact continuous_tests hf measurable_id hI hm hg.continuous.continuousOn

theorem unique {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ)
    (hI : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    (he : ∀ z : ℝ, 0 < z → z < 1 → (∫ x, (1 / (1 + z * x)) • f x ∂μ) = 0) :
    ∀ᵐ x ∂μ, f x = 0 := by
  let z (j : ℕ) := (1 : ℝ) / ((j+1 : ℕ) + 1 : ℝ)
  have hz (j : ℕ) : 0 < z j := by unfold z; positivity
  have hz0 : Tendsto z atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  refine unique_seq hf hI hz hz0 fun j => he _ (hz j) ?_
  exact (div_lt_one (by positivity : (0:ℝ) < ((j+1 : ℕ) + 1 : ℝ))).mpr
    (lt_add_of_pos_left _ (by positivity))
end GoldbachBelowTwo.Hydra051.EKUnique
