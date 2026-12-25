import EKCut051
/-! Passing from finite spectral windows to absolute integrability. The window is
measured in the real coordinate, so that all complementary parameters lie in
the first window. The two traces need not have a common discrete basis. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKUnique
open MeasureTheory Set Filter Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {τ f : α → ℂ}

def box (τ : α → ℂ) (U : ℝ) := {y | 1 + |(τ y).re| ≤ U}

def windowMass (μ : Measure α) (τ f : α → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 1 ≤ U → IntegrableOn f (box τ U) μ ∧
    (∫ y in box τ U, ‖f y‖ ∂μ) ≤ C * U^2

theorem major_m : Measurable major := by
  unfold major
  exact wt_measurable.norm.add (by fun_prop)

theorem major_nonneg (t : ℂ) : 0 ≤ major t := by unfold major; positivity

theorem windowMass.sub {g : α → ℂ} (hf : windowMass μ τ f) (hg : windowMass μ τ g) :
    windowMass μ τ (fun y => f y - g y) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,fun U hU => ?_⟩
  obtain ⟨if',bf⟩ := hf U hU
  obtain ⟨ig,bg⟩ := hg U hU
  have ih : IntegrableOn (fun y => f y - g y) (box τ U) μ := if'.sub ig
  refine ⟨ih,?_⟩
  refine (integral_mono ih.norm (if'.norm.add ig.norm) (fun y => norm_sub_le _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add if'.norm ig.norm,add_mul]
  exact add_le_add bf bg

private theorem shell_exists (r : ℝ) (hr : 1 ≤ r) :
    ∃ k : ℕ, (2:ℝ)^k ≤ r ∧ r ≤ (2:ℝ)^(k+1) := by
  classical
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt r (show (1:ℝ) < 2 by norm_num)
  have hex : ∃ k : ℕ, r < (2:ℝ)^(k+1) :=
    ⟨n,hn.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))⟩
  refine ⟨Nat.find hex,?_,(Nat.find_spec hex).le⟩
  by_cases h : Nat.find hex = 0
  · simpa [h] using hr
  have hl : Nat.find hex - 1 < Nat.find hex := by omega
  have ha := le_of_not_gt (Nat.find_min hex hl)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)] at ha

/-- A quadratic finite-window bound suffices. No total unweighted mass bound,
positivity of the trace coefficients or uniform gap at the open ends is used. -/
theorem windowMass.integrable_major_of_bound (hf : windowMass μ τ f)
    (hm : Measurable τ) (ht : ∀ y, strip (τ y))
    {B : ℝ} (hB : 0 < B) (decay : ∀ t, strip t → major t ≤ B * ((1+|t.re|)^3)⁻¹) :
    Integrable (fun y => major (τ y) * ‖f y‖) μ := by
  obtain ⟨C,hC,h⟩ := hf
  let a : α → ℝ := fun y => 1 + |(τ y).re|
  let s : ℕ → Set α := fun k => {y | (2:ℝ)^k ≤ a y} ∩ box τ ((2:ℝ)^(k+1))
  have ma : Measurable a := by unfold a; fun_prop
  have ms : ∀ k, MeasurableSet (s k) := fun k =>
    (measurableSet_le measurable_const ma).inter (measurableSet_le ma measurable_const)
  have all : (⋃ k, s k) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨k,hk,hl⟩ := shell_exists (a y) (le_add_of_nonneg_right (abs_nonneg _))
    exact mem_iUnion.mpr ⟨k,hk,hl⟩
  let F : α → ℝ := fun y => major (τ y) * ‖f y‖
  have one : ∀ k, IntegrableOn F (s k) μ ∧
      (∫ y in s k, ‖F y‖ ∂μ) ≤ (4*B*C) * ((1/2:ℝ)^k) := by
    intro k
    obtain ⟨hi,hb⟩ := h ((2:ℝ)^(k+1)) (one_le_pow₀ (by norm_num))
    have sub : s k ⊆ box τ ((2:ℝ)^(k+1)) := inter_subset_right
    have small := hi.mono_set sub
    let d := B * (((2:ℝ)^k)^3)⁻¹
    have dom : ∀ y ∈ s k, ‖F y‖ ≤ d * ‖f y‖ := by
      intro y hy
      rw [show F y = major (τ y) * ‖f y‖ from rfl,Real.norm_of_nonneg
        (mul_nonneg (major_nonneg _) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_right ((decay _ (ht y)).trans ?_) (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hB.le
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hy.1 3)
    have cmp : IntegrableOn (fun y => d * ‖f y‖) (s k) μ := small.norm.const_mul d
    have ip : IntegrableOn F (s k) μ := by
      apply Integrable.mono' cmp (((major_m.comp hm).aestronglyMeasurable).mul small.norm.aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ:=μ) (ms k)] with y hy using dom y hy
    refine ⟨ip, (setIntegral_mono_on ip.norm cmp (ms k) dom).trans ?_⟩
    rw [integral_const_mul]
    have ib : (∫ y in s k, ‖f y‖ ∂μ) ≤ C * ((2:ℝ)^(k+1))^2 :=
      (setIntegral_mono_set hi.norm (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall sub)).trans hb
    refine (mul_le_mul_of_nonneg_left ib (show 0 ≤ d by unfold d; positivity)).trans_eq ?_
    unfold d
    rw [pow_succ,one_div,inv_pow]
    field_simp
    ring
  rw [← integrableOn_univ, ← all]
  apply integrableOn_iUnion_of_summable_integral_norm (fun k => (one k).1)
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun k => (one k).2) ((summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).mul_left (4*B*C))
end GoldbachBelowTwo.Hydra051.EKUnique
