import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact

/-! Joint continuity of the upper Mellin integral of a rapidly decaying family.
We take the Mellin transform in `C(X, ℂ)` before evaluating at the parameter.
The cutoff at 1 is measurable, not assumed continuous. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Topology
open MeasureTheory Filter Asymptotics Set
namespace GoldbachBelowTwo.Hydra051.JointHeat60

variable {X : Type*} {f : X → ℝ → ℂ}

/-- Both the constant and the eventual threshold are uniform in the parameter. -/
abbrev UniformRapid (f : X → ℝ → ℂ) : Prop :=
  ∀ r : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ x : X, ‖f x t‖ ≤ C * t ^ r

/-- Equivalent input in product-filter Big-O notation (no topology needed on `X`). -/
theorem uniformRapid_of_isBigO
    (h : ∀ r : ℝ, Function.uncurry f =O[(⊤ : Filter X) ×ˢ atTop]
      (fun p : X × ℝ ↦ p.2 ^ r)) : UniformRapid f := by
  intro r
  obtain ⟨C, hC⟩ := (h r).bound
  obtain ⟨U, hU, V, hV, hUV⟩ := eventually_prod_iff.mp hC
  have hU' : ∀ x, U x := by simpa using hU
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  filter_upwards [hV, eventually_gt_atTop (0 : ℝ)] with t ht ht0 x
  have hb : ‖f x t‖ ≤ C * ‖t ^ r‖ := hUV (hU' x) ht
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos ht0 _).le)

variable [TopologicalSpace X] [CompactSpace X]

/-- An entire `C(X, ℂ)`-valued function represents the integrals, with absolute convergence
at every `(x,s)`. No separation, countability, or nonemptiness assumption on `X` is used. -/
theorem exists_entire
    (hc : ContinuousOn (Function.uncurry f) (univ ×ˢ Ioi (0 : ℝ))) (h : UniformRapid f) :
    ∃ H : ℂ → C(X, ℂ), Differentiable ℂ H ∧ ∀ (x : X) (s : ℂ),
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * f x t) (Ioi 1) ∧
      H s x = ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) * f x t := by
  let g : C(ℝ × X, ℂ) := ⟨fun p ↦ f p.2 (max p.1 1),
    hc.comp_continuous (continuous_snd.prodMk (continuous_fst.max continuous_const))
      (fun p ↦ ⟨mem_univ _, mem_Ioi.mpr (zero_lt_one.trans_le (le_max_right p.1 1))⟩)⟩
  let F : ℝ → C(X, ℂ) := (Ioi (1 : ℝ)).indicator g.curry
  have hloc : LocallyIntegrableOn F (Ioi 0) :=
    (g.curry.continuous.locallyIntegrable.indicator measurableSet_Ioi).locallyIntegrableOn _
  have htop (r : ℝ) : F =O[atTop] (fun t : ℝ ↦ t ^ r) := by
    obtain ⟨C, hC, hb⟩ := h r
    refine IsBigO.of_bound C ?_
    filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with t ht ht1
    have hp := (Real.rpow_pos_of_pos (zero_lt_one.trans ht1) r).le
    rw [Real.norm_of_nonneg hp]
    refine (ContinuousMap.norm_le _ (mul_nonneg hC.le hp)).mpr fun x ↦ ?_
    dsimp only [F]
    rw [indicator_of_mem (mem_Ioi.mpr ht1)]
    change ‖f x (max t 1)‖ ≤ _
    rw [max_eq_left ht1.le]
    exact ht x
  have hbot (r : ℝ) : F =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ r) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht
    simp [F, not_lt.mpr ht.le]
  have hconv (s : ℂ) : MellinConvergent F s :=
    mellinConvergent_of_isBigO_rpow hloc (htop (-(s.re + 1))) (lt_add_one _)
      (hbot (-(s.re - 1))) (sub_one_lt _)
  have hd : Differentiable ℂ (mellin F) := fun s ↦
    mellin_differentiableAt_of_isBigO_rpow hloc (htop (-(s.re + 1))) (lt_add_one _)
      (hbot (-(s.re - 1))) (sub_one_lt _)
  refine ⟨mellin F, hd, ?_⟩
  intro x s
  have heval : (fun t : ℝ ↦ ((t : ℂ) ^ (s - 1) • F t) x) =
      (Ioi (1 : ℝ)).indicator (fun t ↦ (t : ℂ) ^ (s - 1) * f x t) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [F, indicator_of_mem ht, ContinuousMap.smul_apply, smul_eq_mul]
      change (t : ℂ) ^ (s - 1) * f x (max t 1) = _
      rw [max_eq_left (mem_Ioi.mp ht).le]
    · simp [F, indicator_of_notMem ht]
  have hint : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ (s - 1) • F t) x) (Ioi 0) :=
    (ContinuousMap.evalCLM ℂ (M := ℂ) x).integrable_comp (hconv s)
  rw [heval, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
    Ioi_inter_Ioi, max_eq_left zero_le_one] at hint
  refine ⟨hint, ?_⟩
  unfold mellin
  rw [ContinuousMap.integral_apply (hconv s) x, heval, setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_right zero_le_one]

/-- Joint continuity, with the Mellin power in the same convention as `mellin`. -/
theorem continuous_integral_Ioi_one
    (hc : ContinuousOn (Function.uncurry f) (univ ×ˢ Ioi (0 : ℝ))) (h : UniformRapid f) :
    Continuous (fun p : X × ℂ ↦ ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (p.2 - 1) * f p.1 t) := by
  obtain ⟨H, hd, he⟩ := exists_entire hc h
  exact ((hd.continuous.comp continuous_snd).eval continuous_fst).congr
    (fun p ↦ (he p.1 p.2).2)

/-- The joint-continuity API for the product-filter formulation of uniform decay. -/
theorem continuous_integral_Ioi_one_of_isBigO
    (hc : ContinuousOn (Function.uncurry f) (univ ×ˢ Ioi (0 : ℝ)))
    (h : ∀ r : ℝ, Function.uncurry f =O[(⊤ : Filter X) ×ˢ atTop]
      (fun p : X × ℝ ↦ p.2 ^ r)) :
    Continuous (fun p : X × ℂ ↦ ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (p.2 - 1) * f p.1 t) :=
  continuous_integral_Ioi_one hc (uniformRapid_of_isBigO h)

/-- The value of the integral does not come from the zero convention for nonintegrable maps. -/
theorem integrableOn_Ioi_one
    (hc : ContinuousOn (Function.uncurry f) (univ ×ˢ Ioi (0 : ℝ))) (h : UniformRapid f)
    (x : X) (s : ℂ) : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * f x t) (Ioi 1) := by
  obtain ⟨_, _, he⟩ := exists_entire hc h
  exact (he x s).1

/-- Holomorphy of each scalar upper Mellin transform, from the same majorant. -/
theorem differentiable_integral_Ioi_one
    (hc : ContinuousOn (Function.uncurry f) (univ ×ˢ Ioi (0 : ℝ))) (h : UniformRapid f) (x : X) :
    Differentiable ℂ (fun s : ℂ ↦ ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) * f x t) := by
  obtain ⟨H, hd, he⟩ := exists_entire hc h
  have heq : (fun s : ℂ ↦ ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (s - 1) * f x t) =
      (ContinuousMap.evalCLM ℂ (M := ℂ) x) ∘ H := funext fun s ↦ (he x s).2.symm
  rw [heq]
  exact (ContinuousMap.evalCLM ℂ (M := ℂ) x).differentiable.comp hd

/-- This form plugs into tails defined by an indicator, without identifying the endpoints. -/
theorem continuous_mellin_indicator
    (hc : ContinuousOn (Function.uncurry f) (univ ×ˢ Ioi (0 : ℝ))) (h : UniformRapid f) :
    Continuous (fun p : X × ℂ ↦ mellin ((Ioi 1).indicator (f p.1)) p.2) := by
  refine (continuous_integral_Ioi_one hc h).congr fun p ↦ ?_
  unfold mellin
  rw [← indicator_smul (Ioi 1) (fun t : ℝ ↦ (t : ℂ) ^ (p.2 - 1)) (f p.1),
    setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right zero_le_one]
  rfl

#print axioms uniformRapid_of_isBigO
#print axioms exists_entire
#print axioms continuous_integral_Ioi_one
#print axioms continuous_integral_Ioi_one_of_isBigO
#print axioms integrableOn_Ioi_one
#print axioms differentiable_integral_Ioi_one
#print axioms continuous_mellin_indicator
end GoldbachBelowTwo.Hydra051.JointHeat60
