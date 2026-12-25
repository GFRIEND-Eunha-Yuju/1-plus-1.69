import Heat60
import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform large-time theta decay. No counting assumption or spectral gap is needed:
the inverse-square mass itself supplies a positive lower bound. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open Real Filter Asymptotics
namespace GoldbachBelowTwo.Hydra051.ThetaLarge60

variable {ι : Type*} {μ : ι → ℝ}

/-- A common lower bound, also valid when the index type is empty. -/
theorem lower_of_summable (hμ : ∀ i, 0 < μ i)
    (hs : Summable (fun i ↦ (μ i)⁻¹ ^ 2)) (i : ι) :
    (1 + ∑' j, (μ j)⁻¹ ^ 2)⁻¹ ≤ μ i := by
  have hS : 0 ≤ ∑' j, (μ j)⁻¹ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  apply (inv_le_comm₀ (add_pos_of_pos_of_nonneg one_pos hS) (hμ i)).mpr
  have hi := hs.le_tsum i (fun _ _ ↦ sq_nonneg _)
  linarith only [hi, hS, sq_nonneg ((μ i)⁻¹ - 1)]

/-- Keep one exponential and pay for two inverse factors with the other two. -/
private lemma term_bound {p t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hp : p ≤ a)
    (hab : a ≤ b) :
    Real.exp (-π * t * b) ≤ Real.exp (-p * t) * t⁻¹ ^ 2 * a⁻¹ ^ 2 := by
  have he : Real.exp (-(t*a)) ≤ (t*a)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (mul_pos ht ha) ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))
  have h3 := mul_le_mul Real.pi_gt_three.le (mul_le_mul_of_nonneg_left hab ht.le)
    (mul_pos ht ha).le Real.pi_pos.le
  calc
    _ ≤ Real.exp (-p*t + (-(t*a) + -(t*a))) := by
      apply Real.exp_le_exp.mpr
      linarith only [h3, mul_le_mul_of_nonneg_right hp ht.le]
    _ = Real.exp (-p*t) * Real.exp (-(t*a)) ^ 2 := by
      rw [Real.exp_add, Real.exp_add, pow_two]
    _ ≤ Real.exp (-p*t) * ((t*a)⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le he 2) (Real.exp_pos _).le
    _ = _ := by rw [mul_inv_rev]; ring

/-- Absolute convergence for every positive time, and an explicit bound depending
only on the inverse-square mass of the minorant, not on the choice of `L`. -/
theorem theta_exp_bound (hμ : ∀ i, 0 < μ i) (hs : Summable (fun i ↦ (μ i)⁻¹ ^ 2))
    {L : ι → ℝ} (hL : ∀ i, μ i ≤ L i) {t : ℝ} (ht : 0 < t) :
    Summable (fun i ↦ Real.exp (-π * t * L i)) ∧
    |∑' i, Real.exp (-π * t * L i)| ≤
      Real.exp (-(1 + ∑' i, (μ i)⁻¹ ^ 2)⁻¹ * t) * t⁻¹ ^ 2 * (∑' i, (μ i)⁻¹ ^ 2) := by
  have hb := fun i ↦ term_bound ht (hμ i) (lower_of_summable hμ hs i) (hL i)
  refine ⟨(hs.mul_left _).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hb, ?_⟩
  rw [← Real.norm_eq_abs]
  apply tsum_of_norm_bounded (hs.hasSum.mul_left _)
  intro i
  rw [norm_of_nonneg (Real.exp_pos _).le]
  exact hb i

/-- A single constant and threshold work simultaneously for *all* majorizing
spectra, even if their choice depends on time. The exponent may be any real. -/
theorem theta_rpow_uniform (hμ : ∀ i, 0 < μ i) (hs : Summable (fun i ↦ (μ i)⁻¹ ^ 2))
    (r : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ L : ι → ℝ,
      (∀ i, μ i ≤ L i) → |∑' i, Real.exp (-π * t * L i)| ≤ C * t ^ r := by
  let S := ∑' i, (μ i)⁻¹ ^ 2
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
  have hC := add_pos_of_pos_of_nonneg one_pos hS
  refine ⟨1 + S, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (isLittleO_exp_neg_mul_rpow_atTop (inv_pos.mpr hC) r).def one_pos] with t ht he L hL
  have ht' := zero_lt_one.trans_le ht
  have hr := (Real.rpow_pos_of_pos ht' r).le
  rw [one_mul, norm_of_nonneg (Real.exp_pos _).le, norm_of_nonneg hr] at he
  have hi : t⁻¹ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (inv_pos.mpr ht').le (inv_anti₀ one_pos ht) 2
  refine (theta_exp_bound hμ hs hL ht').2.trans ?_
  calc
    _ ≤ t ^ r * S := mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (Real.exp_pos _).le hi).trans he) hS
    _ ≤ t ^ r * (1 + S) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hr
    _ = _ := mul_comm _ _

/-- Family form: the parameter type carries no topology or measurability assumptions. -/
theorem theta_rpow_family {X : Type*} (hμ : ∀ i, 0 < μ i)
    (hs : Summable (fun i ↦ (μ i)⁻¹ ^ 2)) {L : X → ι → ℝ} (hL : ∀ x i, μ i ≤ L x i)
    (r : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ x : X,
      |∑' i, Real.exp (-π * t * L x i)| ≤ C * t ^ r := by
  obtain ⟨C, hC, h⟩ := theta_rpow_uniform hμ hs r
  exact ⟨C, hC, h.mono fun _ ht x ↦ ht (L x) (hL x)⟩

/-- Large-time decay for any time-dependent majorizing spectrum. -/
theorem theta_isBigO_of_le (hμ : ∀ i, 0 < μ i) (hs : Summable (fun i ↦ (μ i)⁻¹ ^ 2))
    {L : ℝ → ι → ℝ} (hL : ∀ t i, μ i ≤ L t i) (r : ℝ) :
    (fun t : ℝ ↦ ∑' i, Real.exp (-π * t * L t i)) =O[atTop] (fun t : ℝ ↦ t ^ r) := by
  obtain ⟨C, _, h⟩ := theta_rpow_family hμ hs hL r
  apply IsBigO.of_bound C
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with t hb ht
  rw [Real.norm_eq_abs, norm_of_nonneg (Real.rpow_pos_of_pos ht r).le]
  exact hb t

/-- Fixed positive spectrum, with no external lower bound. -/
theorem theta_isBigO (hμ : ∀ i, 0 < μ i) (hs : Summable (fun i ↦ (μ i)⁻¹ ^ 2))
    (r : ℝ) : (fun t : ℝ ↦ ∑' i, Real.exp (-π * t * μ i)) =O[atTop] (fun t : ℝ ↦ t ^ r) :=
  theta_isBigO_of_le (L := fun _ ↦ μ) hμ hs (fun _ _ ↦ le_rfl) r

/-- The same interface with the inverse square written as a real power. -/
theorem theta_isBigO_rpow (hμ : ∀ i, 0 < μ i) (hs : Summable (fun i ↦ μ i ^ (-2 : ℝ)))
    (r : ℝ) : (fun t : ℝ ↦ ∑' i, Real.exp (-π * t * μ i)) =O[atTop] (fun t : ℝ ↦ t ^ r) := by
  apply theta_isBigO hμ _ r
  refine hs.congr fun i ↦ ?_
  rw [Real.rpow_neg (hμ i).le, Real.rpow_two, inv_pow]

#print axioms lower_of_summable
#print axioms theta_exp_bound
#print axioms theta_rpow_uniform
#print axioms theta_rpow_family
#print axioms theta_isBigO_of_le
#print axioms theta_isBigO
#print axioms theta_isBigO_rpow
end GoldbachBelowTwo.Hydra051.ThetaLarge60
