import A81N11

/-! Effective nonprincipal character contour, specialized to the normalized
weight of A81N11. Adapted from LeanLab.PNTPort.PsiChi.Contour.contour_bound
(unit U-5204, using the StrongPNT rectangle API). We put the explicit Mellin
estimate into each edge before integrating. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.B81N02

open Set Function Filter Complex Real MeasureTheory
open LeanLab.PNTPort.PsiChi
open ArithmeticFunction (vonMangoldt)
open scoped LSeries.notation
open private Article169.A81N11.bump Article169.A81N11.bump_smooth
  Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass
  Article169.A81N11.decay Article169.A81N11.save Article169.A81N11.width_small from A81N11
local notation "𝓜" => mellin
local notation "Λ" => vonMangoldt
local notation "bump" => Article169.A81N11.bump

/-- The two tails, left side and two horizontal sides with Mellin constant 1800.
The domain and all four hypotheses about the character are unchanged. -/
theorem contour_bound :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ X ε σ₁ T M₀ M : ℝ, 3 < X → 0 < ε → ε < 1 → 1 / 2 ≤ σ₁ → σ₁ < 1 → 1 ≤ T →
      0 ≤ M₀ → 0 ≤ M →
      (∀ s ∈ Rectangle ((σ₁ : ℂ) - I * T) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + I * T),
        DirichletCharacter.LFunction χ s ≠ 0) →
      (∀ t : ℝ, ‖deriv (DirichletCharacter.LFunction χ) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I) /
        DirichletCharacter.LFunction χ (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I)‖ ≤ M₀) →
      (∀ t : ℝ, |t| ≤ T → ‖deriv (DirichletCharacter.LFunction χ) ((σ₁ : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((σ₁ : ℂ) + t * I)‖ ≤ M) →
      (∀ σ : ℝ, σ₁ ≤ σ → σ ≤ 1 + (Real.log X)⁻¹ →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + T * I)‖ ≤ M ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (-T) * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + (-T) * I)‖ ≤ M) →
      ‖∑' n : ℕ, χ (n : ZMod N) * Λ n * Smooth1 bump ε (n / X)‖ ≤
        1800 / (2 * π * ε) * (2 * Real.exp 1 * M₀ * X / T + 4 * π * M * X ^ σ₁ +
          3 * Real.exp 1 * M * X / T ^ 2) := by
  intro N _ χ hχ X ε σ₁ T M₀ M hX εpos ε1 hσ₁ hσ₁1 hT hM₀0 hM0 hzero hM₀ hleft hhor
  let C : ℝ := 1800
  have Cpos : 0 < C := by norm_num [C]
  set σ₀ : ℝ := 1 + (Real.log X)⁻¹ with hσ₀
  have hX0 : 0 < X := by linarith
  have log_gt : 1 < Real.log X := logt_gt_one hX.le
  have hσ₀1 : 1 < σ₀ := by
    have : 0 < (Real.log X)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hσ₀2 : σ₀ ≤ 2 := by
    have : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ log_gt
    linarith
  have hXσ₀ : X ^ σ₀ = Real.exp 1 * X := rpow_sigma0 hX
  set f := SmoothedChiIntegrand χ bump ε X with hf
  have hT0 : 0 < T := by linarith
  -- the Mellin bound in the form used below
  have hMel : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖𝓜 (fun x ↦ (Smooth1 bump ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ :=
    fun s h1 h2 ↦ Article169.A81N11.decay εpos ε1 (by linarith only [h1]) h2
  have re_line : ∀ σ t : ℝ, ((σ : ℂ) + t * I).re = σ := by intro σ t; simp
  -- pointwise bound on the line σ₀
  have hline : ∀ t : ℝ, ‖f ((σ₀ : ℂ) + t * I)‖ ≤
      M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X) := by
    intro t
    have h := integrand_norm_le χ hX0 (hMel _ (by rw [re_line]; linarith) (by rw [re_line]; linarith))
      (hM₀ t)
    rw [re_line, hXσ₀] at h
    calc _ ≤ _ := h
      _ = _ := by rw [mul_inv]; ring
  have hLne : ∀ t : ℝ, DirichletCharacter.LFunction χ ((σ₀ : ℂ) + t * I) ≠ 0 := fun t ↦
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [re_line]; linarith)
  have hcont : Continuous fun t : ℝ ↦ f ((σ₀ : ℂ) + t * I) := by
    rw [continuous_iff_continuousAt]; intro t
    have hd := integrand_differentiableAt hχ Article169.A81N11.bump_smooth Article169.A81N11.bump_nn
      Article169.A81N11.supp Article169.A81N11.bump_mass
      hX0 εpos ε1 (s := (σ₀ : ℂ) + t * I) (by rw [re_line]; linarith) (hLne t)
    exact ContinuousAt.comp (g := f) hd.continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ (σ₀ : ℂ) + t * I) t)
  have hint : Integrable fun t : ℝ ↦ f ((σ₀ : ℂ) + t * I) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul
      (M₀ * C * ε⁻¹ * 4 * (Real.exp 1 * X))) hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    refine (hline t).trans ?_
    have h4 := inv_normSq_le_one_add σ₀ t (by linarith)
    have hk : 0 ≤ M₀ * C * ε⁻¹ := by positivity
    have hk2 : 0 ≤ Real.exp 1 * X := by positivity
    calc M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
        ≤ M₀ * C * ε⁻¹ * (4 * (1 + t ^ 2)⁻¹) * (Real.exp 1 * X) := by gcongr
      _ = _ := by ring
  have hσ₁σ₀ : σ₁ ≤ σ₀ := by linarith
  have hX1 : 1 ≤ X := by linarith
  -- holomorphy on the rectangle and Cauchy
  have hholo : HolomorphicOn f (Rectangle ((σ₁ : ℂ) - I * T) ((σ₀ : ℂ) + I * T)) := by
    intro s hs
    have hs' := hs
    simp only [Rectangle, Complex.mem_reProdIm] at hs'
    have hre : σ₁ ≤ s.re := by
      have h1 := hs'.1
      simp only [sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul, mul_zero, sub_zero,
        add_re, sub_self, add_zero] at h1
      rw [Set.uIcc_of_le hσ₁σ₀] at h1
      exact h1.1
    exact (integrand_differentiableAt hχ Article169.A81N11.bump_smooth Article169.A81N11.bump_nn
      Article169.A81N11.supp Article169.A81N11.bump_mass
      hX0 εpos ε1 (by linarith) (hzero s hs)).differentiableWithinAt
  have hrect := HolomorphicOn.vanishesOnRectangle hholo subset_rfl
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul,
    mul_zero, sub_zero, add_re, one_mul, sub_self, add_zero, sub_im, mul_im, add_im, zero_add,
    zero_sub] at hrect
  have hsplit := verticalIntegral_split_three (f := f) (σ := σ₀) (-T) T hint
  have hV : VerticalIntegral f σ₀ =
      I • (∫ t in Iic (-T), f (σ₀ + t * I)) + VIntegral f σ₁ (-T) T -
        HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T + I • ∫ t in Ici T, f (σ₀ + t * I) := by
    rw [hsplit]
    have : VIntegral f σ₀ (-T) T =
        VIntegral f σ₁ (-T) T - HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T := by
      linear_combination hrect
    rw [this]; abel
  -- the tails
  set K := M₀ * C * ε⁻¹ * (Real.exp 1 * X) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ t : ℝ, 0 < t → ‖f ((σ₀ : ℂ) + t * I)‖ ≤ K * t ^ (-2 : ℝ) ∧
      ‖f ((σ₀ : ℂ) + (-t) * I)‖ ≤ K * t ^ (-2 : ℝ) := by
    intro t ht
    have e : t ^ (-2 : ℝ) = 1 / t ^ 2 := by
      rw [Real.rpow_neg ht.le, one_div]; norm_cast
    have hk : 0 ≤ M₀ * C * ε⁻¹ := by positivity
    have hk2 : 0 ≤ Real.exp 1 * X := by positivity
    constructor
    · refine (hline t).trans ?_
      have := inv_normSq_le_t σ₀ t ht.ne'
      rw [e, hK]
      calc M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
          ≤ M₀ * C * ε⁻¹ * (1 / t ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
    · have h1 := hline (-t)
      push_cast at h1
      refine h1.trans ?_
      have := inv_normSq_le_t σ₀ (-t) (by linarith)
      push_cast at this
      rw [e, hK]
      calc M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + -(t : ℂ) * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
          ≤ M₀ * C * ε⁻¹ * (1 / (-t) ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
  have htail1 : ‖∫ t in Ici T, f (σ₀ + t * I)‖ ≤ K / T := by
    rw [integral_Ici_eq_integral_Ioi]
    exact tail_le hT0 hK0 fun t ht ↦ (hpt t (by linarith)).1
  have htail2 : ‖∫ t in Iic (-T), f (σ₀ + t * I)‖ ≤ K / T := by
    rw [← integral_comp_neg_Ioi]
    refine tail_le hT0 hK0 fun t ht ↦ ?_
    have := (hpt t (by linarith)).2
    push_cast at this ⊢
    exact this
  -- the left edge
  set KL := M * C * ε⁻¹ * 4 * X ^ σ₁ with hKL
  have hKL0 : 0 ≤ KL := by positivity
  have hleft' : ‖VIntegral f σ₁ (-T) T‖ ≤ KL * π := by
    simp only [VIntegral, norm_smul, Complex.norm_I, one_mul]
    have hb : ∀ᵐ t, t ∈ Ioc (-T) T → ‖f ((σ₁ : ℂ) + t * I)‖ ≤ KL * (1 + t ^ 2)⁻¹ := by
      refine Eventually.of_forall fun t ht ↦ ?_
      have habs : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have h := integrand_norm_le χ hX0
        (hMel _ (by rw [re_line]; linarith) (by rw [re_line]; linarith)) (hleft t habs)
      rw [re_line] at h
      refine h.trans ?_
      have h4 := inv_normSq_le_one_add σ₁ t hσ₁
      have hk : 0 ≤ M * C * ε⁻¹ := by positivity
      have hXs : 0 ≤ X ^ σ₁ := by positivity
      rw [hKL, mul_inv]
      calc M * (C * (ε⁻¹ * (‖(σ₁ : ℂ) + t * I‖ ^ 2)⁻¹)) * X ^ σ₁
          = M * C * ε⁻¹ * (‖(σ₁ : ℂ) + t * I‖ ^ 2)⁻¹ * X ^ σ₁ := by ring
        _ ≤ M * C * ε⁻¹ * (4 * (1 + t ^ 2)⁻¹) * X ^ σ₁ := by gcongr
        _ = _ := by ring
    have hii : IntervalIntegrable (fun t : ℝ ↦ KL * (1 + t ^ 2)⁻¹) volume (-T) T :=
      (integrable_inv_one_add_sq.const_mul KL).intervalIntegrable
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) hb hii).trans ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_univ_inv_one_add_sq,
      ← integral_const_mul]
    exact setIntegral_le_integral (integrable_inv_one_add_sq.const_mul KL)
      (Eventually.of_forall fun t ↦ by positivity)
  -- the horizontal edges
  set KH := M * C * ε⁻¹ * (T ^ 2)⁻¹ * (Real.exp 1 * X) with hKH
  have hhor' : ∀ y : ℝ, (y = T ∨ y = -T) → ‖HIntegral f σ₁ σ₀ y‖ ≤ KH * (3 / 2) := by
    intro y hy
    simp only [HIntegral]
    have hb : ∀ x ∈ Set.uIoc σ₁ σ₀, ‖f ((x : ℂ) + y * I)‖ ≤ KH := by
      intro x hx
      rw [Set.uIoc_of_le hσ₁σ₀] at hx
      have hM' : ‖deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + y * I) /
          DirichletCharacter.LFunction χ ((x : ℂ) + y * I)‖ ≤ M := by
        rcases hy with rfl | rfl
        · exact (hhor x hx.1.le hx.2).1
        · have := (hhor x hx.1.le hx.2).2
          push_cast; exact this
      have h := integrand_norm_le χ hX0
        (hMel _ (by rw [re_line]; linarith [hx.1]) (by rw [re_line]; linarith [hx.2])) hM'
      rw [re_line] at h
      refine h.trans ?_
      have hy0 : y ≠ 0 := by rcases hy with rfl | rfl <;> [exact hT0.ne'; linarith]
      have h4 := inv_normSq_le_t x y hy0
      have hy2 : y ^ 2 = T ^ 2 := by rcases hy with rfl | rfl <;> ring
      rw [hy2] at h4
      have hXx : X ^ x ≤ Real.exp 1 * X := by
        rw [← hXσ₀]; exact Real.rpow_le_rpow_of_exponent_le hX1 hx.2
      have hk : 0 ≤ M * C * ε⁻¹ := by positivity
      rw [hKH, mul_inv]
      calc M * (C * (ε⁻¹ * (‖(x : ℂ) + y * I‖ ^ 2)⁻¹)) * X ^ x
          = M * C * ε⁻¹ * (‖(x : ℂ) + y * I‖ ^ 2)⁻¹ * X ^ x := by ring
        _ ≤ M * C * ε⁻¹ * (1 / T ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    have hKH0 : 0 ≤ KH := by positivity
    have : |σ₀ - σ₁| ≤ 3 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact mul_le_mul_of_nonneg_left this hKH0
  -- assembly
  have hS := smoothedChebyshevChi_eq χ Article169.A81N11.bump_smooth Article169.A81N11.bump_nn
      Article169.A81N11.supp Article169.A81N11.bump_mass hX
    εpos ε1
  rw [← hS]
  simp only [VerticalIntegral']
  rw [norm_smul, hV]
  have hnorm : ‖(1 / (2 * π * I) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm]
  have htot : ‖I • (∫ t in Iic (-T), f (σ₀ + t * I)) + VIntegral f σ₁ (-T) T -
      HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T + I • ∫ t in Ici T, f (σ₀ + t * I)‖ ≤
      K / T + KL * π + KH * (3 / 2) + KH * (3 / 2) + K / T := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ (hhor' T (Or.inl rfl)))
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hhor' (-T) (Or.inr rfl)))
      refine (norm_add_le _ _).trans (add_le_add ?_ hleft')
      rw [norm_smul, Complex.norm_I, one_mul]; exact htail2
    · rw [norm_smul, Complex.norm_I, one_mul]; exact htail1
  have hpi : 0 < 2 * π := by positivity
  calc 1 / (2 * π) * ‖_‖ ≤ 1 / (2 * π) * (K / T + KL * π + KH * (3 / 2) + KH * (3 / 2) + K / T) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = _ := by
        rw [hK, hKL, hKH]
        dsimp only [C]
        field_simp
        ring


set_option maxHeartbeats 260000
set_option maxRecDepth 4096

/-- The constant includes both infinite tails. The other three sides
cost at most another 7500/y^40 in units of X/y^22. -/
theorem price {X y a : ℝ} (hx : 0 < X) (hy : 10^38 ≤ y)
    (hpow : X^a ≤ X/(y^40)^2) :
    1800 / (2 * π * (y^16)⁻¹) *
      (2 * Real.exp 1 * y^2 * X / y^40 + 4 * π * y^2 * X^a +
        3 * Real.exp 1 * y^2 * X / (y^40)^2) ≤ 1801 * X / y^22 := by
  have h1 : 1 < y := by linarith only [hy]
  have h0 : 0 < y := by linarith only [h1]
  have ht : 7500 ≤ y^40 := by
    exact le_trans (by linarith only [hy]) (le_self_pow₀ h1.le (by decide : 40 ≠ 0))
  have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have hpi : π ≤ 4 := by linarith only [Real.pi_lt_four]
  have hc : 1800 / (2 * π * (y^16)⁻¹) ≤ 300 * y^16 := by
    rw [div_le_iff₀ (by positivity)]
    have h : y^16 * (y^16)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    calc
      (1800:ℝ) ≤ 600 * π := by linarith only [Real.pi_gt_three]
      _ = 300 * y^16 * (2 * π * (y^16)⁻¹) := by
        linear_combination -600 * π * h
  calc
    _ ≤ 300 * y^16 * (2 * 3 * y^2 * X / y^40 +
        4 * 4 * y^2 * (X/(y^40)^2) + 3 * 3 * y^2 * X / (y^40)^2) := by
      refine mul_le_mul hc (add_le_add (add_le_add ?_ ?_) ?_) (by positivity) (by positivity)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (sq_nonneg _))
          hx.le) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpi (by norm_num)) (sq_nonneg _)) hpow
          (by positivity) (by positivity)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (sq_nonneg _))
          hx.le) (by positivity)
    _ = (1800 + 7500/y^40) * X / y^22 := by field_simp; ring
    _ ≤ 1801 * X / y^22 := by
      have hs : 7500/y^40 ≤ 1 := (div_le_one (by positivity)).mpr ht
      have : 1800 + 7500/y^40 ≤ 1801 := by linarith only [hs]
      gcongr

theorem budget {X y : ℝ} (hx : 0 < X) (hy : 10^38 ≤ y) :
    1801 * X / y^22 ≤ 0.1 * X / y^14 := by
  have h1 : 1 ≤ y := by linarith only [hy]
  have h0 : 0 < y := by linarith only [h1]
  have h8 : 1801 ≤ 0.1 * y^8 := by
    linarith only [hy,le_self_pow₀ h1 (by decide : 8 ≠ 0)]
  calc
    _ ≤ 0.1 * y^8 * X / y^22 := by gcongr
    _ = _ := by field_simp

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {X a : ℝ}

/-- The bound with a supplied power saving at any admissible left edge. -/
theorem smoothed_strong (hχ : χ ≠ 1) (hX : 3 < X) (hy : 10^38 ≤ Real.log X)
    (ha : 1/2 ≤ a) (ha' : a < 1) (hpow : X ^ a ≤ X / (Real.log X ^ 40)^2)
    (hzero : ∀ s ∈ Rectangle ((a : ℂ) - I * ((Real.log X ^ 40 : ℝ) : ℂ))
        (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + I * ((Real.log X ^ 40 : ℝ) : ℂ)),
        DirichletCharacter.LFunction χ s ≠ 0)
    (hright : ∀ t : ℝ, ‖deriv (DirichletCharacter.LFunction χ) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I) /
        DirichletCharacter.LFunction χ (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I)‖ ≤ Real.log X ^ 2)
    (hleft : ∀ t : ℝ, |t| ≤ (Real.log X ^ 40) → ‖deriv (DirichletCharacter.LFunction χ) ((a : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((a : ℂ) + t * I)‖ ≤ Real.log X ^ 2)
    (hhor : ∀ σ : ℝ, a ≤ σ → σ ≤ 1 + (Real.log X)⁻¹ →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + ((Real.log X ^ 40 : ℝ) : ℂ) * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + ((Real.log X ^ 40 : ℝ) : ℂ) * I)‖ ≤ Real.log X ^ 2 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (-((Real.log X ^ 40 : ℝ) : ℂ)) * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + (-((Real.log X ^ 40 : ℝ) : ℂ)) * I)‖ ≤ Real.log X ^ 2) :
    ‖∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 bump ((Real.log X ^ 16)⁻¹) (n / X)‖ ≤
      1801 * X / Real.log X ^ 22 := by
  have h1 : 1 < Real.log X := by linarith only [hy]
  have h0 : 0 < Real.log X := by linarith only [h1]
  have he : (Real.log X ^ 16)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 (by decide))
  exact (contour_bound q χ hχ X ((Real.log X ^ 16)⁻¹) a (Real.log X ^ 40)
    (Real.log X ^ 2) (Real.log X ^ 2) hX (by positivity) he ha ha'
    (one_le_pow₀ h1.le) (sq_nonneg _) (sq_nonneg _) hzero hright hleft hhor).trans
      (price (by linarith only [hX]) hy hpow)

/-- At the requested error scale, with the same rectangle and line assumptions. -/
theorem smoothed_bound (hχ : χ ≠ 1) (hX : 3 < X) (hy : 10^38 ≤ Real.log X)
    (ha : 1/2 ≤ a) (ha' : a < 1) (hpow : X ^ a ≤ X / (Real.log X ^ 40)^2)
    (hzero : ∀ s ∈ Rectangle ((a : ℂ) - I * ((Real.log X ^ 40 : ℝ) : ℂ))
        (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + I * ((Real.log X ^ 40 : ℝ) : ℂ)),
        DirichletCharacter.LFunction χ s ≠ 0)
    (hright : ∀ t : ℝ, ‖deriv (DirichletCharacter.LFunction χ) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I) /
        DirichletCharacter.LFunction χ (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I)‖ ≤ Real.log X ^ 2)
    (hleft : ∀ t : ℝ, |t| ≤ (Real.log X ^ 40) → ‖deriv (DirichletCharacter.LFunction χ) ((a : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((a : ℂ) + t * I)‖ ≤ Real.log X ^ 2)
    (hhor : ∀ σ : ℝ, a ≤ σ → σ ≤ 1 + (Real.log X)⁻¹ →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + ((Real.log X ^ 40 : ℝ) : ℂ) * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + ((Real.log X ^ 40 : ℝ) : ℂ) * I)‖ ≤ Real.log X ^ 2 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (-((Real.log X ^ 40 : ℝ) : ℂ)) * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + (-((Real.log X ^ 40 : ℝ) : ℂ)) * I)‖ ≤ Real.log X ^ 2) :
    ‖∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 bump ((Real.log X ^ 16)⁻¹) (n / X)‖ ≤
      0.1 * X / Real.log X ^ 14 :=
  (smoothed_strong hχ hX hy ha ha' hpow hzero hright hleft hhor).trans
    (budget (by linarith only [hX]) hy)

/-- Left endpoint for the common zero-free strip. -/
def edge (X : ℝ) := 1 - A81N11.width (100 * Real.log (Real.log X))

theorem edge_saving (hX : 2 ≤ X) (hy : 10^38 ≤ Real.log X) :
    3 < X ∧ 1/2 ≤ edge X ∧ edge X < 1 ∧ X ^ edge X ≤ X / (Real.log X ^ 40)^2 := by
  have h3 : 3 < X := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < X)]
  have hl : 1 ≤ Real.log (Real.log X) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hy])]
    linarith only [hy,Real.exp_one_lt_d9]
  have hw := Article169.A81N11.width_small
    (by linarith only [hl] : 1 ≤ 100 * Real.log (Real.log X))
  exact ⟨h3,by unfold edge; linarith only [hw.2],by unfold edge; linarith only [hw.1],
    Article169.A81N11.save h3 hy⟩

/-- Convert the closed complex rectangle to inequalities on the two
real coordinates. The right-line estimate also applies beyond the box. -/
theorem smoothed_box (hχ : χ ≠ 1) (hX : 2 ≤ X) (hy : 10^38 ≤ Real.log X)
    (hright : ∀ t : ℝ, ‖deriv (DirichletCharacter.LFunction χ) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I) /
      DirichletCharacter.LFunction χ (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I)‖ ≤ Real.log X ^ 2)
    (hbox : ∀ s : ℂ, edge X ≤ s.re → s.re ≤ 1 + (Real.log X)⁻¹ → |s.im| ≤ Real.log X ^ 40 →
      DirichletCharacter.LFunction χ s ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ Real.log X ^ 2) :
    ‖∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 bump ((Real.log X ^ 16)⁻¹) (n / X)‖ ≤
      0.1 * X / Real.log X ^ 14 := by
  obtain ⟨h3,ha,ha',hp⟩ := edge_saving hX hy
  let T : ℝ := Real.log X ^ 40
  have ht : 0 ≤ T := by unfold T; positivity
  have hy0 : 0 < Real.log X := by linarith only [hy]
  have hab : edge X ≤ 1 + (Real.log X)⁻¹ :=
    ha'.le.trans (le_add_of_nonneg_right (by positivity))
  have hline (σ t : ℝ) (l : edge X ≤ σ) (u : σ ≤ 1 + (Real.log X)⁻¹) (v : |t| ≤ T) :
      ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + t * I)‖ ≤ Real.log X ^ 2 :=
    (hbox _ (by simpa using l) (by simpa using u) (by simpa using v)).2
  refine smoothed_bound hχ h3 hy ha ha' hp ?_ hright
    (fun t h => hline _ t le_rfl hab h) ?_
  · intro s hs
    change s ∈ Rectangle ((edge X : ℂ) - I * T) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + I * T) at hs
    simp only [Rectangle,Complex.mem_reProdIm,sub_re,ofReal_re,mul_re,I_re,ofReal_im,I_im,
      zero_mul,mul_zero,sub_zero,add_re,one_mul,sub_self,add_zero,sub_im,mul_im,add_im,
      zero_add,zero_sub,Set.uIcc_of_le hab,Set.uIcc_of_le (neg_le_self ht)] at hs
    exact (hbox s hs.1.1 hs.1.2 (abs_le.mpr hs.2)).1
  · intro σ l u
    exact ⟨hline σ T l u (by rw [abs_of_nonneg ht]),
      hline σ (-T) l u (by rw [abs_neg,abs_of_nonneg ht])⟩

/-- Direct mesh specialization in the coordinates σ + I*t. The only
analytic inputs at a node are the right line and the zero-free box
with its bound. The power saving follows from the printed threshold. -/
theorem smoothed_node {N k : ℕ} (hn : threshold ≤ N) (hk : k ≠ 0) (hχ : χ ≠ 1) :
    let X : ℝ := A78N12.node N k
    let y := Real.log X
    let ell := 100 * Real.log y
    let a := 1 - 1 / (2 * 10^7 * ell)
    let T := y^40
    (∀ t : ℝ, ‖deriv (DirichletCharacter.LFunction χ) (((1 + y⁻¹ : ℝ) : ℂ) + t * I) /
      DirichletCharacter.LFunction χ (((1 + y⁻¹ : ℝ) : ℂ) + t * I)‖ ≤ y^2) →
    (∀ σ t : ℝ, a ≤ σ → σ ≤ 1 + y⁻¹ → |t| ≤ T →
      DirichletCharacter.LFunction χ (σ + I * t) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction χ) (σ + I * t) /
        DirichletCharacter.LFunction χ (σ + I * t)‖ ≤ y^2) →
    ‖∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 bump ((y^16)⁻¹) (n / X)‖ ≤
      0.1 * X / y^14 := by
  intro X y ell a T hright hbox
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  refine smoothed_box hχ hx hy hright ?_
  intro s hl hu ht
  have h := hbox s.re s.im hl hu ht
  rw [mul_comm I,Complex.re_add_im] at h
  exact h

#print axioms contour_bound
#print axioms price
#print axioms budget
#print axioms smoothed_strong
#print axioms smoothed_bound
#print axioms edge_saving
#print axioms smoothed_box
#print axioms smoothed_node
end Article169.B81N02
