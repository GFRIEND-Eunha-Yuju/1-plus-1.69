import A81N11
import Region81
import Vendor.GoldbachLean.LeanLab.PNTPort.PsiChi.Assembly

/-! A contour with a possible exceptional pole. For the counterclockwise
rectangle a real simple zero of L contributes -2πi R. The smoothed sum
therefore has main term -R. The edge estimates below specialize the
PNTPort.PsiChi.Contour proof to the verified A81N11 bump. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical LSeries.notation
open Set Filter Complex Real MeasureTheory
open ArithmeticFunction (vonMangoldt)
open LeanLab.PNTPort LeanLab.PNTPort.PsiChi LeanLab.PNTPort.DirichletZF
namespace Article169.B81N11
open private Article169.A81N11.bump Article169.A81N11.bump_smooth
  Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass
  Article169.A81N11.decay Article169.A81N11.save Article169.A81N11.width_small
  Article169.A81N11.log_four from A81N11
local notation "Λ" => vonMangoldt
local notation "𝓜" => mellin

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Uniform right edge from the explicitly priced principal series. -/
theorem right_edge (χ : DirichletCharacter ℂ q) {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ‖deriv (DirichletCharacter.LFunction χ) (((1 + d : ℝ) : ℂ) + t * I) /
      DirichletCharacter.LFunction χ (((1 + d : ℝ) : ℂ) + t * I)‖ ≤ 1/d + 6 := by
  set s : ℂ := ((1 + d : ℝ) : ℂ) + t * I with hsdef
  have hsre : s.re = 1 + d := by simp [hsdef]
  have hs : 1 < s.re := by rw [hsre]; linarith [hd]
  have hσ : 1 < ((1 + d : ℝ) : ℂ).re := by simp; linarith [hd]
  have e := LSeries_chi_vonMangoldt_eq χ hs
  have hn : ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ =
      ‖LSeries (↗χ * ↗Λ) s‖ := by rw [e, neg_div, norm_neg]
  rw [hn]
  have s1 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).norm
  have s2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hσ).norm
  have hterm : ∀ n, ‖LSeries.term (↗χ * ↗Λ) s n‖ ≤
      ‖LSeries.term (fun n ↦ (Λ n : ℂ)) ((1 + d : ℝ) : ℂ) n‖ := by
    intro n
    refine (LSeries.norm_term_le s (g := fun n ↦ (Λ n : ℂ)) ?_).trans
      (LSeries.norm_term_le_of_re_le_re _ (by rw [hsre]; simp) n)
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
  have hle : ‖LSeries (↗χ * ↗Λ) s‖ ≤
      ∑' n, ‖LSeries.term (fun n ↦ (Λ n : ℂ)) ((1 + d : ℝ) : ℂ) n‖ :=
    (norm_tsum_le_tsum_norm s1).trans (s1.tsum_le_tsum hterm s2)
  have hre : ∑' n, ‖LSeries.term (fun n ↦ (Λ n : ℂ)) ((1 + d : ℝ) : ℂ) n‖ =
      (LSeries (fun n ↦ (Λ n : ℂ)) ((1 + d : ℝ) : ℂ)).re := by
    simp only [LSeries]
    rw [Complex.re_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt hσ)]
    congr 1; ext n; exact norm_term_vonMangoldt_real (1 + d) n
  rw [hre] at hle
  exact hle.trans (A81N05.pole hd)

/-- R is the negative of the normalized contour integral. It may be zero.
    No nonvanishing on the interior of the rectangle is required. -/
theorem contour_bound (hχ : χ ≠ 1) {X ε σ₁ T M₀ M : ℝ} {R : ℂ}
    (hX : 3 < X) (εpos : 0 < ε) (ε1 : ε < 1) (hσ₁ : 1 / 2 ≤ σ₁)
    (hσ₁1 : σ₁ < 1) (hT : 1 ≤ T) (hM₀0 : 0 ≤ M₀) (hM0 : 0 ≤ M)
    (hrect : RectangleIntegral (SmoothedChiIntegrand χ Article169.A81N11.bump ε X) ((σ₁ : ℂ) - I * T)
        (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + I * T) = -(2 * π * I) * R)
    (hM₀ : ∀ t : ℝ, ‖deriv (DirichletCharacter.LFunction χ) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I) /
        DirichletCharacter.LFunction χ (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I)‖ ≤ M₀)
    (hleft : ∀ t : ℝ, |t| ≤ T → ‖deriv (DirichletCharacter.LFunction χ) ((σ₁ : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((σ₁ : ℂ) + t * I)‖ ≤ M)
    (hhor : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ 1 + (Real.log X)⁻¹ →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + T * I)‖ ≤ M ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (-T) * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + (-T) * I)‖ ≤ M) :
    ‖(∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 Article169.A81N11.bump ε (n / X)) + R‖ ≤
      1800 / (2 * π * ε) * (2 * Real.exp 1 * M₀ * X / T + 4 * π * M * X ^ σ₁ +
          3 * Real.exp 1 * M * X / T ^ 2) := by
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
  set f := SmoothedChiIntegrand χ Article169.A81N11.bump ε X with hf
  have hT0 : 0 < T := by linarith
  -- the Mellin bound in the form used below
  have hMel : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖𝓜 (fun x ↦ (Smooth1 Article169.A81N11.bump ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ :=
    fun s h1 h2 ↦ Article169.A81N11.decay εpos ε1 (by linarith) h2
  have re_line : ∀ σ t : ℝ, ((σ : ℂ) + t * I).re = σ := by intro σ t; simp
  have im_line : ∀ σ t : ℝ, ((σ : ℂ) + t * I).im = t := by intro σ t; simp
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
    have hd := integrand_differentiableAt hχ Article169.A81N11.bump_smooth Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass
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
  change RectangleIntegral f ((σ₁ : ℂ) - I * T) ((σ₀ : ℂ) + I * T) =
    -(2 * π * I) * R at hrect
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul,
    mul_zero, sub_zero, add_re, one_mul, sub_self, add_zero, sub_im, mul_im, add_im, zero_add,
    zero_sub] at hrect
  have hsplit := verticalIntegral_split_three (f := f) (σ := σ₀) (-T) T hint
  have hV : VerticalIntegral f σ₀ + (2 * π * I) * R =
      I • (∫ t in Iic (-T), f (σ₀ + t * I)) + VIntegral f σ₁ (-T) T -
        HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T + I • ∫ t in Ici T, f (σ₀ + t * I) := by
    rw [hsplit]
    have : VIntegral f σ₀ (-T) T + (2 * π * I) * R =
        VIntegral f σ₁ (-T) T - HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T := by
      linear_combination hrect
    linear_combination this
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
  have hS := smoothedChebyshevChi_eq χ Article169.A81N11.bump_smooth Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass hX
    εpos ε1
  rw [← hS]
  simp only [VerticalIntegral']
  have hscale : (1 / (2 * π * I) : ℂ) • VerticalIntegral f σ₀ + R =
      (1 / (2 * π * I) : ℂ) • (VerticalIntegral f σ₀ + (2 * π * I) * R) := by
    rw [smul_add,add_right_inj,smul_eq_mul,one_div]
    have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact (inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero (by norm_num) hpi) I_ne_zero) R).symm
  rw [hscale,norm_smul,hV]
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
        unfold C
        field_simp
        ring

/-- At the agreed height, even a coarse log-derivative bound y^49 on
the shifted edges is affordable. -/
theorem scale_price {X y a : ℝ} (hx : 0 < X) (hy : 10^38 ≤ y)
    (hpow : X^a ≤ X / (y^40)^2) :
    1800 / (2 * π * (y^16)⁻¹) *
      (2 * Real.exp 1 * (y+6) * X / y^40 + 4 * π * y^49 * X ^ a +
        3 * Real.exp 1 * y^49 * X / (y^40)^2) ≤ 0.05 * X / y^14 := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hp : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hc : 1800 / (2 * π * (y^16)⁻¹) ≤ 1800 * y^16 := by
    rw [← div_eq_mul_inv,div_div_eq_mul_div]
    exact div_le_self (by positivity) hp
  let D := y^49*X/(y^40)^2
  have h1 : 2 * Real.exp 1 * (y+6) * X / y^40 ≤ 12 * D := by
    have h49 : y^41 ≤ y^49 := pow_le_pow_right₀ hy1 (by decide)
    calc
      _ ≤ 2 * 3 * (2*y) * X / y^40 := by gcongr; linarith
      _ = 12 * (y^41*X/(y^40)^2) := by field_simp; norm_num
      _ ≤ _ := by unfold D; gcongr
  have h2 : 4 * π * y^49 * X ^ a ≤ 16 * D := by
    calc
      _ ≤ 4 * 4 * y^49 * (X / (y^40)^2) := by gcongr; exact Real.pi_lt_four.le
      _ = _ := by unfold D; ring
  have h3 : 3 * Real.exp 1 * y^49 * X / (y^40)^2 ≤ 9 * D := by
    calc
      _ ≤ 3 * 3 * y^49 * X / (y^40)^2 := by gcongr
      _ = _ := by unfold D; ring
  have hh : 0 ≤ D := by unfold D; positivity
  refine (mul_le_mul hc (add_le_add (add_le_add h1 h2) h3) (by positivity) (by positivity)).trans ?_
  calc
    _ = 66600 * X / y^15 := by unfold D; field_simp; ring
    _ ≤ _ := by field_simp; linarith

private lemma save_half {X : ℝ} (hx : 3 < X) (hy : 10^38 ≤ Real.log X) :
    X ^ (1 - A81N11.width (100 * Real.log (Real.log X))/2) ≤ X / (Real.log X ^ 40)^2 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < Real.log X := by linarith
  have hl := Real.log_pos (by linarith : 1 < Real.log X)
  rw [Real.rpow_sub hx0, Real.rpow_one]
  apply div_le_div_of_nonneg_left hx0.le (by positivity)
  rw [Real.rpow_def_of_pos hx0, ← Real.log_le_iff_le_exp (by positivity),
    Real.log_pow,Real.log_pow,A81N11.width,div_div,← div_eq_mul_one_div,
    le_div_iff₀ (by positivity)]
  norm_num
  linarith [Article169.A81N11.log_four hy,sq_nonneg (Real.log (Real.log X))]

/-- The same estimate with the right edge discharged, for any correction R
specified by the closed contour. The line a may be moved further left. -/
theorem scaled (hχ : χ ≠ 1) {X y a : ℝ} {R : ℂ}
    (hx : 3 < X) (ey : y = Real.log X) (hy : 10^38 ≤ y)
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 1 - A81N11.width (100 * Real.log y)/2)
    (hrect : RectangleIntegral
        (SmoothedChiIntegrand χ Article169.A81N11.bump (y^16)⁻¹ X) ((a : ℂ) - I * (y^40 : ℝ))
        (((1 + y⁻¹ : ℝ) : ℂ) + I * (y^40 : ℝ)) = -(2 * π * I) * R)
    (hleft : ∀ t : ℝ, |t| ≤ y^40 → ‖deriv (DirichletCharacter.LFunction χ) ((a : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((a : ℂ) + t * I)‖ ≤ y^49)
    (hhor : ∀ σ : ℝ, a ≤ σ → σ ≤ 1 + y⁻¹ →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (y^40 : ℝ) * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + (y^40 : ℝ) * I)‖ ≤ y^49 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + -(↑(y^40 : ℝ)) * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + -(↑(y^40 : ℝ)) * I)‖ ≤ y^49) :
    ‖(∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 Article169.A81N11.bump (y^16)⁻¹ (n / X)) +
      R‖ ≤ 0.05 * X / y^14 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hl : 1 ≤ 100 * Real.log y := by
    have h := (Real.le_log_iff_exp_le hy0).mpr
      (show Real.exp 1 ≤ y by linarith [Real.exp_one_lt_d9])
    linarith
  have ha1 : a < 1 := by linarith [(Article169.A81N11.width_small hl).1]
  have ht := one_le_pow₀ (n := 40) hy1
  have he1 : (y^16)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
    linarith [le_self_pow₀ hy1 (by decide : 16 ≠ 0)])
  have hpow : X^a ≤ X / (y^40)^2 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) ha').trans
    subst y
    exact save_half hx hy
  apply le_trans _ (scale_price hx0 hy hpow)
  subst y
  refine contour_bound hχ hx (by positivity) he1 ha ha1 ht (by positivity) (by positivity)
    hrect (fun t ↦ ?_) hleft hhor
  simpa only [one_div,inv_inv] using right_edge χ (inv_pos.mpr hy0) t

open A78N12 (node)
open A80N05 (Pair low)
open A81N05 (heightLog cutoff Root)
open Page81 (Candidate)
open DirichletCharacter (LFunction)
variable {N k : ℕ} {p : Pair} {y t σ a : ℝ}

private lemma tower_facts (hy : 10^38 ≤ y) :
    1 ≤ 100 * Real.log y ∧ 100 * Real.log y ≤ y ∧
    1/y ≤ A81N11.width (100 * Real.log y) ∧ A81N11.width (100 * Real.log y) ≤ 1/12 := by
  have hy0 : 0 < y := by linarith
  have h := (Real.le_log_iff_exp_le hy0).mpr
    (show Real.exp 1 ≤ y by linarith [Real.exp_one_lt_d9])
  have hp : 0 < Real.log y := by linarith
  have h' := Article169.A81N11.log_four hy
  have hs := mul_le_mul_of_nonneg_right h hp.le
  refine ⟨by linarith,by linarith,?_,?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The enlarged height includes every zero in the shifted radius-3/4 disks. -/
theorem height_control (hy : 10^38 ≤ y) (hn : Real.log N ≤ 2*y) (ht : |t| ≤ y^40 + 1) :
    heightLog N t ≤ 100 * Real.log y := by
  have h1 : 1 ≤ y := by linarith
  have h0 : 0 < y := by linarith
  have hn0 := Real.log_natCast_nonneg N
  have hc : cutoff N ≤ y^8 := by
    calc
      _ ≤ 10^30 * (2*y)^7 := by unfold cutoff; gcongr
      _ = (10^30*2^7) * y^7 := by ring
      _ ≤ y * y^7 := by gcongr; linarith
      _ = _ := by ring
  rcases hn0.eq_or_lt with h|hn1
  · have e := h.symm
    simpa [heightLog,cutoff,e] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) (Real.log_nonneg h1))
  have hl : 1 ≤ y^40 := one_le_pow₀ h1
  have hc0 : 0 < cutoff N := by unfold cutoff; positivity
  have hu : y ≤ y^44 := le_self_pow₀ h1 (by decide)
  unfold heightLog
  rw [show 100 * Real.log y = Real.log (y^100) by rw [Real.log_pow]; norm_num]
  apply Real.log_le_log (by positivity)
  calc
    _ ≤ 18 * (y^8)^2 * (5*y^40) := by gcongr; linarith
    _ = 90 * y^56 := by ring
    _ ≤ y^44 * y^56 := by gcongr; linarith
    _ = _ := by ring

private lemma largeN (hn : threshold ≤ N) : (1:ℝ) ≤ N := by
  exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)

/-- Every zero in the extended box within 3w of 1 is the Page candidate.
    This is also suitable for proving the uniqueness hypothesis on the contour. -/
theorem near_zero (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hN : Real.log N ≤ 2*y)
    (hp : p ∈ low N N) [NeZero p.1] {ρ : ℂ} (hz : LFunction p.2 ρ = 0)
    (ht : |ρ.im| ≤ y^40 + 1) :
    ρ.re ≤ 1 - 3 * A81N11.width (100 * Real.log y) ∨ Candidate N p ρ := by
  have hr : Root p ρ := ⟨inferInstance,hz⟩
  rcases A81N05.strip hn (largeN hn) le_rfl hp hr with h|h
  · left
    have hl := (one_le_log_Bt (N := p.1) ρ.im).trans
      (A81N05.log_control hn (largeN hn) le_rfl hp ρ.im).1
    have hL := (tower_facts hy).1
    have hh := height_control hy hN ht
    refine h.trans (sub_le_sub_left ?_ _)
    unfold A81N11.width
    rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · exact Or.inr ⟨(Finset.mem_filter.mp h.1).1,hr,h.2.1⟩

private lemma chi_ne (hp : p ∈ low N N) [NeZero p.1] : p.2 ≠ 1 :=
  Page81.principal_excluded (Finset.mem_filter.mp hp).1

/-- One estimate covers the horizontal edges and any left edge separated
    from the unique possible candidate by at least 1/y. -/
theorem edge (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hN : Real.log N ≤ 2*y)
    (hp : p ∈ low N N) [NeZero p.1] (ht : |t| ≤ y^40)
    (hσ : 1 - 2 * A81N11.width (100 * Real.log y) ≤ σ) (hσ' : σ ≤ 2)
    (hsep : ∀ ρ : ℂ, Candidate N p ρ → 1/y ≤ ‖(σ:ℂ) + t*I - ρ‖) :
    LFunction p.2 ((σ:ℂ) + t*I) ≠ 0 ∧
    ‖deriv (LFunction p.2) ((σ:ℂ) + t*I) / LFunction p.2 ((σ:ℂ) + t*I)‖ ≤ y^49 := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hη : 0 < 1/y := by positivity
  obtain ⟨hL,hu,hw,hw'⟩ := tower_facts hy
  let s : ℂ := σ + t * I
  let c : ℂ := 3/2 + I*t
  have hs : ‖s-c‖ ≤ 2/3 := by
    have e : s-c = ((σ - 3/2:ℝ):ℂ) := by apply Complex.ext <;> simp [s,c]
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hw',hσ,hσ']
  have hd : ∀ ρ : ℂ, LFunction p.2 ρ = 0 → ‖ρ-c‖ ≤ 3/4 → 1/y ≤ ‖s-ρ‖ := by
    intro ρ hz hc
    have hv : |ρ.im - t| ≤ 3/4 := by
      simpa [c] using (Complex.abs_im_le_norm (ρ-c)).trans hc
    have hr : |ρ.im| ≤ y^40 + 1 := by
      have hu := abs_add_le (ρ.im-t) t
      rw [sub_add_cancel] at hu
      linarith
    rcases near_zero hn hy hN hp hz hr with h | h
    · refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.sub_re, show s.re = σ by simp [s]]
      linarith only [hw,hσ,h]
    · exact hsep ρ h
  have hne : LFunction p.2 s ≠ 0 := by
    intro hz
    have h := hd s hz (hs.trans (by norm_num))
    rw [sub_self,norm_zero] at h
    exact hη.not_ge h
  refine ⟨hne,(logDeriv_le_of_dist (chi_ne hp) t hs hne hη hd).trans ?_⟩
  have hB := one_le_log_Bt (N := p.1) t
  have hY := (A81N05.log_control hn (largeN hn) le_rfl hp t).1.trans
    ((height_control hy hN (by linarith : |t| ≤ y^40+1)).trans hu)
  have h109 : 1/10 ≤ Real.log (10/9) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<10/9 by norm_num)
    norm_num at h
    exact h
  have h1 : K0 * Real.log (Bt p.1 t) ≤ 16000 * y :=
    mul_le_mul A81N05.K0_le hY (by linarith) (by norm_num)
  have h2 : Real.log (Bt p.1 t) / Real.log (10/9) ≤ 10 * y := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [hY,mul_le_mul_of_nonneg_left h109 hy0.le]
  refine (add_le_add h1 (div_le_div_of_nonneg_right h2 hη.le)).trans ?_
  rw [one_div,div_inv_eq_mul]
  have h3 : y^3 ≤ y^49 := pow_le_pow_right₀ hy1 (by decide)
  linarith only [h3,mul_le_mul_of_nonneg_right hy (sq_nonneg y),
    mul_le_mul_of_nonneg_right hy hy0.le,hy0]

private lemma node_facts (hn : threshold ≤ N) (hk : k ≠ 0)
    {X : ℝ} (hx : X = (node N k : ℝ)) (ey : y = Real.log X) :
    3 < X ∧ 10^38 ≤ y ∧ Real.log N ≤ 2*y := by
  subst X y
  obtain ⟨h1,h2,_⟩ := Small80.at_node hn hk
  exact ⟨by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < node N k by linarith)],
    h2,by linarith only [h2,A80N05.node_log hn hk]⟩

private lemma axis (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hN : Real.log N ≤ 2*y)
    (hp : p ∈ low N N) [NeZero p.1] (ht : |t| = y^40)
    (hσ : 1 - 2 * A81N11.width (100 * Real.log y) ≤ σ) (hσ' : σ ≤ 1+y⁻¹) :
    LFunction p.2 ((σ:ℂ) + t*I) ≠ 0 ∧
    ‖deriv (LFunction p.2) ((σ:ℂ) + t*I) / LFunction p.2 ((σ:ℂ) + t*I)‖ ≤ y^49 := by
  have h1 : 1 ≤ y := by linarith
  have h2 := inv_le_one_of_one_le₀ h1
  refine edge hn hy hN hp ht.le hσ (by linarith) ?_
  intro ρ hρ
  obtain ⟨hr,_,_⟩ := A81N05.real_box hn hρ.1 hρ.2.1 hρ.2.2
  apply le_trans _ (Complex.abs_im_le_norm _)
  rw [sub_im,hr,sub_zero,show ((σ:ℂ)+t*I).im = t by simp,ht,one_div]
  exact h2.trans (one_le_pow₀ h1)

/-- At a node the only analytic input is the closed integral, provided
    no candidate lies within 1/y of the selected left edge. -/
theorem node_scaled (hn : threshold ≤ N) (hk : k ≠ 0)
    {X : ℝ} (hx : X = (node N k : ℝ)) (ey : y = Real.log X)
    (hp : p ∈ low N N) [NeZero p.1] {R : ℂ}
    (ha : 1 - 2 * A81N11.width (100 * Real.log y) ≤ a)
    (hb : a ≤ 1 - A81N11.width (100 * Real.log y)/2)
    (hsep : ∀ ρ : ℂ, Candidate N p ρ → 1/y ≤ |a - ρ.re|)
    (hrect : RectangleIntegral
        (SmoothedChiIntegrand p.2 Article169.A81N11.bump (y^16)⁻¹ X) ((a : ℂ) - I * (y^40 : ℝ))
        (((1 + y⁻¹ : ℝ) : ℂ) + I * (y^40 : ℝ)) = -(2 * π * I) * R) :
    ‖(∑' n : ℕ, p.2 (n : ZMod p.1) * Λ n * Smooth1 Article169.A81N11.bump (y^16)⁻¹ (n / X)) +
      R‖ ≤ 0.05 * X / y^14 := by
  obtain ⟨hx3,hy,hN⟩ := node_facts hn hk hx ey
  have hw := (tower_facts hy).2.2
  have hy0 : 0 < y := by linarith
  have ht : 0 ≤ y^40 := by positivity
  refine scaled (chi_ne hp) hx3 ey hy (by linarith) hb hrect ?_ ?_
  · intro t h
    refine (edge hn hy hN hp h ha (by linarith [show 0 < 1/y by positivity]) ?_).2
    intro ρ hρ
    refine (hsep ρ hρ).trans ?_
    simpa only [sub_re,add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,
      add_zero] using Complex.abs_re_le_norm ((a:ℂ)+t*I-ρ)
  · intro σ h1 h2
    have ht' : |-(y^40)| = y^40 := by rw [abs_neg,abs_of_nonneg ht]
    have hu := (axis hn hy hN hp ht' (ha.trans h1) h2).2
    rw [ofReal_neg] at hu
    exact ⟨(axis hn hy hN hp (abs_of_nonneg ht) (ha.trans h1) h2).2,hu⟩

private lemma smoothing_diff {X : ℝ} (hx : 3 < X) (hy : 10^38 ≤ y)
    (hp : p ∈ low N N) [NeZero p.1] {s : ℂ} (hs : 0 < s.re) (hz : LFunction p.2 s ≠ 0) :
    DifferentiableAt ℂ
      (SmoothedChiIntegrand p.2 Article169.A81N11.bump (y^16)⁻¹ X) s := by
  have hy1 : 1 ≤ y := by linarith
  have he1 : (y^16)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
    linarith [le_self_pow₀ hy1 (by decide : 16 ≠ 0)])
  exact integrand_differentiableAt (chi_ne hp) Article169.A81N11.bump_smooth
    Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass
    (by linarith) (by positivity) he1 hs hz

private lemma empty_rect (hn : threshold ≤ N) {X b : ℝ}
    (hx : 3 < X) (hy : 10^38 ≤ y) (hN : Real.log N ≤ 2*y) (hp : p ∈ low N N) [NeZero p.1]
    (ha : 1 - 2 * A81N11.width (100 * Real.log y) ≤ a) (hab : a ≤ b)
    (hne : ∀ ρ : ℂ, Candidate N p ρ → ρ.re ∉ Icc a b) :
    RectangleIntegral
      (SmoothedChiIntegrand p.2 Article169.A81N11.bump (y^16)⁻¹ X)
      ((a:ℂ) - I * (y^40 : ℝ)) ((b:ℂ) + I * (y^40 : ℝ)) = 0 := by
  have hy0 : 0 < y := by linarith
  have ht : -(y^40) ≤ y^40 := neg_le_self (by positivity)
  have hw := (tower_facts hy).2.2
  have hw0 : 0 < A81N11.width (100 * Real.log y) := (by positivity : 0 < 1/y).trans_le hw.1
  refine HolomorphicOn.vanishesOnRectangle ?_ subset_rfl
  intro s hs
  simp only [Rectangle,Complex.mem_reProdIm,sub_re,ofReal_re,mul_re,I_re,ofReal_im,I_im,
    zero_mul,mul_zero,sub_zero,add_re,one_mul,sub_self,add_zero,sub_im,mul_im,add_im,zero_add,
    zero_sub,Set.uIcc_of_le hab,Set.uIcc_of_le ht] at hs
  refine (smoothing_diff hx hy hp (by linarith [hs.1.1]) ?_).differentiableWithinAt
  intro hz
  have hts : |s.im| ≤ y^40 := abs_le.mpr hs.2
  rcases near_zero hn hy hN hp hz (by linarith) with hl|hc
  · linarith only [hl,ha,hw0,hs.1.1]
  · exact hne s hc hs.1

private lemma horiz_int (hn : threshold ≤ N) {X b : ℝ}
    (hx : 3 < X) (hy : 10^38 ≤ y) (hN : Real.log N ≤ 2*y) (hp : p ∈ low N N) [NeZero p.1]
    (ha : 1 - 2 * A81N11.width (100 * Real.log y) ≤ a) (hab : a ≤ b) (hb : b ≤ 1+y⁻¹)
    (ht : |t| = y^40) :
    IntervalIntegrable (fun x : ℝ ↦
      SmoothedChiIntegrand p.2 Article169.A81N11.bump (y^16)⁻¹ X ((x:ℂ)+t*I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro x h
  have hw := (tower_facts hy).2.2.2
  have hd := smoothing_diff hx hy hp (s := (x:ℂ)+t*I) (by simp; linarith [h.1])
    (axis hn hy hN hp ht (ha.trans h.1) (h.2.trans hb)).1
  exact (hd.continuousAt.comp (f := fun u : ℝ ↦ (u:ℂ)+t*I) (x := x)
    (by fun_prop : ContinuousAt (fun u : ℝ ↦ (u:ℂ)+t*I) x)).continuousWithinAt

/-- Move the left edge from a to 1-2w when the slab contains no candidate.
    In particular, a pole just to the right of a requires no lower bound
    on its distance from a. -/
theorem move_left (hn : threshold ≤ N) {X : ℝ}
    (hx : 3 < X) (hy : 10^38 ≤ y) (hN : Real.log N ≤ 2*y) (hp : p ∈ low N N) [NeZero p.1]
    (ha : 1 - 2 * A81N11.width (100 * Real.log y) ≤ a) (ha' : a ≤ 1)
    (hne : ∀ ρ : ℂ, Candidate N p ρ → a < ρ.re) :
    RectangleIntegral (SmoothedChiIntegrand p.2 Article169.A81N11.bump (y^16)⁻¹ X)
      (((1 - 2*A81N11.width (100 * Real.log y):ℝ):ℂ) - I*(y^40:ℝ))
      (((1+y⁻¹:ℝ):ℂ) + I*(y^40:ℝ)) =
    RectangleIntegral (SmoothedChiIntegrand p.2 Article169.A81N11.bump (y^16)⁻¹ X)
      ((a:ℂ) - I*(y^40:ℝ)) (((1+y⁻¹:ℝ):ℂ) + I*(y^40:ℝ)) := by
  have hy0 : 0 < y := by linarith
  have hab : a ≤ 1 + y⁻¹ := ha'.trans (le_add_of_nonneg_right (by positivity))
  have ht : 0 ≤ y^40 := by positivity
  have ht' : |-(y^40)| = y^40 := by rw [abs_neg,abs_of_nonneg ht]
  have h0 := empty_rect hn hx hy hN hp le_rfl ha (fun ρ h hc ↦ (hne ρ h).not_ge hc.2)
  have hs := RectangleIntegralHSplit
    (horiz_int hn hx hy hN hp le_rfl ha hab ht')
    (horiz_int hn hx hy hN hp ha hab le_rfl ht')
    (horiz_int hn hx hy hN hp le_rfl ha hab (abs_of_nonneg ht))
    (horiz_int hn hx hy hN hp ha hab le_rfl (abs_of_nonneg ht))
  simp only [ofReal_neg,neg_mul,← sub_eq_add_neg,mul_comm (↑(y^40:ℝ):ℂ) I] at hs
  rw [h0,zero_add] at hs
  exact hs

/-- No exceptional pole in the shifted region. This also applies to
characters for which the Page candidate is absent. -/
theorem clean_node (hn : threshold ≤ N) (hk : k ≠ 0)
    {X : ℝ} (hx : X = (node N k : ℝ)) (ey : y = Real.log X)
    (hp : p ∈ low N N) [NeZero p.1]
    (hfar : ∀ ρ : ℂ, Candidate N p ρ → ρ.re ≤ 1 - A81N11.width (100 * Real.log y)) :
    ‖∑' n : ℕ, p.2 (n : ZMod p.1) * Λ n * Smooth1 Article169.A81N11.bump (y^16)⁻¹ (n / X)‖ ≤
      0.05 * X / y^14 := by
  obtain ⟨hx3,hy,hN⟩ := node_facts hn hk hx ey
  have hy0 : 0 < y := by linarith
  have hi : 0 < 1/y := by positivity
  let w := A81N11.width (100 * Real.log y)
  have hl := (tower_facts hy).1
  have hp0 : 0 < Real.log y := by linarith
  have hw : 1/y ≤ w/2 := by
    unfold w A81N11.width
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hl1 : 1 ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le hy0]
      linarith [Real.exp_one_lt_d9]
    linarith only [Article169.A81N11.log_four hy,hl1,mul_le_mul_of_nonneg_right hl1 hp0.le]
  have ha : 1 - 2*w ≤ 1-w/2 := by linarith
  have hb : 1-w/2 ≤ 1+y⁻¹ := by rw [← one_div]; linarith
  have hs : ∀ ρ : ℂ, Candidate N p ρ → 1/y ≤ |1-w/2-ρ.re| := by
    intro ρ h
    have hu : ρ.re ≤ 1-w := hfar ρ h
    exact le_trans (by linarith only [hu,hw]) (le_abs_self _)
  have hr := empty_rect hn hx3 hy hN hp ha hb (by
    intro ρ h hc
    have he : ρ.re ≤ 1-w := hfar ρ h
    linarith only [he,hc.1,hi,hw])
  simpa only [add_zero] using node_scaled hn hk hx ey hp (R := 0) ha le_rfl hs (by
    rw [mul_zero]; exact hr)

/-- A real zero strictly to the right of a, with a ≥ 1-w. Only the signed
    residue identity is supplied by the caller. There is no separation
    condition at a, and no boundary derivative hypothesis. -/
theorem pole_node (hn : threshold ≤ N) (hk : k ≠ 0)
    {X β : ℝ} (hx : X = (node N k : ℝ)) (ey : y = Real.log X)
    (hp : p ∈ low N N) [NeZero p.1]
    (ha : 1 - A81N11.width (100 * Real.log y) ≤ a)
    (hβ : a < β) (hz : LFunction p.2 β = 0)
    (hrect : RectangleIntegral
        (SmoothedChiIntegrand p.2 Article169.A81N11.bump (y^16)⁻¹ X) ((a : ℂ) - I * (y^40 : ℝ))
        (((1 + y⁻¹ : ℝ) : ℂ) + I * (y^40 : ℝ)) =
      -(2 * π * I) * ((X:ℂ)^(β:ℂ) *
        mellin (fun u ↦ (Smooth1 Article169.A81N11.bump (y^16)⁻¹ u : ℂ)) β)) :
    ‖(∑' n : ℕ, p.2 (n : ZMod p.1) * Λ n * Smooth1 Article169.A81N11.bump (y^16)⁻¹ (n / X)) +
      (X:ℂ)^(β:ℂ) * mellin (fun u ↦ (Smooth1 Article169.A81N11.bump (y^16)⁻¹ u : ℂ)) β‖ ≤
      0.1 * X / y^14 := by
  obtain ⟨hx3,hy,hN⟩ := node_facts hn hk hx ey
  have hy0 : 0 < y := by linarith
  have hi : 0 < 1/y := by positivity
  have hw := (tower_facts hy).2.2.1
  have hc : Candidate N p β := by
    refine (near_zero hn hy hN hp hz (by rw [ofReal_im,abs_zero];positivity)).resolve_left ?_
    rw [ofReal_re]
    linarith
  have h1 := (A81N05.real_box hn hc.1 hc.2.1 hc.2.2).2.2
  rw [ofReal_re] at h1
  have hsep : ∀ ρ : ℂ, Candidate N p ρ → a < ρ.re := by
    intro ρ h
    rw [← (Page81.unique hn hc h).2, ofReal_re]
    exact hβ
  have hm := move_left hn hx3 hy hN hp (by linarith : 1 - 2 * A81N11.width (100 * Real.log y) ≤ a)
    (by linarith) hsep
  have hcost : 0.05 * X / y^14 ≤ 0.1 * X / y^14 := by
    have : 0 < X := by linarith
    gcongr
    norm_num
  refine le_trans ?_ hcost
  refine node_scaled hn hk hx ey hp le_rfl (by linarith) ?_ (hm.trans hrect)
  intro ρ h
  exact le_trans (by linarith only [hw,hsep ρ h,ha]) (neg_le_abs _)

private lemma far_residue {X β : ℝ} (hx : 3 < X) (ey : y = Real.log X) (hy : 10^38 ≤ y)
    (hl : 1/2 ≤ β) (hb : β ≤ 1 - A81N11.width (100 * Real.log y)) :
    ‖(X:ℂ)^(β:ℂ) * mellin (fun u ↦ (Smooth1 Article169.A81N11.bump (y^16)⁻¹ u : ℂ)) β‖ ≤
      0.05 * X / y^14 := by
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hβ : 0 < β := by linarith
  have hw := (tower_facts hy).2.2.1
  have hu : β ≤ 2 := by linarith [show 0 < 1/y by positivity]
  have he1 : (y^16)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
    linarith [le_self_pow₀ hy1 (by decide : 16 ≠ 0)])
  have hp : X^β ≤ X/(y^40)^2 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) hb).trans
    subst y
    exact Article169.A81N11.save hx hy
  have hd := Article169.A81N11.decay (s := (β:ℂ)) (by positivity) he1 hβ hu
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ,mul_inv,inv_inv] at hd
  have hi : (β^2)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  rw [norm_mul,norm_cpow_real hx0,ofReal_re]
  refine (mul_le_mul hp (hd.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi (by positivity)) (by norm_num))) (norm_nonneg _) (by positivity)).trans ?_
  have hh : y ≤ y^50 := le_self_pow₀ hy1 (by decide)
  field_simp
  linarith

/-- The only residue identity needed for an actual candidate is the one
    strictly inside the rectangle at 1-w. On or to the left of that line,
    the smaller shift w/2 and a direct Mellin estimate suffice. -/
theorem candidate_node (hn : threshold ≤ N) (hk : k ≠ 0)
    {X β : ℝ} (hx : X = (node N k : ℝ)) (ey : y = Real.log X)
    [NeZero p.1] (hc : Candidate N p β)
    (hrect : 1 - A81N11.width (100 * Real.log y) < β →
      RectangleIntegral (SmoothedChiIntegrand p.2 Article169.A81N11.bump (y^16)⁻¹ X)
        (((1 - A81N11.width (100 * Real.log y):ℝ):ℂ) - I * (y^40 : ℝ))
        (((1 + y⁻¹ : ℝ) : ℂ) + I * (y^40 : ℝ)) =
      -(2 * π * I) * ((X:ℂ)^(β:ℂ) *
        mellin (fun u ↦ (Smooth1 Article169.A81N11.bump (y^16)⁻¹ u : ℂ)) β)) :
    ‖(∑' n : ℕ, p.2 (n : ZMod p.1) * Λ n * Smooth1 Article169.A81N11.bump (y^16)⁻¹ (n / X)) +
      (X:ℂ)^(β:ℂ) * mellin (fun u ↦ (Smooth1 Article169.A81N11.bump (y^16)⁻¹ u : ℂ)) β‖ ≤
      0.1 * X / y^14 := by
  have hp := (Finset.mem_filter.mp hc.1).1
  rcases lt_or_ge (1 - A81N11.width (100 * Real.log y)) β with h|h
  · obtain ⟨_,hz⟩ := hc.2.1
    exact pole_node hn hk hx ey hp le_rfl h hz (hrect h)
  obtain ⟨hx3,hy,_⟩ := node_facts hn hk hx ey
  have hβ := (A81N05.real_box hn hc.1 hc.2.1 hc.2.2).2.1
  rw [ofReal_re] at hβ
  have hsum := clean_node hn hk hx ey hp (by
    intro ρ hr
    rw [← (Page81.unique hn hc hr).2, ofReal_re]
    exact h)
  refine (norm_add_le_of_le hsum (far_residue hx3 ey hy hβ.le h)).trans_eq ?_
  ring

open scoped Topology

/-- Inputs to the signed residue calculation. The zero is simple and lies
    strictly inside. No other zero occurs even on the closed boundary. -/
theorem residue_data (hn : threshold ≤ N) (hk : k ≠ 0)
    {X β : ℝ} (hx : X = (node N k : ℝ)) (ey : y = Real.log X)
    (hp : p ∈ low N N) [NeZero p.1]
    (ha : 1 - 2*A81N11.width (100 * Real.log y) ≤ a)
    (hβ : a < β) (hz : LFunction p.2 β = 0) :
    let D := Rectangle ((a:ℂ) - I * (y^40:ℝ)) (((1 + y⁻¹:ℝ):ℂ) + I * (y^40:ℝ))
    p.2 ≠ 1 ∧ 1/2 < β ∧ β < 1 ∧ analyticOrderNatAt (LFunction p.2) β = 1 ∧
    D ∈ 𝓝 (β:ℂ) ∧ (∀ s ∈ D, s ≠ (β:ℂ) → LFunction p.2 s ≠ 0) ∧
    HolomorphicOn (SmoothedChiIntegrand p.2 Article169.A81N11.bump (y^16)⁻¹ X)
      (D \ {(β:ℂ)}) := by
  intro D
  obtain ⟨hx3,hy,hN⟩ := node_facts hn hk hx ey
  have hy0 : 0 < y := by linarith
  have ht : 0 < y^40 := by positivity
  have hw := (tower_facts hy).2.2
  have hw0 : 0 < A81N11.width (100 * Real.log y) := (by positivity : 0 < 1/y).trans_le hw.1
  have hc : Candidate N p β := by
    refine (near_zero hn hy hN hp hz (by rw [ofReal_im,abs_zero]; positivity)).resolve_left ?_
    rw [ofReal_re]
    linarith
  obtain ⟨_,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  rw [ofReal_re] at hl hu
  have hb : β < 1 + y⁻¹ := hu.trans (lt_add_of_pos_right _ (by positivity))
  have he := hβ.trans hb
  have ht' : -(y^40) < y^40 := by linarith
  have inside : D ∈ 𝓝 (β:ℂ) := by
    unfold D
    rw [rectangle_mem_nhds_iff]
    simp only [Complex.mem_reProdIm,sub_re,ofReal_re,mul_re,I_re,ofReal_im,I_im,zero_mul,
      mul_zero,sub_zero,add_re,one_mul,sub_self,add_zero,sub_im,mul_im,add_im,zero_add,
      zero_sub,Set.uIoo_of_lt he,Set.uIoo_of_lt ht']
    exact ⟨⟨hβ,hb⟩,neg_lt_zero.mpr ht,ht⟩
  have mem : ∀ s ∈ D, a ≤ s.re ∧ |s.im| ≤ y^40 := by
    intro s hs
    simp only [D,Rectangle,Complex.mem_reProdIm,sub_re,ofReal_re,mul_re,I_re,ofReal_im,I_im,
      zero_mul,mul_zero,sub_zero,add_re,one_mul,sub_self,add_zero,sub_im,mul_im,add_im,zero_add,
      zero_sub,Set.uIcc_of_le he.le,Set.uIcc_of_le ht'.le] at hs
    exact ⟨hs.1.1,abs_le.mpr hs.2⟩
  have only : ∀ s ∈ D, s ≠ (β:ℂ) → LFunction p.2 s ≠ 0 := by
    intro s hs hne hzero
    obtain ⟨hs1,hs2⟩ := mem s hs
    rcases near_zero hn hy hN hp hzero (by linarith) with hh|hh
    · linarith
    · exact hne (Page81.unique hn hh hc).2
  refine ⟨chi_ne hp,hl,hu,A81N05.simple_box hn hc.1 hz hc.2.2,inside,only,?_⟩
  intro s hs
  refine (smoothing_diff hx3 hy hp ?_ (only s hs.1 hs.2)).differentiableWithinAt
  linarith [hw.2,(mem s hs.1).1]

#print axioms right_edge
#print axioms contour_bound
#print axioms scale_price
#print axioms scaled
#print axioms height_control
#print axioms near_zero
#print axioms edge
#print axioms node_scaled
#print axioms move_left
#print axioms clean_node
#print axioms pole_node
#print axioms candidate_node
#print axioms residue_data
end Article169.B81N11
