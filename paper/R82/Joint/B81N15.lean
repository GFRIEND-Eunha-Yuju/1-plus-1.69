import A81N11
import Region81
import Choice81

/-! Cauchy's formula in the actual rectangle convention of PsiChi.Contour.
The pole is strictly interior. At the pole the Lean quotient is totalized,
so all comparisons with the analytic extension are made on the border. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option Elab.async false
set_option maxRecDepth 32768
open scoped Classical Topology Real
namespace Article169.B81N15
open Complex Set Filter MeasureTheory LeanLab.PNTPort.PsiChi
open ArithmeticFunction (vonMangoldt)

variable {z w p : ℂ} {h g F : ℂ → ℂ} {a b T β X ε : ℝ}

theorem difference_zero (hp : Rectangle z w ∈ 𝓝 p)
    (hh : HolomorphicOn h (Rectangle z w)) :
    RectangleIntegral (fun s ↦ (h s - h p) / (s - p)) z w = 0 := by
  have hd : HolomorphicOn (dslope h p) (Rectangle z w) :=
    (Complex.differentiableOn_dslope hp).mpr hh
  refine (RectangleIntegral_congr (g := dslope h p) ?_).trans
    (hd.vanishesOnRectangle subset_rfl)
  intro s hs
  have hn : s ≠ p := fun he ↦ not_mem_rectangleBorder_of_rectangle_mem_nhds hp (he ▸ hs)
  rw [dslope_of_ne _ hn, slope_def_field]

theorem cauchy_normalized (hr : z.re ≤ w.re) (hi : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (hh : HolomorphicOn h (Rectangle z w)) :
    RectangleIntegral' (fun s ↦ h s / (s - p)) z w = h p := by
  refine ResidueTheoremOnRectangleWithSimplePole (g := dslope h p) hr hi hp
    ((Complex.differentiableOn_dslope hp).mpr hh) ?_
  intro s hs
  have hn : s ≠ p := hs.2
  rw [Pi.sub_apply,dslope_of_ne _ hn,slope_def_field,sub_div]

theorem unnormalize {c : ℂ} (e : RectangleIntegral' g z w = c) :
    RectangleIntegral g z w = 2 * π * I * c := by
  rw [← e, RectangleIntegral', smul_eq_mul]
  field_simp

theorem cauchy (hr : z.re ≤ w.re) (hi : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (hh : HolomorphicOn h (Rectangle z w)) :
    RectangleIntegral (fun s ↦ h s / (s - p)) z w = 2 * π * I * h p :=
  unnormalize (cauchy_normalized hr hi hp hh)

/-- Cauchy's formula for a holomorphic numerator divided by a function
with a single simple zero. No assumption of a globally analytic quotient. -/
theorem quotient (hr : z.re ≤ w.re) (hi : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (hh : HolomorphicOn h (Rectangle z w))
    (hF : HolomorphicOn F (Rectangle z w)) (hz : F p = 0) (hd : deriv F p ≠ 0)
    (hn : ∀ s ∈ Rectangle z w, s ≠ p → F s ≠ 0) :
    RectangleIntegral' (fun s ↦ h s / F s) z w = h p / deriv F p := by
  have hD : HolomorphicOn (dslope F p) (Rectangle z w) :=
    (Complex.differentiableOn_dslope hp).mpr hF
  have hnD : ∀ s ∈ Rectangle z w, dslope F p s ≠ 0 := by
    intro s hs
    by_cases e : s = p
    · rwa [e,dslope_same]
    rw [dslope_of_ne _ e,slope_def_field,hz,sub_zero]
    exact div_ne_zero (hn s hs e) (sub_ne_zero.mpr e)
  have hq : HolomorphicOn (fun s ↦ h s / dslope F p s) (Rectangle z w) := hh.div hD hnD
  have hc := cauchy_normalized hr hi hp hq
  rw [dslope_same] at hc
  refine (RectangleIntegral'_congr ?_).trans hc
  intro s hs
  have e : s ≠ p := fun he ↦ not_mem_rectangleBorder_of_rectangle_mem_nhds hp (he ▸ hs)
  change h s / F s = h s / dslope F p s / (s-p)
  rw [dslope_of_ne _ e,slope_def_field,hz,sub_zero,div_div_eq_mul_div]
  have : s - p ≠ 0 := sub_ne_zero.mpr e
  field_simp

theorem inside (ha : a < β) (hb : β < b) (hT : 0 < T) :
    Rectangle ((a : ℂ) - I * T) ((b : ℂ) + I * T) ∈ 𝓝 (β:ℂ) := by
  rw [rectangle_mem_nhds_iff,mem_reProdIm]
  simp only [sub_re,ofReal_re,mul_re,I_re,ofReal_im,I_im,zero_mul,mul_zero,sub_zero,
    add_re,one_mul,sub_self,add_zero,sub_im,mul_im,add_im,zero_add,zero_sub]
  rw [uIoo_of_le (ha.trans hb).le,uIoo_of_le (by linarith : -T ≤ T)]
  exact ⟨⟨ha,hb⟩,by exact ⟨by linarith,hT⟩⟩

theorem contour_difference (ha : a < β) (hb : β < b) (hT : 0 < T)
    (hh : AnalyticOnNhd ℂ h (Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T))) :
    RectangleIntegral (fun s ↦ (h s - h β) / (s - β)) ((a:ℂ) - I*T) ((b:ℂ) + I*T) = 0 :=
  difference_zero (inside ha hb hT) hh.differentiableOn

theorem contour_cauchy (ha : a < β) (hb : β < b) (hT : 0 < T)
    (hh : AnalyticOnNhd ℂ h (Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T))) :
    RectangleIntegral (fun s ↦ h s / (s - β)) ((a:ℂ) - I*T) ((b:ℂ) + I*T) =
      2 * π * I * h β :=
  cauchy (by simpa using (ha.trans hb).le) (by simpa using (show -T ≤ T by linarith))
    (inside ha hb hT) hh.differentiableOn

/-- Solve the positively oriented four-side identity for the right edge. -/
theorem right_edge {c : ℂ}
    (e : RectangleIntegral g ((a:ℂ) - I*T) ((b:ℂ) + I*T) = c) :
    VIntegral g b (-T) T =
      VIntegral g a (-T) T - HIntegral g a b (-T) + HIntegral g a b T + c := by
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul,
    mul_zero, sub_zero, add_re, one_mul, sub_self, add_zero, sub_im, mul_im, add_im, zero_add,
    zero_sub] at e
  linear_combination e

theorem shift {c : ℂ}
    (e : RectangleIntegral g ((a:ℂ) - I*T) ((b:ℂ) + I*T) = c)
    (hint : Integrable fun t : ℝ ↦ g ((b:ℂ) + t*I)) :
    VerticalIntegral g b =
      I • (∫ t in Iic (-T), g (b + t * I)) + VIntegral g a (-T) T -
        HIntegral g a b (-T) + HIntegral g a b T + I • (∫ t in Ici T, g (b + t * I)) + c := by
  rw [verticalIntegral_split_three (-T) T hint,right_edge e]
  abel

#print axioms contour_difference
#print axioms contour_cauchy
#print axioms quotient
#print axioms shift

/-- Convert the simplicity conclusion used in A81N05 into the two
local facts needed by the quotient integral. -/
theorem simple_zero (hF : AnalyticAt ℂ F p) (ho : analyticOrderNatAt F p = 1) :
    F p = 0 ∧ deriv F p ≠ 0 := by
  have ht : analyticOrderAt F p ≠ ⊤ := by
    intro he
    simp only [analyticOrderNatAt,he,ENat.toNat_top] at ho
    exact Nat.zero_ne_one ho
  obtain ⟨u,hu,hu0,he⟩ := (hF.analyticOrderNatAt_eq_iff ht).mp ho
  have hu' : F =ᶠ[𝓝 p] (fun s ↦ (s - p) * u s) := by
    filter_upwards [he] with s hs
    simpa only [pow_one,smul_eq_mul] using hs
  refine ⟨by simpa using hu'.eq_of_nhds,?_⟩
  have hd : HasDerivAt (fun s ↦ (s - p) * u s) (u p) p := by
    simpa using! (((hasDerivAt_id' p).sub_const p).mul hu.differentiableAt.hasDerivAt)
  rwa [hu'.deriv_eq,hd.deriv]

theorem negative_log_derivative (hr : z.re ≤ w.re) (hi : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (hh : HolomorphicOn h (Rectangle z w))
    (hF : AnalyticOnNhd ℂ F (Rectangle z w)) (ho : analyticOrderNatAt F p = 1)
    (hn : ∀ s ∈ Rectangle z w, s ≠ p → F s ≠ 0) :
    RectangleIntegral' (fun s ↦ -deriv F s / F s * h s) z w = -h p := by
  obtain ⟨hz,hd⟩ := simple_zero (hF p (mem_of_mem_nhds hp)) ho
  have hdF : HolomorphicOn (deriv F) (Rectangle z w) :=
    fun s hs ↦ (hF s hs).deriv.differentiableAt.differentiableWithinAt
  have hu : HolomorphicOn (fun s ↦ -deriv F s * h s) (Rectangle z w) := hdF.neg.mul hh
  simp only [div_mul_eq_mul_div]
  refine (quotient hr hi hp hu hF.differentiableOn hz hd hn).trans ?_
  field_simp

theorem left_le_re (hab : a ≤ b)
    (hs : p ∈ Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T)) : a ≤ p.re := by
  have hx := (mem_reProdIm.mp hs).1
  simp only [sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul, mul_zero, sub_zero,
    add_re, sub_self, add_zero, uIcc_of_le hab] at hx
  exact hx.1

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
open DirichletCharacter (LFunction)
open LeanLab.PNTPort.DirichletZF (fShift)

theorem original_order (hp : analyticOrderNatAt (fShift χ 0) (p-3/2) = 1) :
    analyticOrderNatAt (LFunction χ) p = 1 := by
  unfold fShift at hp
  rw [analyticOrderNatAt_fun_comp_add_right] at hp
  simpa using hp

/-- The sign here is negative since the Dirichlet series is -L'/L. -/
theorem chi_rectangle {W : ℝ → ℝ}
    (hχ : χ ≠ 1) (hd : ContDiff ℝ 1 W) (hw : ∀ x > 0, 0 ≤ W x)
    (hs : Function.support W ⊆ Icc (1 / 2) 2) (hm : ∫ x in Ioi 0, W x / x = 1)
    (hx : 0 < X) (hε : ε ∈ Ioo 0 1) (ha : 0 < a)
    (hl : a < β) (hr : β < b) (ht : 0 < T)
    (ho : analyticOrderNatAt (LFunction χ) (β:ℂ) = 1)
    (hn : ∀ s ∈ Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T), s ≠ β → LFunction χ s ≠ 0) :
    RectangleIntegral' (SmoothedChiIntegrand χ W ε X) ((a:ℂ) - I*T) ((b:ℂ) + I*T) =
      -(mellin (fun x ↦ (Smooth1 W ε x : ℂ)) β * (X:ℂ) ^ (β:ℂ)) := by
  let H := fun s : ℂ ↦ mellin (fun x ↦ (Smooth1 W ε x : ℂ)) s * (X:ℂ)^s
  have hf : HolomorphicOn H (Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T)) := by
    intro s hs'
    have hM := Smooth1MellinDifferentiable hd hs hε hw hm
      (ha.trans_le (left_le_re (hl.trans hr).le hs'))
    have hX : DifferentiableAt ℂ (fun z : ℂ ↦ (X:ℂ)^z) s :=
      DifferentiableAt.const_cpow differentiableAt_id (Or.inl (by exact_mod_cast hx.ne'))
    exact (hM.mul hX).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ (LFunction χ) (Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T)) :=
    fun s _ ↦ (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have hc := negative_log_derivative (by simpa using (hl.trans hr).le)
    (by simpa using (show -T ≤ T by linarith)) (inside hl hr ht) hf hL ho hn
  refine (RectangleIntegral'_congr ?_).trans hc
  intro s _
  exact mul_assoc (-deriv (LFunction χ) s / LFunction χ s)
    (mellin (fun x ↦ (Smooth1 W ε x : ℂ)) s) ((X:ℂ)^s)

#print axioms simple_zero
#print axioms negative_log_derivative
#print axioms original_order
#print axioms chi_rectangle


open private Article169.A81N11.bump Article169.A81N11.bump_smooth Article169.A81N11.bump_nn
  Article169.A81N11.supp Article169.A81N11.bump_mass Article169.A81N11.decay
  Article169.A81N11.width_small from A81N11

local notation "W" => Article169.A81N11.bump
local notation "Λ" => vonMangoldt
open Real
open scoped LSeries.notation
variable {σ₁ M M₀ : ℝ}

/-- The boundary estimate from PsiChi.Contour, now retaining the exact
rectangle contribution. The proof uses its side estimates, with the explicit
Mellin constant of A81N11. No interior nonvanishing hypothesis is needed. -/
theorem boundary_bound (hχ : χ ≠ 1) (hX : 3 < X) (εpos : 0 < ε) (ε1 : ε < 1)
    (hσ₁ : 1 / 2 ≤ σ₁) (hσ₁1 : σ₁ < 1) (hT : 1 ≤ T) (hM₀0 : 0 ≤ M₀) (hM0 : 0 ≤ M)
    (hM₀ : ∀ t : ℝ, ‖deriv (LFunction χ) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I) /
        LFunction χ (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I)‖ ≤ M₀)
    (hleft : ∀ t : ℝ, |t| ≤ T → ‖deriv (LFunction χ) ((σ₁ : ℂ) + t * I) /
        LFunction χ ((σ₁ : ℂ) + t * I)‖ ≤ M)
    (hhor : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ 1 + (Real.log X)⁻¹ →
        ‖deriv (LFunction χ) ((σ : ℂ) + T * I) /
          LFunction χ ((σ : ℂ) + T * I)‖ ≤ M ∧
        ‖deriv (LFunction χ) ((σ : ℂ) + (-T) * I) /
          LFunction χ ((σ : ℂ) + (-T) * I)‖ ≤ M) :
    ‖(∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 W ε (n / X)) -
      RectangleIntegral' (SmoothedChiIntegrand χ W ε X)
        ((σ₁:ℂ) - I*T) (((1+(Real.log X)⁻¹:ℝ):ℂ) + I*T)‖ ≤
        (1800:ℝ) / (2 * π * ε) * (2 * Real.exp 1 * M₀ * X / T + 4 * π * M * X ^ σ₁ +
          3 * Real.exp 1 * M * X / T ^ 2) := by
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
  set f := SmoothedChiIntegrand χ W ε X with hf
  have hT0 : 0 < T := by linarith
  -- the Mellin bound in the form used below
  have hMel : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖mellin (fun x ↦ (Smooth1 W ε x : ℂ)) s‖ ≤ (1800:ℝ) * (ε * ‖s‖ ^ 2)⁻¹ :=
    fun s h1 h2 ↦ Article169.A81N11.decay εpos ε1 (by linarith) h2
  have re_line : ∀ σ t : ℝ, ((σ : ℂ) + t * I).re = σ := by intro σ t; simp
  -- pointwise bound on the line σ₀
  have hline : ∀ t : ℝ, ‖f ((σ₀ : ℂ) + t * I)‖ ≤
      M₀ * (1800:ℝ) * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X) := by
    intro t
    have h := integrand_norm_le χ hX0 (hMel _ (by rw [re_line]; linarith) (by rw [re_line]; linarith))
      (hM₀ t)
    rw [re_line, hXσ₀] at h
    calc _ ≤ _ := h
      _ = _ := by rw [mul_inv]; ring
  have hLne : ∀ t : ℝ, LFunction χ ((σ₀ : ℂ) + t * I) ≠ 0 := fun t ↦
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [re_line]; linarith)
  have hcont : Continuous fun t : ℝ ↦ f ((σ₀ : ℂ) + t * I) := by
    rw [continuous_iff_continuousAt]; intro t
    have hd := integrand_differentiableAt hχ Article169.A81N11.bump_smooth Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass
      hX0 εpos ε1 (s := (σ₀ : ℂ) + t * I) (by rw [re_line]; linarith) (hLne t)
    exact ContinuousAt.comp (g := f) hd.continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ (σ₀ : ℂ) + t * I) t)
  have hint : Integrable fun t : ℝ ↦ f ((σ₀ : ℂ) + t * I) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul
      (M₀ * (1800:ℝ) * ε⁻¹ * 4 * (Real.exp 1 * X))) hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    refine (hline t).trans ?_
    have h4 := inv_normSq_le_one_add σ₀ t (by linarith)
    have hk : 0 ≤ M₀ * (1800:ℝ) * ε⁻¹ := by positivity
    have hk2 : 0 ≤ Real.exp 1 * X := by positivity
    calc M₀ * (1800:ℝ) * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
        ≤ M₀ * (1800:ℝ) * ε⁻¹ * (4 * (1 + t ^ 2)⁻¹) * (Real.exp 1 * X) := by gcongr
      _ = _ := by ring
  have hσ₁σ₀ : σ₁ ≤ σ₀ := by linarith
  have hX1 : 1 ≤ X := by linarith

  have hV : VerticalIntegral f σ₀ -
      RectangleIntegral f ((σ₁:ℂ) - I*T) ((σ₀:ℂ) + I*T) =
      I • (∫ t in Iic (-T), f (σ₀ + t * I)) + VIntegral f σ₁ (-T) T -
        HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T + I • ∫ t in Ici T, f (σ₀ + t * I) :=
    sub_eq_iff_eq_add.mpr (shift rfl hint)
  -- the tails
  set K := M₀ * (1800:ℝ) * ε⁻¹ * (Real.exp 1 * X) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ t : ℝ, 0 < t → ‖f ((σ₀ : ℂ) + t * I)‖ ≤ K * t ^ (-2 : ℝ) ∧
      ‖f ((σ₀ : ℂ) + (-t) * I)‖ ≤ K * t ^ (-2 : ℝ) := by
    intro t ht
    have e : t ^ (-2 : ℝ) = 1 / t ^ 2 := by
      rw [Real.rpow_neg ht.le, one_div]; norm_cast
    have hk : 0 ≤ M₀ * (1800:ℝ) * ε⁻¹ := by positivity
    have hk2 : 0 ≤ Real.exp 1 * X := by positivity
    constructor
    · refine (hline t).trans ?_
      have := inv_normSq_le_t σ₀ t ht.ne'
      rw [e, hK]
      calc M₀ * (1800:ℝ) * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
          ≤ M₀ * (1800:ℝ) * ε⁻¹ * (1 / t ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
    · have h1 := hline (-t)
      push_cast at h1
      refine h1.trans ?_
      have := inv_normSq_le_t σ₀ (-t) (by linarith)
      push_cast at this
      rw [e, hK]
      calc M₀ * (1800:ℝ) * ε⁻¹ * (‖(σ₀ : ℂ) + -(t : ℂ) * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
          ≤ M₀ * (1800:ℝ) * ε⁻¹ * (1 / (-t) ^ 2) * (Real.exp 1 * X) := by gcongr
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
  set KL := M * (1800:ℝ) * ε⁻¹ * 4 * X ^ σ₁ with hKL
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
      have hk : 0 ≤ M * (1800:ℝ) * ε⁻¹ := by positivity
      have hXs : 0 ≤ X ^ σ₁ := by positivity
      rw [hKL, mul_inv]
      calc M * ((1800:ℝ) * (ε⁻¹ * (‖(σ₁ : ℂ) + t * I‖ ^ 2)⁻¹)) * X ^ σ₁
          = M * (1800:ℝ) * ε⁻¹ * (‖(σ₁ : ℂ) + t * I‖ ^ 2)⁻¹ * X ^ σ₁ := by ring
        _ ≤ M * (1800:ℝ) * ε⁻¹ * (4 * (1 + t ^ 2)⁻¹) * X ^ σ₁ := by gcongr
        _ = _ := by ring
    have hii : IntervalIntegrable (fun t : ℝ ↦ KL * (1 + t ^ 2)⁻¹) volume (-T) T :=
      (integrable_inv_one_add_sq.const_mul KL).intervalIntegrable
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) hb hii).trans ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_univ_inv_one_add_sq,
      ← integral_const_mul]
    exact setIntegral_le_integral (integrable_inv_one_add_sq.const_mul KL)
      (Eventually.of_forall fun t ↦ by positivity)
  -- the horizontal edges
  set KH := M * (1800:ℝ) * ε⁻¹ * (T ^ 2)⁻¹ * (Real.exp 1 * X) with hKH
  have hhor' : ∀ y : ℝ, (y = T ∨ y = -T) → ‖HIntegral f σ₁ σ₀ y‖ ≤ KH * (3 / 2) := by
    intro y hy
    simp only [HIntegral]
    have hb : ∀ x ∈ Set.uIoc σ₁ σ₀, ‖f ((x : ℂ) + y * I)‖ ≤ KH := by
      intro x hx
      rw [Set.uIoc_of_le hσ₁σ₀] at hx
      have hM' : ‖deriv (LFunction χ) ((x : ℂ) + y * I) /
          LFunction χ ((x : ℂ) + y * I)‖ ≤ M := by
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
      have hk : 0 ≤ M * (1800:ℝ) * ε⁻¹ := by positivity
      rw [hKH, mul_inv]
      calc M * ((1800:ℝ) * (ε⁻¹ * (‖(x : ℂ) + y * I‖ ^ 2)⁻¹)) * X ^ x
          = M * (1800:ℝ) * ε⁻¹ * (‖(x : ℂ) + y * I‖ ^ 2)⁻¹ * X ^ x := by ring
        _ ≤ M * (1800:ℝ) * ε⁻¹ * (1 / T ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    have hKH0 : 0 ≤ KH := by positivity
    have : |σ₀ - σ₁| ≤ 3 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact mul_le_mul_of_nonneg_left this hKH0
  -- assembly
  have hS := smoothedChebyshevChi_eq χ Article169.A81N11.bump_smooth Article169.A81N11.bump_nn Article169.A81N11.supp Article169.A81N11.bump_mass hX
    εpos ε1
  rw [← hS]
  rw [VerticalIntegral',RectangleIntegral',← smul_sub,norm_smul,hV]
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
        field_simp
        ring

#print axioms boundary_bound

/-! The common height and horizontal scale of the low primitive packet. -/
open A80N05 (Pair low)
open A81N05 (Root cutoff)
open Page81 (Candidate)
open A81N11 (width)
open A78N12 (node)
variable {N k : ℕ} {r u : Pair} {y : ℝ}

theorem log_lower (hy : 10^38 ≤ y) : 38 ≤ Real.log y := by
  have ht := Page81.log_tower 38
  rw [Nat.cast_pow,Nat.cast_ofNat] at ht
  exact (show (38:ℝ) ≤ Real.log ((10:ℝ)^38) by norm_num at ht ⊢;exact ht).trans
    (Real.log_le_log (by norm_num) hy)

theorem height_bound (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hN : 0.99999 * Real.log N ≤ y) :
    Region81.height N (y^40) ≤ 100 * Real.log y := by
  have hY : 0 < y := by linarith only [hy]
  have hY' := log_lower hy
  have hl : 0 < Real.log N := by linarith only [Grid80.tall hn]
  have h3 := Real.log_le_log hl (show Real.log N ≤ 2*y by linarith only [hN,hY])
  rw [Real.log_mul (by norm_num) hY.ne'] at h3
  have hC : Real.log (cutoff N) ≤ 15 * Real.log y := by
    rw [A81N05.cutoff,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    norm_num
    linarith only [h3,hY',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have hQ : 0 < cutoff N := zero_lt_one.trans_le (A81N05.cutoff_ge hn)
  have hT := one_le_pow₀ (by linarith only [hy] : 1 ≤ y) (n:=40)
  apply max_le
  · rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith only [hC,hY',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 18)]
  · have hh := Real.log_le_log (by positivity : 0 < y^40 + 3)
      (show y^40 + 3 ≤ 4 * y^40 by linarith only [hT])
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hQ.ne']
    norm_num at hh
    linarith only [hC,hY',hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

/-- Even moving the left edge three widths inwards leaves the whole
closed rectangle strictly in the strip in Region81. -/
theorem triple_width (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hN : 0.99999 * Real.log N ≤ y) :
    3 * width (100 * Real.log y) < Region81.width N (y^40) := by
  have hL := log_lower hy
  have hℓ : 0 < Real.log y := by linarith
  have ht : 0 < Region81.height N (y^40) := (Region81.positive hn).trans_le (le_max_left _ _)
  rw [width,Region81.width]
  field_simp
  linarith only [height_bound hn hy hN,hℓ]

theorem node_width (hn : threshold ≤ N) (hk : k ≠ 0) :
    3 * width (100 * Real.log (Real.log (node N k))) <
      Region81.width N (Real.log (node N k)^40) :=
  triple_width hn (Small80.at_node hn hk).2.1 (A80N05.node_log hn hk)

theorem in_strip (hn : threshold ≤ N) (hr : r ∈ low N N) [NeZero r.1]
    (hT : 0 < T) (hab : a ≤ b) (hw : 1 - Region81.width N T < a)
    (hs : p ∈ Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T))
    (hz : LFunction r.2 p = 0) : Candidate N r p := by
  have hi := (mem_reProdIm.mp hs).2
  simp only [sub_im,ofReal_im,mul_im,I_re,I_im,ofReal_re,zero_mul,zero_add,one_mul,
    zero_sub,add_im,uIcc_of_le (by linarith : -T ≤ T)] at hi
  exact Region81.strip hn hr ⟨inferInstance,hz⟩ (abs_le.mpr hi)
    (hw.trans_le (left_le_re hab hs))

/-- No zero conditions remain to check once the pair and the interior
candidate have been identified by the first wave. -/
theorem candidate_rectangle (hn : threshold ≤ N) [NeZero r.1] (hc : Candidate N r z)
    (hx : 0 < X) (hε : ε ∈ Ioo 0 1) (hT : 0 < T) (ha : 0 < a)
    (hw : 1 - Region81.width N T < a) (hl : a < z.re) (hb : 1 ≤ b) :
    RectangleIntegral' (SmoothedChiIntegrand r.2 W ε X) ((a:ℂ) - I*T) ((b:ℂ) + I*T) =
      -(mellin (fun x ↦ (Smooth1 W ε x : ℂ)) z * (X:ℂ) ^ z) := by
  have hr := (Finset.mem_filter.mp hc.1).1
  have hχ := Page81.principal_excluded (Finset.mem_filter.mp hr).1
  obtain ⟨hi,_,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  have ez : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hi]
  have hz : LFunction r.2 z = 0 := by obtain ⟨_,he⟩ := hc.2.1;exact he
  have ho := A81N05.simple_box hn hc.1 hz hc.2.2
  have hne : ∀ s ∈ Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T), s ≠ (z.re:ℂ) → LFunction r.2 s ≠ 0 := by
    intro s hs e hs0
    have ht := in_strip hn hr hT ((hl.trans hu).le.trans hb) hw hs hs0
    exact e ((Page81.unique hn ht hc).2.trans ez.symm)
  have res := chi_rectangle hχ Article169.A81N11.bump_smooth Article169.A81N11.bump_nn
    Article169.A81N11.supp Article169.A81N11.bump_mass hx hε ha hl (hu.trans_le hb) hT
    (by rwa [ez]) hne
  rwa [ez] at res

theorem empty_rectangle (hn : threshold ≤ N) (hr : r ∈ low N N) [NeZero r.1]
    (hx : 0 < X) (hε : ε ∈ Ioo 0 1) (hT : 0 < T) (ha : 0 < a)
    (hw : 1 - Region81.width N T < a) (hab : a ≤ b)
    (hf : ∀ s, Candidate N r s → s.re < a) :
    RectangleIntegral' (SmoothedChiIntegrand r.2 W ε X) ((a:ℂ) - I*T) ((b:ℂ) + I*T) = 0 := by
  have hχ := Page81.principal_excluded (Finset.mem_filter.mp hr).1
  have hd : HolomorphicOn (SmoothedChiIntegrand r.2 W ε X) (Rectangle ((a:ℂ) - I*T) ((b:ℂ) + I*T)) := by
    intro s hs
    have hleft := left_le_re hab hs
    have hne : LFunction r.2 s ≠ 0 := fun he ↦ (hf s (in_strip hn hr hT hab hw hs he)).not_ge hleft
    exact (integrand_differentiableAt hχ Article169.A81N11.bump_smooth Article169.A81N11.bump_nn
      Article169.A81N11.supp Article169.A81N11.bump_mass hx hε.1 hε.2
      (ha.trans_le hleft) hne).differentiableWithinAt
  rw [RectangleIntegral',hd.vanishesOnRectangle subset_rfl,smul_zero]

#print axioms node_width
#print axioms candidate_rectangle
#print axioms empty_rectangle

open private Article169.A81N11.rho_err Article169.A81N11.save from A81N11

/-- Applying the mass estimate at εβ cancels the division by β. -/
theorem mellin_error (hε : 0 < ε) (hε' : ε ≤ 1/2) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ‖mellin (fun x ↦ (Smooth1 W ε x : ℂ)) β - (β:ℂ)⁻¹‖ ≤ 2*ε := by
  have hp : 0 < ε * β := mul_pos hε hβ
  have hs := Article169.A81N11.rho_err hp ((mul_le_of_le_one_right hε.le hβ').trans hε')
  rw [MellinOfSmooth1a Article169.A81N11.bump_smooth Article169.A81N11.supp hp
    (by simp),inv_one,one_mul,mul_one,ofReal_mul] at hs
  rw [MellinOfSmooth1a Article169.A81N11.bump_smooth Article169.A81N11.supp hε
    (by simpa using hβ),← mul_sub_one, norm_mul, norm_inv, norm_real,Real.norm_eq_abs,abs_of_pos hβ]
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ β⁻¹)).trans_eq (by field_simp)

theorem residue_error (hX : 1 ≤ X) (hε : 0 < ε) (hε' : ε ≤ 1/2) (hβ : 0 < β) (hβ' : β ≤ 1) :
    ‖mellin (fun x ↦ (Smooth1 W ε x : ℂ)) β * (X:ℂ) ^ (β:ℂ) -
      ((X ^ β / β : ℝ) : ℂ)‖ ≤ 2*ε*X := by
  have hx := zero_le_one.trans hX
  rw [ofReal_div,ofReal_cpow hx,div_eq_mul_inv,mul_comm _ ((β:ℂ)⁻¹),← sub_mul,
    norm_mul,norm_cpow_real (zero_lt_one.trans_le hX),ofReal_re]
  exact mul_le_mul (mellin_error hε hε' hβ hβ') ((Real.rpow_le_rpow_of_exponent_le hX hβ').trans_eq
    (Real.rpow_one _)) (by positivity) (by positivity)

/-- The contribution required from this primitive character. -/
def main (N : ℕ) (r : Pair) (X : ℝ) : ℂ :=
  if h : ∃ z, Candidate N r z then ((X ^ h.choose.re / h.choose.re : ℝ) : ℂ) else 0

theorem main_eq (hn : threshold ≤ N) (hc : Candidate N r z) :
    main N r X = ((X ^ z.re / z.re : ℝ) : ℂ) := by
  have hh : ∃ s, Candidate N r s := ⟨z,hc⟩
  rw [main,dite_eq_left hh,(Page81.unique hn hh.choose_spec hc).2]

/-- A single vertical line works for all the low primitive characters.
Moving from one to two widths costs nothing in the smoothing estimate. -/
theorem choose_left (hn : threshold ≤ N) {d : ℝ} (_hd : 0 < d) :
    ∃ a : ℝ, (a = 1 - d ∨ a = 1 - 2*d) ∧
      ∀ r z, Candidate N r z → d/2 ≤ |a - z.re| := by
  by_cases h : ∀ r z, Candidate N r z → d/2 ≤ |1 - d - z.re|
  · exact ⟨1-d,Or.inl rfl,h⟩
  push Not at h
  obtain ⟨r,z,hc,ht⟩ := h
  refine ⟨1-2*d,Or.inr rfl,?_⟩
  intro r' z' hc'
  rw [(Page81.unique hn hc' hc).2]
  exact le_trans (by linarith only [(abs_lt.mp ht).2] : d/2 ≤ -(1 - 2*d - z.re))
    (neg_le_abs _)

theorem eps_range (hy : 10^38 ≤ y) :
    0 < (y^16)⁻¹ ∧ (y^16)⁻¹ ≤ 1/2 ∧ 1 ≤ y^40 := by
  have hy1 : 1 ≤ y := by linarith
  refine ⟨by positivity,?_,one_le_pow₀ hy1⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((show 2 ≤ y by linarith).trans (le_self_pow₀ hy1 (by decide)))

/-- Exact rectangle correction, including the case of a Page candidate
strictly to the left of the path. The distance condition only excludes
the candidate lying on that path. -/
theorem rectangle_error (hn : threshold ≤ N) (hr : r ∈ low N N) [NeZero r.1]
    (hx : 3 < X) (hy : 10^38 ≤ Real.log X) (hN : 0.99999 * Real.log N ≤ Real.log X)
    (ha : 1 - 3 * width (100 * Real.log (Real.log X)) ≤ a)
    (hb : a ≤ 1 - width (100 * Real.log (Real.log X)))
    (hne : ∀ z, Candidate N r z → a ≠ z.re) :
    ‖RectangleIntegral' (SmoothedChiIntegrand r.2 W ((Real.log X^16)⁻¹) X)
      ((a:ℂ) - I * (Real.log X^40:ℝ)) (((1+(Real.log X)⁻¹:ℝ):ℂ) + I * (Real.log X^40:ℝ)) +
       main N r X‖ ≤ 2 * (Real.log X^16)⁻¹ * X := by
  let y := Real.log X
  let ε := (y^16)⁻¹
  let T := y^40
  let b := 1 + y⁻¹
  have hx0 : 0 < X := by linarith
  have hy0 : 0 < y := by unfold y;linarith
  have hb1 : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  obtain ⟨he,he',ht⟩ := eps_range hy
  have hε : ε ∈ Ioo 0 1 := ⟨he,by exact he'.trans_lt (by norm_num)⟩
  have hT : 0 < T := zero_lt_one.trans_le ht
  have hL : 1 ≤ 100 * Real.log (Real.log X) := by linarith only [log_lower hy]
  obtain ⟨hw,hw'⟩ := Article169.A81N11.width_small hL
  have ha' : 0 < a := by linarith only [ha,hw']
  have hab : a ≤ b := by linarith only [hb,hw,hb1]
  have ht' : 1 - Region81.width N T < a :=
    (sub_lt_sub_left (triple_width hn hy hN) _).trans_le ha
  by_cases h : ∃ z, Candidate N r z ∧ a < z.re
  · obtain ⟨z,hz,hg⟩ := h
    obtain ⟨hi,hl,hu⟩ := A81N05.real_box hn hz.1 hz.2.1 hz.2.2
    have ez : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hi]
    have e := residue_error (show 1 ≤ X by linarith) he he' (by linarith : 0 < z.re) hu.le
    rw [ez] at e
    rw [candidate_rectangle hn hz hx0 hε hT ha' ht' hg hb1,main_eq hn hz,
      neg_add_eq_sub,norm_sub_rev]
    exact e
  have hf : ∀ z, Candidate N r z → z.re < a := fun z hz ↦
    lt_of_le_of_ne (le_of_not_gt fun hh ↦ h ⟨z,hz,hh⟩) (hne z hz).symm
  rw [empty_rectangle hn hr hx0 hε hT ha' ht' hab hf,zero_add]
  by_cases hc : ∃ z, Candidate N r z
  · obtain ⟨z,hz⟩ := hc
    obtain ⟨_,hl,hu⟩ := A81N05.real_box hn hz.1 hz.2.1 hz.2.2
    have hz0 : 0 < z.re := by linarith
    rw [main_eq hn hz,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hpow := (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
      ((hf _ hz).le.trans hb)).trans (Article169.A81N11.save hx hy)
    have h1 : 1 ≤ Real.log X := by linarith only [hy]
    have h2 : 0 < Real.log X := zero_lt_one.trans_le h1
    calc
      _ ≤ (X / (Real.log X^40)^2) / (1/2) := div_le_div₀ (by positivity) hpow (by norm_num) hl.le
      _ = 2 * (Real.log X^80)⁻¹ * X := by rw [← pow_mul];norm_num;field_simp
      _ ≤ _ := by
        have hu' := pow_le_pow_right₀ h1 (by decide : 16 ≤ 80)
        gcongr
  rw [main,dite_eq_right hc,norm_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) he.le) hx0.le

#print axioms mellin_error
#print axioms choose_left
#print axioms rectangle_error
theorem height_plus (hn : threshold ≤ N) (hy : 10^38 ≤ y) (hN : 0.99999 * Real.log N ≤ y) :
    Region81.height N (y^40+1) ≤ 100 * Real.log y := by
  have hY : 0 < y := by linarith only [hy]
  have hY' := log_lower hy
  have hl : 0 < Real.log N := by linarith only [Grid80.tall hn]
  have h3 := Real.log_le_log hl (show Real.log N ≤ 2*y by linarith only [hN,hY])
  rw [Real.log_mul (by norm_num) hY.ne'] at h3
  have hC : Real.log (cutoff N) ≤ 15 * Real.log y := by
    rw [A81N05.cutoff,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    norm_num
    linarith only [h3,hY',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have hQ : 0 < cutoff N := zero_lt_one.trans_le (A81N05.cutoff_ge hn)
  have hT := one_le_pow₀ (by linarith only [hy] : 1 ≤ y) (n:=40)
  apply max_le
  · rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith only [hC,hY',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 18)]
  · have hh := Real.log_le_log (by positivity : 0 < y^40 + 1 + 3)
      (show y^40 + 1 + 3 ≤ 5 * y^40 by linarith only [hT])
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hQ.ne']
    norm_num at hh
    linarith only [hC,hY',hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]


open LeanLab.PNTPort.DirichletZF
open A81N05 (Z_le K0_le)

theorem right_bound (χ : DirichletCharacter ℂ q) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    ‖deriv (LFunction χ) (((1+v:ℝ):ℂ) + t*I) / LFunction χ (((1+v:ℝ):ℂ) + t*I)‖ ≤
      1/v + 6 := by
  let s := ((1+v:ℝ):ℂ) + t*I
  have he : s.re = 1+v := by simp [s]
  have hs : 1 < s.re := by rw [he];linarith
  have ht := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hl := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (show 1 < ((1+v:ℝ):ℂ).re by simpa)
  refine le_trans ?_ (A81N05.pole hv)
  rw [← norm_neg,← neg_div,← LSeries_chi_vonMangoldt_eq χ hs,LSeries,LSeries,Complex.re_tsum hl]
  refine (norm_tsum_le_tsum_norm ht.norm).trans (Summable.tsum_le_tsum ?_ ht.norm
    (Complex.reCLM.summable hl))
  intro n
  change ‖LSeries.term (↗χ * ↗Λ) s n‖ ≤ (LSeries.term ↗Λ ((1+v:ℝ):ℂ) n).re
  rcases n with _ | n
  · simp
  have hp : 0 < (↑(n+1:ℕ):ℝ) := by positivity
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),LSeries.term_of_ne_zero (Nat.succ_ne_zero n),
    norm_div,Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n),he,
    ← Complex.ofReal_natCast,← Complex.ofReal_cpow hp.le,← Complex.ofReal_div,Complex.ofReal_re]
  exact div_le_div_of_nonneg_right (norm_chi_vonMangoldt_le χ _) (by positivity)

variable {σ t : ℝ}

/-- The distance to every local zero comes from the global strip,
except for the one possible Page candidate, separated by the line choice. -/
theorem side_bound (hn : threshold ≤ N) (hr : r ∈ low N N) [NeZero r.1]
    (hy : 10^38 ≤ y) (hN : 0.99999 * Real.log N ≤ y)
    (ht : |t| ≤ y^40)
    (hs : 1 - 2 * width (100 * Real.log y) ≤ σ) (hu : σ ≤ 2)
    (hsep : ∀ z, Candidate N r z →
      width (100 * Real.log y)/2 ≤ |σ - z.re| ∨ width (100 * Real.log y)/2 ≤ |t|) :
    ‖deriv (LFunction r.2) ((σ:ℂ) + t*I) / LFunction r.2 ((σ:ℂ) + t*I)‖ ≤ y^3 := by
  let D := 100 * Real.log y
  let d := width D
  have hy0 : 0 < y := by linarith
  have hL : 1 ≤ D := by unfold D;linarith only [log_lower hy]
  have hL0 : 0 < D := zero_lt_one.trans_le hL
  have hd : 0 < d := (Article169.A81N11.width_small hL).1
  have hd' : d ≤ 1/12 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hL])
  have hg : 0 < d/2 := by positivity
  have hheight : Region81.height N (y^40+1) ≤ D := height_plus hn hy hN
  have hwidth : 3*d < Region81.width N (y^40+1) := by
    have hp : 0 < Region81.height N (y^40+1) := (Region81.positive hn).trans_le (le_max_left _ _)
    unfold d width Region81.width
    field_simp
    linarith only [hheight,hL]
  let c : ℂ := 3/2 + I*t
  let s : ℂ := σ + t*I
  have hc : ‖s-c‖ ≤ 2/3 := by
    have e : s-c = ((σ - 3/2:ℝ):ℂ) := by apply Complex.ext <;> simp [s,c]
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_le]
    change 1 - 2*d ≤ σ at hs
    constructor <;> linarith only [hd',hs,hu]
  have hdist : ∀ ρ : ℂ, LFunction r.2 ρ = 0 → ‖ρ-c‖ ≤ 3/4 → d/2 ≤ ‖s-ρ‖ := by
    intro ρ hz hz'
    by_cases hh : 1 - 3*d < ρ.re
    · have hv : |ρ.im - t| ≤ 3/4 := by simpa [c] using (Complex.abs_im_le_norm (ρ-c)).trans hz'
      have hρ := Region81.strip hn hr (z:=ρ) ⟨inferInstance,hz⟩
        (show |ρ.im| ≤ y^40+1 by linarith only [abs_sub_abs_le_abs_sub ρ.im t,hv,ht])
        (by linarith only [hwidth,hh])
      rcases hsep ρ hρ with h | h
      · exact h.trans (by simpa [s] using Complex.abs_re_le_norm (s-ρ))
      · have hi := (A81N05.real_box hn hρ.1 hρ.2.1 hρ.2.2).1
        exact h.trans (by simpa [s,hi] using Complex.abs_im_le_norm (s-ρ))
    · refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.sub_re,show s.re = σ by simp [s]]
      change 1 - 2*d ≤ σ at hs
      linarith only [hs,hh,hd]
  have hne : LFunction r.2 s ≠ 0 := by
    intro he
    have hh := hdist s he (hc.trans (by norm_num))
    rw [sub_self,norm_zero] at hh
    exact hg.not_ge hh
  have hχ := Page81.principal_excluded (Finset.mem_filter.mp hr).1
  refine (logDeriv_le_of_dist hχ t hc hne hg hdist).trans ?_
  have hB := one_le_log_Bt (N:=r.1) t
  have hY : Real.log (Bt r.1 t) ≤ D := by
    have hb : (r.1:ℝ) ≤ cutoff N := (Finset.mem_filter.mp hr).2
    have hv := Z_pos
    have hp : 0 < r.1 := NeZero.pos _
    refine le_trans ?_ ((le_max_right _ _).trans hheight)
    refine Real.log_le_log (by unfold Bt;positivity) ?_
    unfold Bt
    have hz := Z_le
    have hb0 : 0 < cutoff N := zero_lt_one.trans_le (A81N05.cutoff_ge hn)
    calc
      _ ≤ 2 * cutoff N * (y^40+1+3) * 3 := by gcongr;linarith only [ht]
      _ = _ := by ring
  have h109 : 1/10 ≤ Real.log (10/9) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<10/9 by norm_num)
    norm_num at h
    exact h
  have h1 : K0 * Real.log (Bt r.1 t) ≤ 16000 * D ^ 2 :=
    mul_le_mul K0_le (hY.trans (by nlinarith only [hL])) (by linarith only [hB]) (by norm_num)
  have h2 : Real.log (Bt r.1 t) / Real.log (10/9) ≤ 10 * D := by
    rw [div_le_iff₀ (by linarith only [h109])]
    linarith only [hY,mul_le_mul_of_nonneg_left h109 hL0.le]
  have h3 := div_le_div_of_nonneg_right h2 hg.le
  rw [show 10 * D / (d/2) = 400000000 * D ^ 2 by
    unfold d width;field_simp;ring] at h3
  have hl : D ≤ 100*y := by unfold D;linarith only [Real.log_le_sub_one_of_pos hy0]
  linarith only [h1,h3,pow_le_pow_left₀ hL0.le hl 2,
    mul_le_mul_of_nonneg_right hy (sq_nonneg y),sq_nonneg y]

#print axioms right_bound
#print axioms side_bound

private theorem boundary_price (hx : 0 < X) (hy : 10^38 ≤ y)
    (ha : X^a ≤ X / (y^40)^2) :
    (1800:ℝ) / (2 * π * (y^16)⁻¹) * (2 * Real.exp 1 * y^3 * X / y^40 +
       4 * π * y^3 * X^a + 3 * Real.exp 1 * y^3 * X / (y^40)^2) ≤ (y^16)⁻¹ * X := by
  have hy1 : 1 ≤ y := by linarith
  have ht : 1 ≤ y^40 := one_le_pow₀ hy1
  have h2 : y^40 ≤ (y^40)^2 := le_self_pow₀ ht (by decide)
  have h3 := ha.trans (div_le_div_of_nonneg_left hx.le (by positivity) h2)
  have h4 : (1800:ℝ) / (2 * π * (y^16)⁻¹) ≤ 1800 / (y^16)⁻¹ :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_mul_of_one_le_left
      (by positivity) (by linarith only [Real.pi_gt_three]))
  have hh : 55800 ≤ y^5 := (show 55800 ≤ y by linarith).trans (le_self_pow₀ hy1 (by decide))
  calc
    _ ≤ 1800 / (y^16)⁻¹ * (2 * 3 * y^3 * X / y^40 +
        4 * 4 * y^3 * (X / y^40) + 3 * 3 * y^3 * X / y^40) := by
          have he := Real.exp_one_lt_three.le
          have hp := Real.pi_lt_four.le
          gcongr
    _ = 55800 * X / y^21 := by field_simp;ring
    _ ≤ y^5 * X / y^21 := by gcongr
    _ = _ := by field_simp

/-- Uniform smoothed sum. The correction retains the actual primitive
character and the exact power associated with its possible simple zero. -/
theorem smooth (hn : threshold ≤ N) (hr : r ∈ low N N) [NeZero r.1]
    (hx : 3 < X) (hy : 10^38 ≤ Real.log X) (hN : 0.99999 * Real.log N ≤ Real.log X) :
    ‖(∑' n : ℕ, r.2 (n : ZMod r.1) * Λ n * Smooth1 W ((Real.log X^16)⁻¹) (n / X)) +
       main N r X‖ ≤ 3 * (Real.log X^16)⁻¹ * X := by
  let y := Real.log X
  let D := 100 * Real.log y
  let d := width D
  let T := y^40
  have hX : 0 < X := by linarith
  have hy' : 10^38 ≤ y := hy
  have hy1 : 1 ≤ y := by linarith only [hy']
  have hy0 : 0 < y := by linarith only [hy']
  have hD : 1 ≤ D := by unfold D;linarith only [log_lower hy']
  obtain ⟨hd,hd'⟩ := Article169.A81N11.width_small hD
  obtain ⟨a,ha,hsep⟩ := choose_left hn hd
  have ha₁ : 1-2*d ≤ a := by rcases ha with h|h <;> unfold d <;> linarith
  have ha₂ : a ≤ 1-d := by rcases ha with h|h <;> unfold d <;> linarith
  have ha₀ : 1/2 ≤ a := by unfold d at ha₁;linarith
  have ha' : a < 1 := by unfold d at ha₂;linarith
  obtain ⟨he,he',hT⟩ := eps_range hy'
  have he1 : (y^16)⁻¹ < 1 := by linarith
  have hsep' : ∀ z, Candidate N r z → a ≠ z.re := by
    intro z hz e
    have h := hsep r z hz
    rw [e,sub_self,abs_zero] at h
    linarith only [h,hd]
  have hrect := rectangle_error hn hr hx hy hN (a:=a)
    ((sub_le_sub_left (show 2*d ≤ 3*d by unfold d;linarith) _).trans ha₁) ha₂ hsep'
  have hχ := Page81.principal_excluded (Finset.mem_filter.mp hr).1
  have hu : 1 + y⁻¹ ≤ 2 := by linarith only [inv_le_one_of_one_le₀ hy1]
  have hs : X^a ≤ X / T^2 := (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ X by linarith only [hx]) ha₂).trans (Article169.A81N11.save hx hy)
  have hrhs : 1 / y⁻¹ + 6 ≤ y^3 := by
    rw [one_div,inv_inv]
    have h2 := le_self_pow₀ hy1 (by decide : (2:ℕ) ≠ 0)
    nlinarith only [hy',h2,pow_le_pow_right₀ hy1 (by decide : 2 ≤ 3),sq_nonneg (y-1)]
  have hh := boundary_bound (σ₁:=a) (M₀:=y^3) (M:=y^3) hχ hx he he1 ha₀ ha' hT
    (by positivity) (by positivity)
    (fun t ↦ (right_bound r.2 (inv_pos.mpr hy0) t).trans hrhs)
    (fun t ht ↦ side_bound hn hr hy' hN ht ha₁ (by linarith only [ha'])
      (fun z hz ↦ Or.inl (hsep r z hz)))
    (fun σ hσ hb ↦ by
      have hv : d/2 ≤ y^40 := by unfold d;linarith only [hd',hT]
      constructor
      · exact side_bound hn hr hy' hN (by rw [abs_of_pos (by positivity : 0 < y^40)])
          (ha₁.trans hσ) (hb.trans hu) (fun _ _ ↦ Or.inr (hv.trans (le_abs_self _)))
      · simpa only [Complex.ofReal_neg] using side_bound (σ:=σ) (t:= -(y^40)) hn hr hy' hN (by rw [abs_neg,abs_of_pos (by positivity : 0 < y^40)])
          (ha₁.trans hσ) (hb.trans hu) (fun _ _ ↦ Or.inr (by rw [abs_neg];exact hv.trans (le_abs_self _))))
  have h := (norm_add_le _ _).trans (add_le_add (hh.trans (boundary_price hX hy' hs)) hrect)
  rw [← add_assoc,sub_add_cancel] at h
  exact h.trans_eq (by ring)

#print axioms smooth

open private Article169.A81N11.smooth_size from A81N11

/-- Only the transition window contributes to unsmoothing; the twist
costs at most one in norm. -/
theorem unsmooth (χ : DirichletCharacter ℂ q) (hx : 3 < X) (he : 0 < ε) (hu : ε < 1)
    (hm : 2 ≤ X * ε) :
    ‖LeanLab.PNTPort.BV.psiChi X χ -
      (∑' n : ℕ, χ (n : ZMod q) * Λ n * Smooth1 W ε (n / X))‖ ≤
      8 * ε * X * Real.log X := by
  have hx0 : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  obtain ⟨c,hc,ec,hbelow⟩ := Smooth1Properties_below Article169.A81N11.supp Article169.A81N11.bump_mass
  obtain ⟨d,hd,ed,habove⟩ := Smooth1Properties_above Article169.A81N11.supp
  have hc1 : c < 1 := by linarith [Real.log_two_lt_d9]
  have hd1 : d < 2 := by linarith [Real.log_two_lt_d9]
  let l := ⌊X*(1-ε)⌋₊
  let m := ⌊X⌋₊
  let u := ⌊X*(1+2*ε)⌋₊
  let S := Finset.Icc 1 u
  let J := Finset.Ioc l u
  let g := fun n : ℕ ↦ χ (n:ZMod q) * (Λ n:ℂ)
  let f := fun n : ℕ ↦ g n * (Smooth1 W ε (n/X):ℂ)
  let v := fun n : ℕ ↦ if n ≤ m then g n else 0
  have hlm : l ≤ m := Nat.floor_mono (by nlinarith only [hm] : X*(1-ε) ≤ X)
  have hmu : m ≤ u := Nat.floor_mono (by nlinarith only [hm] : X ≤ X*(1+2*ε))
  have hraw : LeanLab.PNTPort.BV.psiChi X χ = ∑ n ∈ S, v n := by
    have heq : S.filter (fun n ↦ n ≤ m) = Finset.Icc 1 m := by
      ext n
      simp only [S,Finset.mem_filter,Finset.mem_Icc]
      omega
    unfold v
    rw [← Finset.sum_filter,heq]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hf : (∑' n, f n) = ∑ n ∈ S, f n := by
    refine tsum_eq_sum fun n hn ↦ ?_
    by_cases h : n = 0
    · simp [f,g,h]
    have hlt : u < n := by by_contra! hl;exact hn (Finset.mem_Icc.mpr ⟨by omega,hl⟩)
    have hx' : X*(1+2*ε) < n := lt_of_not_ge fun hle ↦ hlt.not_ge (Nat.le_floor hle)
    have hz := habove ε ((n:ℝ)/X) ⟨he,hu⟩ ((le_div_iff₀' hx0).mpr
      ((mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_right hd1.le he.le) 1) hx0.le).trans hx'.le))
    simp [f,hz]
  have hs : J ⊆ S := fun n hn ↦ Finset.mem_Icc.mpr
    ⟨Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hn).1,(Finset.mem_Ioc.mp hn).2⟩
  have hsub : ∑ n ∈ J, (v n - f n) = ∑ n ∈ S, (v n - f n) := by
    refine Finset.sum_subset hs fun n hn hj ↦ ?_
    obtain ⟨hn0,hn1⟩ := Finset.mem_Icc.mp hn
    have hnl : n ≤ l := le_of_not_gt fun h ↦ hj (Finset.mem_Ioc.mpr ⟨h,hn1⟩)
    have h1 := hbelow ε ((n:ℝ)/X) he (by positivity) ((div_le_iff₀' hx0).mpr
      ((Nat.le_floor_iff (show 0 ≤ X*(1-ε) from mul_nonneg hx0.le (by linarith))).mp hnl |>.trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_of_le_one_left he.le hc1.le) _) hx0.le)))
    simp [v,f,hnl.trans hlm,h1]
  have huc : (u:ℝ) ≤ X*(1+2*ε) := Nat.floor_le (by positivity)
  have hcard : (J.card:ℝ) ≤ 4*X*ε := by
    rw [show J.card = u - l from Nat.card_Ioc l u, Nat.cast_sub (hlm.trans hmu)]
    have hlt : X*(1-ε) < (l:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [huc,hlt,hm]
  have hpt : ∀ n ∈ J, ‖v n - f n‖ ≤ 2*Real.log X := by
    intro n hn
    obtain ⟨hn0,hn1⟩ := Finset.mem_Icc.mp (hs hn)
    have hnat : 0 < (n:ℝ) := Nat.cast_pos.mpr hn0
    have hnx : 0 < (n:ℝ)/X := by positivity
    have hle : (n:ℝ) ≤ X*X := (Nat.cast_le.mpr hn1).trans
      (huc.trans (mul_le_mul_of_nonneg_left (by linarith) hx0.le))
    have hln := Real.log_le_log hnat hle
    rw [Real.log_mul hx0.ne' hx0.ne'] at hln
    have hg : ‖g n‖ ≤ 2 * Real.log X := (norm_chi_vonMangoldt_le χ n).trans
      (ArithmeticFunction.vonMangoldt_le_log.trans (by linarith))
    have h1 := Smooth1Nonneg Article169.A81N11.bump_nn hnx he
    have h2 := Smooth1LeOne Article169.A81N11.bump_nn Article169.A81N11.bump_mass he hnx
    refine le_trans ?_ hg
    by_cases h : n ≤ m
    · simp only [v,h,ite_true,f,← mul_one_sub,norm_mul,← Complex.ofReal_one,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
    · simp only [v,h,ite_false,f,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg h1]
      exact mul_le_of_le_one_right (norm_nonneg _) h2
  change ‖LeanLab.PNTPort.BV.psiChi X χ - ∑' n, f n‖ ≤ _
  rw [hraw,hf,← Finset.sum_sub_distrib,← hsub]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2*Real.log X)).trans_eq (by ring)

theorem psi (hn : threshold ≤ N) (hr : r ∈ low N N) [NeZero r.1]
    (hx : 3 < X) (hy : 10^38 ≤ Real.log X) (hN : 0.99999 * Real.log N ≤ Real.log X) :
    ‖LeanLab.PNTPort.BV.psiChi X r.2 + main N r X‖ ≤ 9 * X / Real.log X ^ 15 := by
  obtain ⟨he,he',_⟩ := eps_range hy
  have h1 := unsmooth r.2 hx he (by linarith only [he']) (Article169.A81N11.smooth_size hx hy)
  have h2 := smooth hn hr hx hy hN
  have h := (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [← add_assoc,sub_add_cancel] at h
  refine h.trans ?_
  have h0 : 0 < Real.log X := by linarith
  have hx0 : 0 < X := by linarith
  field_simp
  nlinarith only [hy,hx0,mul_le_mul_of_nonneg_right hy hx0.le]

theorem psi_node (hn : threshold ≤ N) (hk : k ≠ 0) (hr : r ∈ low N N) [NeZero r.1] :
    ‖LeanLab.PNTPort.BV.psiChi (node N k) r.2 + main N r (node N k)‖ ≤
      9 * node N k / Real.log (node N k) ^ 15 :=
  psi hn hr (by exact_mod_cast lt_of_lt_of_le (show 3 < 9 by decide) (Power79.node_large hn hk))
    (Small80.at_node hn hk).2.1 (A80N05.node_log hn hk)

#print axioms unsmooth
#print axioms psi
#print axioms psi_node

section Projection
open A80N05 (atMod packet proj)
open Wider51 (capN slice)
open Finset

def response (N m : ℕ) (r : Pair) : ℝ :=
  -((starRingEnd ℂ) (r.2 N) * main N r m).re

theorem proj_node (hn : threshold ≤ N) (hk : k ≠ 0) (hr : r ∈ low N N) :
    |proj (node N k) N r - response N (node N k) r| ≤ 9 * node N k / Real.log (node N k)^15 := by
  have hp := (A80N05.in_packet.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
  let : NeZero r.1 := ⟨by omega⟩
  unfold proj response
  rw [sub_neg_eq_add,← Complex.add_re,← mul_add]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (r.2.norm_le_one _)).trans (psi_node hn hk hr)

theorem response_eq (hn : threshold ≤ N) {model : Choice81.Model} (hm : Choice81.Valid N model)
    (m q : ℕ) :
    (∑ r ∈ atMod (capN N) q, response N m r) =
      Correct80.correction model.b (model.f m) q := by
  rcases hm with ⟨h,rfl⟩ | ⟨r,z,h,rfl⟩
  · have he (p : Pair) : ¬ ∃ s, Candidate N p s := fun ⟨s,hs⟩ ↦ h ⟨p,s,hs⟩
    simp [response,main,he,Choice81.plain,Correct80.correction]
  have hp : r ∈ packet (capN N) :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp h.1).1).1).1
  have eq (p : Pair) : response N m p =
      if p = r then Power79.value z.re (-(r.2 N).re) m else 0 := by
    by_cases e : p = r
    · subst p
      rw [ite_eq_left rfl,response,main_eq hn h]
      simp [Complex.mul_re,Power79.value]
    have hz : ¬ ∃ s, Candidate N p s := fun ⟨s,hs⟩ ↦ e (Page81.unique hn hs h).1
    simp [response,main,hz,e]
  simp only [eq,Finset.sum_ite_eq',atMod,mem_filter,hp,true_and,Choice81.adjusted,Correct80.correction]
  by_cases hq : r.1 ∣ q <;> simp [hq]

theorem ap_node {q : ℕ} (hn : threshold ≤ N) (hk : k ≠ 0) {model : Choice81.Model}
    (hm : Choice81.Valid N model) (hq : q ∈ slice N) (hb : (q:ℝ) ≤ A81N05.cutoff N) :
    Correct80.dist N model.b model.f (node N k) q ≤ 3 * node N k / Real.log (node N k)^10 := by
  let m := node N k
  let y := Real.log m
  let E := (m:ℝ) / y^10
  have h₁ : 10^38 ≤ y := (Small80.at_node hn hk).2.1
  have hy : 0 < y := by linarith
  have hx : 0 < (m:ℝ) := lt_of_lt_of_le (by norm_num) (Small80.at_node hn hk).1
  have hnn : 0 ≤ E := by unfold E;positivity
  obtain ⟨hqc,hcop⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp hqc
  let : NeZero q := ⟨by omega⟩
  have ht : 0 < q.totient := Nat.totient_pos.mpr h1
  have htr : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr ht
  have hcard : (atMod (capN N) q).card + 1 = q.totient := by
    have hi := A80N05.reindex h2 (fun _ ↦ (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,
      ← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hi
    change q.totient - 1 = (atMod (capN N) q).card at hi
    omega
  have hlow (p : Pair) (hp : p ∈ atMod (capN N) q) : p ∈ low N N := by
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,Nat.Coprime.of_dvd_left hd hcop⟩,
      (Nat.cast_le.mpr (Nat.le_of_dvd h1 hd)).trans hb⟩
  have hp : |Chebyshev.psi m - m| ≤ E := by
    exact (A81N11.psi_node hn hk).trans (div_le_div_of_nonneg_left hx.le (by positivity : 0 < y^10)
      (pow_le_pow_right₀ (by linarith : 1 ≤ y) (by decide : 10 ≤ 14)))
  have hs : |∑ p ∈ atMod (capN N) q, (proj m N p - response N m p)| ≤
      (atMod (capN N) q).card * E := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hpr ↦ (proj_node hn hk (hlow p hpr)).trans ?_
    change 9 * (m:ℝ) / y^15 ≤ (m:ℝ)/y^10
    have hv : 9 ≤ y^5 := (show 9 ≤ y by linarith).trans (le_self_pow₀ (by linarith) (by decide))
    field_simp
    linarith
  have heq : ((atMod (capN N) q).card:ℝ) + 1 = q.totient := by exact_mod_cast hcard
  have ha := (A80N05.signed h2 m hcop.symm).trans (Single80.bad hn hk hq)
  unfold Correct80.dist
  rw [← response_eq hn hm]
  refine (abs_sub_le _ _ _).trans ((add_le_add ha ?_).trans (b:=E+E) ?_)
  · rw [← sub_div,abs_div,abs_of_pos htr,div_le_iff₀ htr,add_sub_add_comm,← sum_sub_distrib]
    refine (abs_add_le _ _).trans ((add_le_add hp hs).trans_eq ?_)
    rw [← heq];ring
  change E + E ≤ 3 * (m:ℝ) / y^10
  unfold E;rw [← add_div];exact div_le_div_of_nonneg_right (by linarith only [hx]) (by positivity)

theorem pooled (hn : threshold ≤ N) (he : Even N) : Joint.Pooled N 1.699998 := by
  by_contra h
  obtain ⟨M,⟨hm,k,_,hk,q,hq⟩,_⟩ := Choice81.locate hn he h
  have hprice : 0.0149 ≤ M.price := by
    rcases hm with ⟨_,rfl⟩ | ⟨p,z,_,rfl⟩
    · norm_num [Choice81.plain]
    · simp only [Choice81.adjusted];split <;> norm_num
  let y := Real.log (node N k)
  have hy : 10^38 ≤ y := (Small80.at_node hn hk).2.1
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hx : 0 < (node N k:ℝ) := lt_of_lt_of_le (by norm_num) (Small80.at_node hn hk).1
  have hlo : y ≤ Real.log N :=
    Real.log_le_log hx (Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _)))
  rcases hq with ⟨_,hq,hbad⟩|⟨_,hq,hbad⟩
  · obtain ⟨hq,hb⟩ := mem_filter.mp hq
    have hc : (q:ℝ) ≤ A81N05.cutoff N := hb.trans (mul_le_mul (by norm_num)
      ((pow_le_pow_right₀ hy1 (by decide : 6 ≤ 7)).trans (pow_le_pow_left₀ hy0.le hlo _))
      (by positivity) (by norm_num))
    refine hbad.not_ge ((ap_node hn hk hm hq hc).trans ?_)
    change 3 * (node N k:ℝ) / y^10 ≤ M.price * node N k / (10^6*y^8)
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hprice (sq_nonneg y),hy,sq_nonneg (y-1)]
  · obtain ⟨hq,hb⟩ := mem_filter.mp hq
    have hc : (q:ℝ) ≤ A81N05.cutoff N := hb.trans (mul_le_mul (by norm_num)
      ((pow_le_pow_right₀ hy1 (by decide : 5 ≤ 7)).trans (pow_le_pow_left₀ hy0.le hlo _))
      (by positivity) (by norm_num))
    refine hbad.not_ge ((ap_node hn hk hm hq hc).trans ?_)
    change 3 * (node N k:ℝ) / y^10 ≤ 0.00025 * node N k / (10^8*y^6)
    field_simp
    linarith only [hy,le_self_pow₀ hy1 (show (4:ℕ) ≠ 0 by decide)]

#print axioms proj_node
#print axioms ap_node
#print axioms pooled
end Projection
end Article169.B81N15
