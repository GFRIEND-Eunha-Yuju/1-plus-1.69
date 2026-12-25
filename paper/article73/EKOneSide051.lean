import EKBlockTransfer051
import RayInvert051
import EKMellin051

/-! # One-sided vanishing at every positive spectral value

The two exponents may coincide. Only the upper Mellin transforms are asserted
entire; the common Gamma ratio is used on an open half-plane through zero.
The function on the upper half-plane itself need only be real differentiable.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Filter Set GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal
open Review207.Scalar216 (theta)
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
open RaySum Calibration Calibration.Split Calibration.GammaRay

variable {x : ℝ}

/-- Shifts in the Mellin transform of `√y K_{i spec x}(y)`, in that order. -/
def rayAlpha (x : ℝ) : ℂ := 1 / 2 + Complex.I * spec x
def rayBeta (x : ℝ) : ℂ := 1 / 2 - Complex.I * spec x

theorem spec_order_bound (hx : 0 < x) : |(Complex.I * spec x).re| < 1 / 2 := by
  rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, abs_neg]
  linarith [(strip_spec_pos hx).1]

theorem spec_shifts (hx : 0 < x) :
    0 < (rayAlpha x).re ∧ 0 < (rayBeta x).re ∧ rayAlpha x + rayBeta x = 1 := by
  obtain ⟨lo, hi⟩ := abs_lt.mp (spec_order_bound hx)
  unfold rayAlpha rayBeta
  refine ⟨?_, ?_, by ring⟩
  · rw [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; linarith
  · rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]; linarith

theorem spec_shifts_center : rayAlpha (1 / 4) = 1 / 2 ∧ rayBeta (1 / 4) = 1 / 2 := by
  simp [rayAlpha, rayBeta, spec]

theorem spec_shifts_exceptional (hx : 0 < x) (he : x < 1 / 4) :
    rayAlpha x = 1 / 2 + (theta x : ℂ) ∧ rayBeta x = 1 / 2 - (theta x : ℂ) ∧
    0 < theta x ∧ theta x < 1 / 2 := by
  obtain ⟨_, e, a₀, a₁, _⟩ := Audit236.exceptional_param hx he
  exact ⟨by rw [rayAlpha, e], by rw [rayBeta, e], a₀, a₁⟩

/-- The real-analytic hypotheses used by `Calibration.RayExpansion`. -/
theorem spec_ratio_analytic (hx : 0 < x) :
    max (-(rayAlpha x).re) (-(rayBeta x).re) < 0 ∧
    AnalyticOnNhd ℝ (A (rayAlpha x) (rayBeta x))
      (Ioi (max (-(rayAlpha x).re) (-(rayBeta x).re))) ∧ A (rayAlpha x) (rayBeta x) 0 ≠ 0 := by
  obtain ⟨ha, hb, _⟩ := spec_shifts hx
  have h0 := max_lt (neg_neg_of_pos ha) (neg_neg_of_pos hb)
  exact ⟨h0, fun _ hu ↦ (Split.ratio hu).1, (Split.ratio h0).2⟩

/-- Complex extension of the project's real-variable Gamma product and quotient. -/
def rayG (α β z : ℂ) : ℂ := Complex.Gamma ((z + α) / 2) * Complex.Gamma ((z + β) / 2)
def rayA (α β z : ℂ) : ℂ := 2 * rayG α β (z + 1) / rayG α β z

theorem rayA_real (α β : ℂ) (u : ℝ) : rayA α β u = A α β u := by
  unfold rayA A rayG G
  rw [Complex.ofReal_add, Complex.ofReal_one]

private theorem ray_gamma_step {α z : ℂ} (h : -α.re < z.re) :
    AnalyticAt ℂ (fun u : ℂ ↦ Complex.Gamma ((u + α) / 2)) z ∧
    Complex.Gamma ((z + α) / 2) ≠ 0 := by
  have pos : 0 < ((z + α) / 2).re := by rw [Complex.div_ofNat_re, Complex.add_re]; linarith
  have hg : DifferentiableOn ℂ Complex.Gamma {u : ℂ | 0 < u.re} := by
    intro u hu
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m hm
    change 0 < u.re at hu
    rw [hm] at hu
    simp at hu
    exact (not_lt_of_ge (Nat.cast_nonneg m : (0 : ℝ) ≤ m)) hu
  have g : AnalyticAt ℂ Complex.Gamma ((z + α) / 2) :=
    hg.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds pos)
  have aff : AnalyticAt ℂ (fun u : ℂ ↦ (u + α) / 2) z :=
    (analyticAt_id.fun_add (analyticAt_const (v := α))).fun_div
      (analyticAt_const (v := (2 : ℂ))) two_ne_zero
  exact ⟨AnalyticAt.comp (f := fun u : ℂ ↦ (u + α) / 2) (x := z) g aff,
    Complex.Gamma_ne_zero_of_re_pos pos⟩

theorem rayG_analytic {α β z : ℂ} (h : max (-α.re) (-β.re) < z.re) :
    AnalyticAt ℂ (rayG α β) z ∧ rayG α β z ≠ 0 := by
  obtain ⟨ha, hb⟩ := max_lt_iff.mp h
  obtain ⟨a₁, a₂⟩ := ray_gamma_step ha
  obtain ⟨b₁, b₂⟩ := ray_gamma_step hb
  exact ⟨a₁.fun_mul b₁, mul_ne_zero a₂ b₂⟩

/-- Both Gamma products are nonzero on this half-plane, including at coincident shifts. -/
theorem rayA_analytic {α β z : ℂ} (h : max (-α.re) (-β.re) < z.re) :
    AnalyticAt ℂ (rayA α β) z ∧ rayA α β z ≠ 0 := by
  obtain ⟨den, dn⟩ := rayG_analytic h
  have ht : max (-α.re) (-β.re) < (z + 1).re := by
    rw [Complex.add_re, Complex.one_re]; linarith
  obtain ⟨num, nn⟩ := rayG_analytic ht
  have shift : AnalyticAt ℂ (fun u : ℂ ↦ u + 1) z := analyticAt_id.fun_add analyticAt_const
  have num' : AnalyticAt ℂ (fun u : ℂ ↦ rayG α β (u + 1)) z :=
    AnalyticAt.comp (f := fun u : ℂ ↦ u + 1) (x := z) num shift
  exact ⟨((analyticAt_const (v := (2 : ℂ))).fun_mul num').fun_div den dn,
    div_ne_zero (mul_ne_zero two_ne_zero nn) dn⟩

theorem spec_ratio_holomorphic (hx : 0 < x) {z : ℂ} (hz : 0 ≤ z.re) :
    AnalyticAt ℂ (rayA (rayAlpha x) (rayBeta x)) z ∧ rayA (rayAlpha x) (rayBeta x) z ≠ 0 :=
  rayA_analytic (lt_of_lt_of_le (spec_ratio_analytic hx).1 hz)

variable {q : ℕ} {hq : 0 < q} {σ ε : ℝ} {c : ℕ → ℂ} {k : ℝ → ℂ} {w : ℍ → ℂ}
  {α β p r s : ℂ}

/-- Apply with `ε = 1` and `ε = -1` to get all four entire upper transforms.
One line of absolute convergence suffices even on the other ray. -/
theorem chart_upper_entire (ch : Chart σ c k α β p r w) (hσ : σ ^ 2 = 1)
    (hd : Horizontal hq ε σ c k (dx w)) (hk : RadialTail k α β)
    (hs : LSeriesSummable (a q 1 σ c) s) :
    Differentiable ℂ (upper (subDC hq ε w α β p r)) ∧
    Differentiable ℂ (upper (normal q σ (along hq ε (dx w)))) := by
  have hs' : LSeriesSummable (a q ε σ c) s :=
    (GammaRay.summable_iff q ε σ c s).mpr ((GammaRay.summable_iff q 1 σ c s).mp hs)
  have hc : ∀ᶠ u : ℝ in atTop, MellinConvergent (subDC hq ε w α β p r) u ∧
      MellinConvergent (normal q σ (along hq ε (dx w))) u := by
    filter_upwards [hk, (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually hk,
      eventually_ge_atTop s.re] with u h0 h1 hu
    obtain ⟨v, d⟩ := (ch.fourier hσ hd).mellin hq h0 h1 (hs'.of_re_le_re hu)
    exact ⟨v.1, d.1⟩
  exact ⟨upper_diff (hc.mono fun _ h ↦ h.1), upper_diff (hc.mono fun _ h ↦ h.2)⟩

/-- No full group invariance, separate inversion law or analyticity of `w` is required. -/
theorem zero_of_chart_mobius (ha : 0 < α.re) (hb : 0 < β.re)
    (ch : Chart σ c k α β p r w) (hσ : σ ^ 2 = 1)
    (hp : Horizontal hq 1 σ c k (dx w)) (hm : Horizontal hq (-1) σ c k (dx w))
    (hk : RadialTail k α β) (hs : LSeriesSummable (a q 1 σ c) s)
    (inv : ∀ v : ℍ, w (rayGamma q • v) = w v)
    (diff : ∀ v : ℍ, DifferentiableAt ℝ (↑ₕ w) (v : ℂ)) : w = 0 := by
  have van := (ch.rayData_of_mobius inv diff hσ hp hm hk hs).zero ha hb
  have hor (v : ℍ) : w v = dc α β p r v.im := by
    have h0 : HasSum (fun _ : ℕ ↦ (0 : ℂ)) (w v - dc α β p r v.im) :=
      (ch v).congr_fun fun i ↦ by rw [van i, zero_mul]
    exact sub_eq_zero.mp (h0.unique hasSum_zero)
  exact horizontal_zero (rayGamma q) (rayGamma_moves hq) inv hor (small_dc ha hb p r)

/-- Either frequency sign; no spectral gap beyond `0 < x`. -/
theorem zero_of_spec_chart (hx : 0 < x)
    (ch : Chart σ c k (rayAlpha x) (rayBeta x) p r w) (hσ : σ ^ 2 = 1)
    (hp : Horizontal hq 1 σ c k (dx w)) (hm : Horizontal hq (-1) σ c k (dx w))
    (hk : RadialTail k (rayAlpha x) (rayBeta x)) (hs : LSeriesSummable (a q 1 σ c) s)
    (inv : ∀ v : ℍ, w (rayGamma q • v) = w v)
    (diff : ∀ v : ℍ, DifferentiableAt ℝ (↑ₕ w) (v : ℂ)) : w = 0 := by
  obtain ⟨ha, hb, _⟩ := spec_shifts hx
  exact zero_of_chart_mobius ha hb ch hσ hp hm hk hs inv diff

/-- Positive frequencies for the actual K kernel. The radial tail is now a theorem. -/
theorem zero_of_bessel_chart (hx : 0 < x)
    (ch : Chart 1 c (besselK (Complex.I * spec x)) (rayAlpha x) (rayBeta x) p r w)
    (hp : Horizontal hq 1 1 c (besselK (Complex.I * spec x)) (dx w))
    (hm : Horizontal hq (-1) 1 c (besselK (Complex.I * spec x)) (dx w))
    (hs : LSeriesSummable (a q 1 1 c) s)
    (inv : ∀ v : ℍ, w (rayGamma q • v) = w v)
    (diff : ∀ v : ℍ, DifferentiableAt ℝ (↑ₕ w) (v : ℂ)) : w = 0 :=
  zero_of_spec_chart hx ch (by norm_num) hp hm (radialTail_besselK _) hs inv diff

#print axioms spec_shifts
#print axioms spec_shifts_center
#print axioms spec_shifts_exceptional
#print axioms spec_ratio_analytic
#print axioms spec_ratio_holomorphic
#print axioms rayA_real
#print axioms chart_upper_entire
#print axioms zero_of_spec_chart
#print axioms zero_of_bessel_chart
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
