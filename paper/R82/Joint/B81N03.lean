import A81N11
import Page81

/-! Mellin error at a real pole. Rescale the smoothing width, so the
factor β in the numerator cancels the inverse β from the transform. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 450000
open scoped Classical
namespace Article169.B81N03
open Complex LeanLab.PNTPort.PsiChi A78N12
open private Article169.A81N11.bump Article169.A81N11.supp
  Article169.A81N11.bump_smooth Article169.A81N11.rho_err from A81N11

variable {ε β X y : ℝ} {N k : ℕ}

/-- The unit-pole estimate applies with parameter εβ. -/
theorem mellin_rescale (he : 0 < ε) (hb : 0 < β) :
    mellin (fun x ↦ (Smooth1 Article169.A81N11.bump ε x : ℂ)) (β : ℂ) - 1 / (β : ℂ) =
      (β : ℂ)⁻¹ * (mellin (fun x ↦
        (Smooth1 Article169.A81N11.bump (ε * β) x : ℂ)) 1 - 1) := by
  rw [MellinOfSmooth1a Article169.A81N11.bump_smooth Article169.A81N11.supp he
        (show 0 < (β : ℂ).re by simpa using hb),
      MellinOfSmooth1a Article169.A81N11.bump_smooth Article169.A81N11.supp
        (mul_pos he hb) (by simp),inv_one,one_mul,mul_one,ofReal_mul,one_div,mul_sub_one]

theorem beta_err (he : 0 < ε) (hb : 0 < β) (hprod : ε * β ≤ 1/2) :
    ‖mellin (fun x ↦ (Smooth1 Article169.A81N11.bump ε x : ℂ)) (β : ℂ) - 1 / (β : ℂ)‖ ≤
      2 * ε := by
  rw [mellin_rescale he hb,norm_mul,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos hb]
  refine (mul_le_mul_of_nonneg_left (Article169.A81N11.rho_err (mul_pos he hb) hprod)
    (inv_nonneg.mpr hb.le)).trans_eq ?_
  field_simp

theorem mellin_err (he : 0 < ε) (hu : ε ≤ 1/2) (hb : 1/2 ≤ β) (hb' : β ≤ 1) :
    ‖mellin (fun x ↦ (Smooth1 Article169.A81N11.bump ε x : ℂ)) (β : ℂ) - 1 / (β : ℂ)‖ ≤
      10 * ε := by
  have h := beta_err he (show 0 < β by linarith only [hb])
    ((mul_le_of_le_one_right he.le hb').trans hu)
  linarith only [he,h]

/-- Absolute error after multiplying by the real power, uniform through β = 1. -/
theorem scaled_err (hx : 1 ≤ X) (hy : 10^38 ≤ y) (hb : 1/2 ≤ β) (hb' : β ≤ 1) :
    ‖mellin (fun x ↦ (Smooth1 Article169.A81N11.bump (y^16)⁻¹ x : ℂ)) (β : ℂ) -
      1 / (β : ℂ)‖ * X ^ β ≤ 0.01 * X / y^14 := by
  have hx0 : 0 < X := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have he : 0 < (y^16)⁻¹ := by positivity
  have hu : (y^16)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((show 2 ≤ y by linarith).trans (le_self_pow₀ hy1 (by decide)))
  have h := beta_err he (show 0 < β by linarith only [hb])
    ((mul_le_of_le_one_right he.le hb').trans hu)
  have hs : 2 ≤ 0.01 * y^2 := by
    linarith only [hy,le_self_pow₀ hy1 (by decide : 2 ≠ 0)]
  calc
    _ ≤ 2 * (y^16)⁻¹ * X := mul_le_mul h (Real.rpow_le_self_of_one_le hx hb')
      (Real.rpow_nonneg hx0.le _) (by positivity)
    _ ≤ (0.01 * y^2) * (y^16)⁻¹ * X := by gcongr
    _ = _ := by field_simp

/-- Contour normalization, with the unsmoothed main term cast from ℝ. -/
theorem residue_err (hx : 1 ≤ X) (hy : 10^38 ≤ Real.log X) (hb : 1/2 ≤ β) (hb' : β ≤ 1) :
    ‖mellin (fun x ↦ (Smooth1 Article169.A81N11.bump (Real.log X ^ 16)⁻¹ x : ℂ)) (β : ℂ) *
      (X : ℂ) ^ (β : ℂ) - ((X ^ β / β : ℝ) : ℂ)‖ ≤ 0.01 * X / Real.log X ^ 14 := by
  have hx0 : 0 < X := by linarith
  have hdiv : ((X ^ β / β : ℝ) : ℂ) = 1 / (β:ℂ) * (X:ℂ)^(β:ℂ) := by
    rw [ofReal_div,ofReal_cpow hx0.le,one_div,div_eq_inv_mul]
  rw [hdiv,← sub_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos hx0,ofReal_re]
  exact scaled_err hx hy hb hb'

theorem residue_node (hn : threshold ≤ N) (hk : k ≠ 0) (hb : 1/2 ≤ β) (hb' : β ≤ 1) :
    let X : ℝ := node N k
    ‖mellin (fun x ↦ (Smooth1 Article169.A81N11.bump (Real.log X ^ 16)⁻¹ x : ℂ)) (β : ℂ) *
      (X : ℂ) ^ (β : ℂ) - ((X ^ β / β : ℝ) : ℂ)‖ ≤ 0.01 * X / Real.log X ^ 14 := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  exact residue_err ((by norm_num : (1 : ℝ) ≤ 2).trans hx) hy hb hb'

/-- In the exceptional branch the real exponent bounds follow from the box. -/
theorem candidate_err {p : A80N05.Pair} {z : ℂ} (hn : threshold ≤ N) (hk : k ≠ 0)
    (hc : Page81.Candidate N p z) :
    let X : ℝ := node N k
    ‖mellin (fun x ↦ (Smooth1 Article169.A81N11.bump (Real.log X ^ 16)⁻¹ x : ℂ)) z *
      (X : ℂ) ^ z - ((X ^ z.re / z.re : ℝ) : ℂ)‖ ≤ 0.01 * X / Real.log X ^ 14 := by
  obtain ⟨hi,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  have hz : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
  have h := residue_node hn hk hl.le hu.le
  dsimp only at h ⊢
  rw [hz] at h
  exact h

/-- The projected negative residue uses exactly the coefficient of
`Choice81.adjusted`, including its minus sign. -/
theorem projected {p : A80N05.Pair} {z : ℂ} (hn : threshold ≤ N) (hk : k ≠ 0)
    (hc : Page81.Candidate N p z) :
    let X : ℝ := node N k
    let M := mellin (fun x ↦ (Smooth1 Article169.A81N11.bump (Real.log X ^ 16)⁻¹ x : ℂ)) z *
      (X : ℂ) ^ z
    |((starRingEnd ℂ) (p.2 N) * (-M)).re -
      Power79.value z.re (-(p.2 N).re) (node N k)| ≤ 0.01 * X / Real.log X ^ 14 := by
  intro X M
  let t := X ^ z.re / z.re
  have h : ‖M - (t : ℂ)‖ ≤ 0.01 * X / Real.log X ^ 14 := candidate_err hn hk hc
  have he : ((starRingEnd ℂ) (p.2 N) * (-M)).re - Power79.value z.re (-(p.2 N).re) (node N k) =
      -((starRingEnd ℂ) (p.2 N) * (M - (t:ℂ))).re := by
    change _ - (-(p.2 N).re) * t = _
    rw [mul_neg,Complex.neg_re,mul_sub,Complex.sub_re,Complex.mul_re _ (t:ℂ),
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.conj_re,neg_mul,
      sub_neg_eq_add,neg_sub,sub_eq_add_neg]
    exact add_comm _ _
  rw [he,abs_neg]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)).trans h

#print axioms projected
#print axioms mellin_rescale
#print axioms beta_err
#print axioms mellin_err
#print axioms scaled_err
#print axioms residue_err
#print axioms residue_node
#print axioms candidate_err
end Article169.B81N03
