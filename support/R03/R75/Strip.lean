import R75.Phase
set_option autoImplicit false
namespace R75
/-- The two outer pieces and the plus phase are first-derivative estimates.
For a nonempty strip the last two fields are endpoint and mean-value data. -/
def Strip (t x K : ℝ) := ∃ d : ℝ, 0 ≤ d ∧ K ≤ 4 * (1/t + 4/Real.sqrt t + d) ∧
  (d = 0 ∨ ∃ v a : ℝ, 0 ≤ a ∧ |2*t - v| ≤ Real.sqrt t ∧ v^2 - x^2 ≤ a^2 ∧
    a*d ≤ 2*Real.sqrt t)

theorem strip_bound {t x K : ℝ} (ht : 16 ≤ t) (hx : 0 ≤ x) (hx' : x ≤ t/2)
    (h : Strip t x K) : K ≤ 28 / Real.sqrt t := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  obtain ⟨d,hd,hk,hv⟩ := h
  have hh : d ≤ 2 / Real.sqrt t := by
    rcases hv with rfl|⟨v,a,ha,hw,hq,he⟩
    · positivity
    have ee := (mul_le_mul_of_nonneg_right (curvature ht hx hx' ha hw hq) hd).trans he
    apply (le_div_iff₀ hs).mpr
    apply le_of_mul_le_mul_right _ hs
    rw [mul_assoc,Real.mul_self_sqrt ht0.le,mul_comm d]
    exact ee
  apply kernel_bound ht
  simp only [div_eq_mul_inv] at hh hk ⊢
  linarith only [hh,hk]
end R75
