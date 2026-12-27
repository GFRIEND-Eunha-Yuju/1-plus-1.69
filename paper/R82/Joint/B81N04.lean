import A81N05

/-! A uniform right boundary estimate independent of the modulus, conductor,
height and possible exceptional zero. Absolute convergence also permits
principal characters here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
open scoped Classical LSeries.notation
namespace Article169.B81N04
open LeanLab.PNTPort DirichletZF
open DirichletCharacter (LFunction)
open Complex (I)
open ArithmeticFunction hiding log id
variable {q N k : ℕ} {s : ℂ} {y : ℝ}

private theorem term_le (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    ‖LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) s n‖ ≤
      (LSeries.term ↗ArithmeticFunction.vonMangoldt (s.re : ℂ) n).re := by
  by_cases hn : n = 0
  · simp [hn]
  have h0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  rw [LSeries.norm_term_eq,ite_eq_right hn,LSeries.term_of_ne_zero hn]
  change ‖χ n * (Λ n:ℂ)‖ / (n:ℝ)^s.re ≤ ((Λ n:ℂ) / (n:ℂ) ^ (s.re:ℂ)).re
  rw [← Complex.ofReal_natCast,← Complex.ofReal_cpow h0,← Complex.ofReal_div,
    Complex.ofReal_re,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _))
    (Real.rpow_nonneg h0 _)

/-- The absolute norm sum is bounded by the untwisted real series. -/
theorem absolute (χ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    (∑' n : ℕ, ‖LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) s n‖) ≤
      1 / (s.re - 1) + 6 := by
  have hc := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hr := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (s.re:ℂ)) (by simpa using hs)
  have h := A81N05.pole (sub_pos.mpr hs)
  rw [show 1 + (s.re - 1) = s.re by ring,LSeries,Complex.re_tsum hr] at h
  exact (hc.norm.tsum_le_tsum (term_le χ s) (Complex.reCLM.summable hr)).trans h

variable [NeZero q]

theorem half_plane (χ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ 1 / (s.re - 1) + 6 := by
  have hc := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  refine le_trans (le_of_eq ?_) ((norm_tsum_le_tsum_norm hc.norm).trans (absolute χ hs))
  change _ = ‖LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s‖
  rw [← neg_logDeriv_eq_LSeries χ hs,neg_div,norm_neg]

/-- The entire closed half-plane to the right of the contour is zero-free
and has a linear estimate. The height is unrestricted. -/
theorem right_region (χ : DirichletCharacter ℂ q) (hy : 0 < y) (hs : 1 + 1/y ≤ s.re) :
    LFunction χ s ≠ 0 ∧ ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ y + 6 := by
  have hp : 0 < 1/y := by positivity
  have h1 : 1 < s.re := (lt_add_of_pos_right _ hp).trans_le hs
  have hn : s ≠ 1 := by
    rintro rfl
    exact (lt_irrefl (1:ℝ)) (by simpa only [Complex.one_re] using h1)
  refine ⟨χ.LFunction_ne_zero_of_one_le_re (.inr hn) h1.le, (half_plane χ h1).trans ?_⟩
  have h := one_div_le_one_div_of_le hp (show 1/y ≤ s.re - 1 by linarith only [hs])
  rw [one_div_one_div] at h
  exact add_le_add h le_rfl

theorem right_linear (χ : DirichletCharacter ℂ q) (hy : 0 < y) (t : ℝ) :
    ‖deriv (LFunction χ) (((1 + 1/y : ℝ) : ℂ) + t * I) /
      LFunction χ (((1 + 1/y : ℝ) : ℂ) + t * I)‖ ≤ y + 6 := by
  exact (right_region χ hy (s:=((1 + 1/y : ℝ) : ℂ) + t * I) (by simp)).2

theorem right (χ : DirichletCharacter ℂ q) (hy : 10^38 ≤ y) (t : ℝ) :
    ‖deriv (LFunction χ) (((1 + 1/y : ℝ) : ℂ) + t * I) /
      LFunction χ (((1 + 1/y : ℝ) : ℂ) + t * I)‖ ≤ y^2 := by
  have h3 : 3 ≤ y := by linarith only [hy]
  refine (right_linear χ (by linarith only [h3]) t).trans ?_
  linarith only [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ y+2 by linarith only [h3])]

theorem right_node (χ : DirichletCharacter ℂ q) (hn : threshold ≤ N) (hk : k ≠ 0) (t : ℝ) :
    let y := Real.log (A78N12.node N k : ℝ)
    ‖deriv (LFunction χ) (((1 + 1/y : ℝ) : ℂ) + t * I) /
      LFunction χ (((1 + 1/y : ℝ) : ℂ) + t * I)‖ ≤ y^2 :=
  right χ (Small80.at_node hn hk).2.1 t

#print axioms absolute
#print axioms half_plane
#print axioms right_region
#print axioms right_linear
#print axioms right
#print axioms right_node

end Article169.B81N04
