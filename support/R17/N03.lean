import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace GoldbachBelowTwo.Hydra051.Independent


namespace R17

namespace N03

variable {a y c : ℝ} {Φ R : ℝ → ℂ}

private theorem mul_le_of_ne_zero (hy : 0 < y) (hc : 0 < c)
    (van : ∀ u : ℝ, u < a → Φ u = 0) {x : ℝ}
    (hx : Φ (y / (c ^ 2 * (x ^ 2 + y ^ 2))) ≠ 0) :
    a * c ^ 2 * (x ^ 2 + y ^ 2) ≤ y := by
  have h : a ≤ y / (c ^ 2 * (x ^ 2 + y ^ 2)) :=
    le_of_not_gt fun hu => hx (van _ hu)
  rw [mul_assoc]
  exact (le_div_iff₀ (by positivity : 0 < c ^ 2 * (x ^ 2 + y ^ 2))).mp h

theorem sq_le_of_ne_zero (ha : 0 < a) (hy : 0 < y) (hc : 0 < c)
    (van : ∀ u : ℝ, u < a → Φ u = 0) {x : ℝ}
    (hx : Φ (y / (c ^ 2 * (x ^ 2 + y ^ 2))) ≠ 0) :
    x ^ 2 ≤ y / (a * c ^ 2) := by
  have hp : 0 < a * c ^ 2 := by positivity
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg y)) hp.le)
    (mul_le_of_ne_zero hy hc van hx)

theorem eq_zero_of_one_div_lt_sq (ha : 0 < a) (hy : 0 < y) (hc : 0 < c)
    (van : ∀ u : ℝ, u < a → Φ u = 0) (h : 1 / (a * y) < c ^ 2) (x : ℝ) :
    Φ (y / (c ^ 2 * (x ^ 2 + y ^ 2))) = 0 := by
  by_contra hx
  have h₁ : 1 < c ^ 2 * (a * y) := (div_lt_iff₀ (mul_pos ha hy)).mp h
  have h₂ : y < y := calc
    y = 1 * y := (one_mul y).symm
    _ < c ^ 2 * (a * y) * y := mul_lt_mul_of_pos_right h₁ hy
    _ = a * c ^ 2 * y ^ 2 := by ring
    _ ≤ a * c ^ 2 * (x ^ 2 + y ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg x)) (by positivity)
    _ ≤ y := mul_le_of_ne_zero hy hc van hx
  exact (lt_irrefl y) h₂

theorem hasCompactSupport_cutoff (ha : 0 < a) (hy : 0 < y) (hc : 0 < c)
    (van : ∀ u : ℝ, u < a → Φ u = 0) :
    HasCompactSupport (fun x : ℝ => Φ (y / (c ^ 2 * (x ^ 2 + y ^ 2)))) := by
  let r := Real.sqrt (y / (a * c ^ 2))
  refine HasCompactSupport.intro (K := Set.Icc (-r) r) isCompact_Icc ?_
  intro x hx
  by_contra hn
  have h := Real.sqrt_le_sqrt (sq_le_of_ne_zero ha hy hc van hn)
  rw [Real.sqrt_sq_eq_abs] at h
  exact hx (abs_le.mp h)

theorem continuous_cutoff (hy : 0 < y) (hc : 0 < c) (hΦ : Continuous Φ) :
    Continuous (fun x : ℝ => Φ (y / (c ^ 2 * (x ^ 2 + y ^ 2)))) := by
  have hd : Continuous (fun x : ℝ => c ^ 2 * (x ^ 2 + y ^ 2)) := by fun_prop
  have hq : Continuous (fun x : ℝ => y / (c ^ 2 * (x ^ 2 + y ^ 2))) :=
    continuous_const.div hd fun x => ne_of_gt (by positivity : 0 < c ^ 2 * (x ^ 2 + y ^ 2))
  exact hΦ.comp hq

theorem continuous_weight (hy : 0 < y) (hc : 0 < c)
    (hΦ : Continuous Φ) (hR : Continuous R) :
    Continuous (fun x : ℝ => Φ (y / (c ^ 2 * (x ^ 2 + y ^ 2))) * R x) :=
  (continuous_cutoff hy hc hΦ).mul hR

theorem hasCompactSupport_weight (ha : 0 < a) (hy : 0 < y) (hc : 0 < c)
    (van : ∀ u : ℝ, u < a → Φ u = 0) (R : ℝ → ℂ) :
    HasCompactSupport (fun x : ℝ => Φ (y / (c ^ 2 * (x ^ 2 + y ^ 2))) * R x) :=
  (hasCompactSupport_cutoff ha hy hc van).mul_right (f' := R)

#print axioms sq_le_of_ne_zero
#print axioms eq_zero_of_one_div_lt_sq
#print axioms hasCompactSupport_cutoff
#print axioms continuous_cutoff
#print axioms continuous_weight
#print axioms hasCompactSupport_weight

end N03
end R17
end GoldbachBelowTwo.Hydra051.Independent
