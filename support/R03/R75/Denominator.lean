import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
set_option autoImplicit false
noncomputable section
namespace R75
/-- The two choices s=1 and s=-1 stand for the J and K equations. -/
def pole (s t x : ℝ) := 4*t^2 + s*x^2
def slope (s t x : ℝ) := (2*s*x^2)/pole s t x
def h0 (s t x : ℝ) := 1 / pole s t x
def h1 (s t x : ℝ) := -slope s t x / pole s t x
def h2 (s t x : ℝ) := (2*(slope s t x)^2 - 2*slope s t x) / pole s t x

theorem pole_bounds {s t x : ℝ} (hs : s = 1 ∨ s = -1) (ht : 0 < t) (hx : 0 ≤ x)
    (hxt : x ≤ t/2) : t^2 ≤ pole s t x ∧ |slope s t x| ≤ 1 := by
  have hsq : x^2 ≤ (t/2)^2 := by gcongr
  have h : t^2 ≤ pole s t x := by unfold pole; rcases hs with rfl|rfl <;> nlinarith
  have hp : 0 < pole s t x := (sq_pos_of_pos ht).trans_le h
  refine ⟨h,?_⟩
  rw [slope,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  apply le_trans _ h
  rw [abs_le]
  rcases hs with rfl|rfl <;> constructor <;> nlinarith

theorem reciprocal {s t x : ℝ} (hs : s = 1 ∨ s = -1) (ht : 0 < t) (hx : 0 ≤ x)
    (hxt : x ≤ t/2) : |h0 s t x| ≤ 8/t^2 ∧ |h1 s t x| ≤ 8/t^2 ∧ |h2 s t x| ≤ 8/t^2 := by
  obtain ⟨hp,ha⟩ := pole_bounds hs ht hx hxt
  have pos := (sq_pos_of_pos ht).trans_le hp
  have bound (a : ℝ) (h : |a| ≤ 8) : |a / pole s t x| ≤ 8/t^2 := by
    rw [abs_div,abs_of_pos pos]; gcongr
  refine ⟨bound _ (by norm_num),bound _ (by rw [abs_neg]; linarith),bound _ ?_⟩
  have hs2 : (slope s t x)^2 ≤ 1 := by nlinarith [sq_abs (slope s t x),abs_nonneg (slope s t x)]
  rw [abs_le] at ha ⊢
  constructor <;> nlinarith
end R75
