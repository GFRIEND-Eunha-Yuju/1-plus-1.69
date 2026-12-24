import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
set_option autoImplicit false
open Set MeasureTheory
namespace R75

theorem ends {a b : ℝ} {g : ℝ → ℂ} (hc : Continuous g) (hs : tsupport g ⊆ Icc a b) :
    g a = 0 ∧ g b = 0 := by
  have closed : IsClosed {x | g x = 0} := isClosed_eq hc continuous_const
  have left : Iio a ⊆ {x | g x = 0} := by
    intro x hx; change g x = 0; by_contra h
    exact (not_lt.mpr (hs (subset_tsupport g h)).1) hx
  have right : Ioi b ⊆ {x | g x = 0} := by
    intro x hx; change g x = 0; by_contra h
    exact (not_lt.mpr (hs (subset_tsupport g h)).2) hx
  have l := closure_minimal left closed
  have r := closure_minimal right closed
  rw [closure_Iio] at l
  rw [closure_Ioi] at r
  exact ⟨l (by simp),r (by simp)⟩

theorem restrict_test {X : ℝ} {g : ℝ → ℂ} (hx : 0 < X) (hc : Continuous g)
    (hs : tsupport g ⊆ Icc X (8*X)) (V : ℝ → ℂ) :
    (∫ x in Ioi (0:ℝ), V x * g x / (x:ℂ)) = ∫ x in X..8*X, V x * g x / (x:ℂ) := by
  have h (x : ℝ) (hn : x ∉ Ioc X (8*X)) : g x = 0 := by
    by_contra hne
    have z := hs (subset_tsupport g hne)
    exact hn ⟨z.1.lt_of_ne (fun e => hne (e ▸ (ends hc hs).1)),z.2⟩
  rw [intervalIntegral.integral_of_le (by linarith : X ≤ 8*X)]
  trans ∫ x : ℝ, V x * g x / (x:ℂ)
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hn; simp [h x (fun e => hn (hx.trans e.1))]
  · symm; apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hn; simp [h x hn]
end R75
