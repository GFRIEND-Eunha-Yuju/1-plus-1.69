import Green75
import EKTransfer051
/-! Supply the Euler system for the actual K kernel on the entire positive ray. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 150000
noncomputable section
open Z216.Fold.Print.T17 GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.KEquation75
open EKLimit

/-- No test-function, strip or size restrictions on the spectral parameter. -/
theorem equation (t : ℝ) : ∃ W : ℝ → ℂ, ∀ x : ℝ, 0 < x →
    R75.Equation (-1) t x (Green75.K t) W := by
  let f := besselK (2 * Complex.I * t)
  let c := 8 * Complex.cosh (Real.pi * (t : ℂ))
  refine ⟨fun x => c * EKLimit.E f x, ?_⟩
  intro x hx
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have df : DifferentiableAt ℝ f x := (besselK_real_hasDerivAt t hx).differentiableAt
  have de : DifferentiableAt ℝ (EKLimit.E f) x :=
    (((hasDerivAt_id' x).ofReal_comp).mul (besselK_real_hasDerivAt_deriv t hx)).differentiableAt
  have he : (x : ℂ)^2 * f x - (x : ℂ) * deriv (EKLimit.E f) x =
      ((4*t^2 : ℝ) : ℂ) * f x := k_eigen t hx
  change HasDerivAt (fun y => c * f y) (c * EKLimit.E f x / (x:ℂ)) x ∧
    HasDerivAt (fun y => c * EKLimit.E f y) (-(R75.pole (-1) t x : ℂ) * (c * f x) / (x:ℂ)) x
  constructor
  · rw [show c * EKLimit.E f x / (x:ℂ) = c * deriv f x by unfold EKLimit.E; field_simp]
    exact df.hasDerivAt.const_mul c
  · have h : -(R75.pole (-1) t x : ℂ) * (c * f x) / (x:ℂ) = c * deriv (EKLimit.E f) x := by
      apply (div_eq_iff hx').2
      unfold R75.pole
      push_cast at he ⊢
      linear_combination c * he
    rw [h]
    exact de.hasDerivAt.const_mul c

/-- K requires only the strip bound and the global transform bound. -/
def Remaining : Prop :=
  (∀ t : ℝ, 16 < t → Green75.Local 1 t (Green75.J t) ∧
     ∀ x : ℝ, 0 < x → x ≤ t/2 → R75.Strip t x ‖Green75.K t x‖) ∧
  ∀ X Y : ℝ, 0 < X → 0 < Y → Y < X → ∀ g, Test24 X Y g → ∀ t : ℝ, 0 < t →
    R75.FourierCut Y ‖tildeJ g t‖ ∧ R75.FourierCut Y ‖checkK g t‖

theorem toKernelInput (a : Remaining) : Green75.KernelInput := by
  refine ⟨?_, a.2⟩
  intro t ht
  obtain ⟨w, hw⟩ := equation t
  exact ⟨(a.1 t ht).1, w, fun x hx hxt => ⟨hw x hx, (a.1 t ht).2 x hx hxt⟩⟩

theorem exact_k75 (a : Remaining) (trace : T17Bridge74.Printed)
    (sieve : Lock72.expect39) (r : Lock72.expect27) (m : Lock72.expectM)
    (h : Lock72.expectH) (g : Audit217.StandardGRH) (k : Lock64.gapExpected) :
    LockTrace60.requested :=
  Green75.exact_green75 (toKernelInput a) trace sieve r m h g k
end GoldbachBelowTwo.Hydra051.KEquation75
