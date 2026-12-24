import Bridge75
import R75.Green
/-! A kernel-level route into the article statement. This file proves neither
    Bessel's ODE for the two concrete kernels nor their oscillatory bounds. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 150000
noncomputable section
open Z216.Fold.Print.T17 GoldbachBelowTwo.V7Port.Spectral Set MeasureTheory
namespace GoldbachBelowTwo.Hydra051.Green75

def J (t x : ℝ) : ℂ := 2 * Real.pi * Complex.I / Complex.sinh (Real.pi*(t:ℂ)) *
    (besselJ (2*Complex.I*t) x - besselJ (-(2*Complex.I*t)) x)
def K (t x : ℝ) : ℂ := 8 * Complex.cosh (Real.pi*(t:ℂ)) * besselK (2*Complex.I*t) x

def applyKernel (V g : ℝ → ℂ) := ∫ x in Ioi (0:ℝ), V x * g x / (x:ℂ)

theorem pull (c : ℂ) (V g : ℝ → ℂ) : applyKernel (fun x => c * V x) g = c * applyKernel V g := by
  unfold applyKernel
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by ring)

theorem applyJ (g : ℝ → ℂ) (t : ℝ) : applyKernel (J t) g = tildeJ g t :=
  pull _ (fun x => besselJ (2*Complex.I*t) x - besselJ (-(2*Complex.I*t)) x) g

theorem applyK (g : ℝ → ℂ) (t : ℝ) : applyKernel (K t) g = checkK g t :=
  pull _ (besselK (2*Complex.I*t)) g

/-- The equation and strip estimate are kernel facts, independent of all tests. -/
def Local (s t : ℝ) (V : ℝ → ℂ) : Prop := ∃ W : ℝ → ℂ, ∀ x : ℝ, 0 < x → x ≤ t/2 →
  R75.Equation s t x V W ∧ R75.Strip t x ‖V x‖

def KernelInput : Prop :=
  (∀ t : ℝ, 16 < t → Local 1 t (J t) ∧ Local (-1) t (K t)) ∧
  ∀ X Y : ℝ, 0 < X → 0 < Y → Y < X → ∀ g, Test24 X Y g → ∀ t : ℝ, 0 < t →
    R75.FourierCut Y ‖tildeJ g t‖ ∧ R75.FourierCut Y ‖checkK g t‖

theorem kernel_tail {X Y t s : ℝ} {V g : ℝ → ℂ} (hs : s = 1 ∨ s = -1)
    (hx : 0 < X) (hy : 0 < Y) (hg : Test24 X Y g) (ht : 16 * max X 1 < t)
    (hl : Local s t V) : R75.EulerData X Y t ‖applyKernel V g‖ := by
  obtain ⟨W,h⟩ := hl
  have r (x : ℝ) (hx' : x ∈ Icc X (8*X)) := h x (hx.trans_le hx'.1)
    (by linarith [hx'.2,le_max_left X (1:ℝ)])
  exact R75.ode_tail hs hx hy ht hg.1 hg.2.2.1 hg.2.2.2
    (fun x e => (r x e).1) (fun x e => (r x e).2)

theorem toAnalytic (a : KernelInput) : Bridge75.Analytic75 := by
  intro X Y hx hy hxy g hg t ht
  obtain ⟨j,k⟩ := a.2 X Y hx hy hxy g hg t ht
  refine ⟨⟨j,?_⟩,⟨k,?_⟩⟩
  · intro h
    rw [← applyJ]
    exact kernel_tail (.inl rfl) hx hy hg h (a.1 t (by linarith [le_max_right X (1:ℝ)])).1
  · intro h
    rw [← applyK]
    exact kernel_tail (.inr rfl) hx hy hg h (a.1 t (by linarith [le_max_right X (1:ℝ)])).2

theorem exact_green75 (a : KernelInput) (trace : T17Bridge74.Printed)
    (sieve : Lock72.expect39) (r : Lock72.expect27) (m : Lock72.expectM)
    (h : Lock72.expectH) (g : Audit217.StandardGRH) (k : Lock64.gapExpected) :
    LockTrace60.requested :=
  Bridge75.exact75 (toAnalytic a) trace sieve r m h g k
#print axioms kernel_tail
#print axioms toAnalytic
#print axioms exact_green75
#print exact_green75
end GoldbachBelowTwo.Hydra051.Green75
