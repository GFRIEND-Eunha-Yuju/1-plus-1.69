import EKEuler051
import EKDeriv051
import EKParts051
import EKTail051

/-! From the V7 defining integral to the eigen-equation and two transfers.
The kernel is differentiated only on the open positive ray. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open MeasureTheory Set Filter Topology GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.EKLimit
open FoldPairs

private theorem moment_balance (t : ℝ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * kMoment t 1 x + (x : ℂ)^2 * kMoment t 2 x -
      (x : ℂ)^2 * kMoment t 0 x = (2 * Complex.I * t)^2 * besselK (2 * Complex.I * t) x := by
  have h0 := (kSlice_integrable t 0 hx).integrable.const_mul ((x : ℂ)^2)
  have h1 := (kSlice_integrable t 1 hx).integrable.const_mul (x : ℂ)
  have h2 := (kSlice_integrable t 2 hx).integrable.const_mul ((x : ℂ)^2)
  have h12 : IntegrableOn (fun u => (x:ℂ) * kSlice t 1 x u + (x:ℂ)^2 * kSlice t 2 x u) (Ioi (0:ℝ)) := h1.add h2
  unfold kMoment
  rw [← besselK_parts hx t, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h1 h2, ← integral_sub h12 h0]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  have hs : Real.sinh u ^ 2 = Real.cosh u ^ 2 - 1 := by
    linarith only [Real.cosh_sq_sub_sinh_sq u]
  simp only [kSlice, hs]
  push_cast
  ring

/-- The sign of the eigenvalue comes from i² and from the minus in `P`. -/
theorem k_eigen (t : ℝ) {x : ℝ} (hx : 0 < x) :
    P (besselK (2 * Complex.I * t)) x = ((4*t^2 : ℝ) : ℂ) * besselK (2 * Complex.I * t) x := by
  have hloc : E (besselK (2 * Complex.I * t)) =ᶠ[𝓝 x]
      fun y : ℝ => (y:ℂ) * kMoment t 1 y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [E, ← kMoment_zero, (kMoment_hasDerivAt t 0 hy).deriv]
  have hd := (((hasDerivAt_id' x).ofReal_comp).mul (kMoment_hasDerivAt t 1 hx)).congr_of_eventuallyEq hloc
  have hh := moment_balance t hx
  rw [kMoment_zero] at hh
  rw [show (2 * Complex.I * (t:ℂ))^2 = -((4*t^2 : ℝ) : ℂ) by
    push_cast; rw [mul_pow, mul_pow, Complex.I_sq]; ring] at hh
  rw [P, E, hd.deriv]
  simp only [Complex.ofReal_one, one_mul, Nat.reduceAdd]
  linear_combination -hh

/-- The one remaining factor 1/x is incorporated in the test, not the kernel. -/
def twiceTest (b : ℝ) (k : ℕ) (x : ℝ) : ℂ := P (P (EKTest.u b k)) x / (x:ℂ)

theorem twiceTest_continuous (b : ℝ) (k : ℕ) : ContinuousOn (twiceTest b k) (Ioi 0) :=
  (test_P (test_P (EKTest.test_u b k))).1.continuous.continuousOn.div
    Complex.continuous_ofReal.continuousOn (fun _ hx => Complex.ofReal_ne_zero.mpr (ne_of_gt hx))

theorem twice_pairing (b : ℝ) (k : ℕ) (t : ℝ) : tailPairing b (twiceTest b) k t := by
  have ht := EKTest.test_u b k
  have hg := besselK_real_contDiffOn t
  have he := fun x (hx : x ∈ Ioi (0 : ℝ)) => k_eigen t hx
  have h1 := integral_mul_P_of_eigen ht hg he
  have h2 := integral_mul_P_of_eigen (test_P ht) hg he
  unfold tailPairing negK
  simp_rw [tailKernel_complex, twiceTest, mul_assoc (Complex.cosh _), ← mul_div_assoc (besselK _ _)]
  rw [integral_const_mul, h2, h1, Complex.ofReal_pow]
  ring
end GoldbachBelowTwo.Hydra051.EKLimit
