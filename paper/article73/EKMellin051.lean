import RaySum051
import Bessel200

/-! # The real Mellin tail for the actual radial K kernel

`Review200.bessel_mellin` evaluates the project kernel at twice the argument.
Undo that dilation, then absorb the square root into the Mellin parameter.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory Filter Set GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.FoldPairs.RaySum
open Calibration.Split Calibration.GammaRay

/-- Remove the dilation `y ↦ 2*y` in both the convergence and the integral identity.
The only cancellation is by a nonzero power of two, not by a Gamma factor. -/
theorem hasMellin_besselK {ν s : ℂ} (hs : |ν.re| < s.re) :
    HasMellin (besselK ν) s ((2 : ℂ) ^ (s - 2) *
      (Complex.Gamma ((s + ν) / 2) * Complex.Gamma ((s - ν) / 2))) := by
  obtain ⟨hi, he⟩ := Review200.bessel_mellin hs
  have hp : (0 : ℝ) < 2 := two_pos
  refine ⟨(MellinConvergent.comp_mul_left (f := besselK ν) hp).mp hi, ?_⟩
  rw [mellin_comp_mul_left (besselK ν) s hp, smul_eq_mul, Complex.ofReal_ofNat,
    Complex.cpow_neg] at he
  have hn : (2 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero)
  calc
    _ = (2 : ℂ) ^ s * (Complex.Gamma ((s + ν) / 2) * Complex.Gamma ((s - ν) / 2) / 4) := by
      rw [← he, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    _ = _ := by rw [Complex.cpow_sub s 2 two_ne_zero, Complex.cpow_two]; ring

/-- The square-root shift is an equivalence on the positive integration domain.
There is no assertion about the complex square root on the negative real axis. -/
theorem hasMellin_radial_iff (k : ℝ → ℂ) (s A : ℂ) :
    HasMellin (radial k) s A ↔ HasMellin k (s + 1 / 2) A := by
  have he : EqOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • radial k u)
      (fun u : ℝ ↦ (u : ℂ) ^ (s + 1 / 2 - 1) • k u) (Ioi 0) := by
    intro u hu
    have hp : 0 < u := hu
    simp only [radial, smul_eq_mul, Real.sqrt_eq_rpow, Complex.ofReal_cpow hp.le,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hp.ne'),
      show s - 1 + 1 / 2 = s + 1 / 2 - 1 by ring]
  unfold HasMellin MellinConvergent mellin
  rw [integrableOn_congr_fun he measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi he]

/-- The exact `B₀` normalization at every real point in the open convergence range. -/
theorem hasMellin_radial_besselK {ν : ℂ} {x : ℝ} (hx : |ν.re| < x + 1 / 2) :
    HasMellin (radial (besselK ν)) x (B₀ (1 / 2 + ν) (1 / 2 - ν) x) := by
  rw [hasMellin_radial_iff, B₀, G, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rw [show (x : ℂ) - 3 / 2 = x + (1 / 2 : ℂ) - 2 by ring,
    ← add_assoc (x : ℂ) (1 / 2) ν, ← add_sub_assoc (x : ℂ) (1 / 2) ν]
  apply hasMellin_besselK
  simpa only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.one_re] using hx

/-- The kernel input to `RaySum.transforms`, for arbitrary complex order. -/
theorem radialTail_besselK (ν : ℂ) :
    RadialTail (besselK ν) (1 / 2 + ν) (1 / 2 - ν) := by
  unfold RadialTail
  filter_upwards [eventually_gt_atTop (|ν.re| - 1 / 2)] with x hx
  exact hasMellin_radial_besselK (sub_lt_iff_lt_add.mp hx)

#print axioms Review200.bessel_mellin
#print axioms radialTail_besselK

end GoldbachBelowTwo.Hydra051.FoldPairs.RaySum
