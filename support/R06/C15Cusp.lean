import OnlyValue
import B12Audit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R6

namespace C15

/-! # The zeroth mode at a cusp of integral width

All Fourier series below are unconditional sums on ℤ, at one height at a time.
We do not assume smoothness, periodicity or the cuspidality of the form.
-/

variable {F : ℝ → ℂ} {w : ℝ} {c : ℤ → ℂ} {q : ℕ} {f : ℍ → ℂ}

/-- Orthogonality against the constant on the unit interval. -/
theorem integral_mode_ne_zero {m : ℤ} (hm : m ≠ 0) :
    (∫ t in (0 : ℝ)..1, eAdd ((m : ℝ) * t)) = 0 := by
  have hfreq : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (Int.cast_ne_zero.mpr hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
  have he (t : ℝ) :
      eAdd ((m : ℝ) * t) =
        Complex.exp (((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * t) := by
    rw [eAdd, Complex.ofReal_mul, Complex.ofReal_intCast, mul_left_comm, ← mul_assoc]
  simp_rw [he]
  rw [integral_exp_mul_complex hfreq]
  simp [Complex.exp_int_mul_two_pi_mul_I]

/-- An unconditional expansion already implies absolute summability by evaluation at zero. -/
theorem summable_coeff
    (hs : ∀ x : ℝ, HasSum (fun m : ℤ ↦ c m * eAdd ((m : ℝ) * x / w)) (F x)) :
    Summable c := by
  simpa [eAdd] using (hs 0).summable

/-- Uniform majorization by the coefficient norms, independent of the horizontal coordinate. -/
theorem continuous_of_expansion (hc : Summable c)
    (hs : ∀ x : ℝ, HasSum (fun m : ℤ ↦ c m * eAdd ((m : ℝ) * x / w)) (F x)) :
    Continuous F := by
  have he : F = fun x : ℝ ↦ ∑' m : ℤ, c m * eAdd ((m : ℝ) * x / w) :=
    funext fun x ↦ (hs x).tsum_eq.symm
  rw [he]
  refine continuous_tsum (fun m ↦ ?_) hc.norm (fun m x ↦ ?_)
  · unfold eAdd
    fun_prop
  · simp only [norm_mul, Kl.norm_eAdd, mul_one, le_refl]

/-- The period comes from the integral frequencies, even without automorphy. -/
theorem periodic_of_expansion (hw : 0 < w)
    (hs : ∀ x : ℝ, HasSum (fun m : ℤ ↦ c m * eAdd ((m : ℝ) * x / w)) (F x)) :
    Function.Periodic F w := by
  intro x
  rw [← (hs (x + w)).tsum_eq, ← (hs x).tsum_eq]
  apply tsum_congr
  intro m
  rw [mul_add, add_div, mul_div_cancel_right₀ _ hw.ne', Kl.eAdd_add,
    HoloAL.eAdd_intCast, mul_one]

/-- Integrate the normalized expansion. The dominating series is constant in the variable. -/
theorem hasSum_integrals (hc : Summable c)
    (hs : ∀ t : ℝ, HasSum (fun m : ℤ ↦ c m * eAdd ((m : ℝ) * t)) (F t)) :
    HasSum (fun m : ℤ ↦ ∫ t in (0 : ℝ)..1, c m * eAdd ((m : ℝ) * t))
      (∫ t in (0 : ℝ)..1, F t) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun m : ℤ ↦ fun t : ℝ ↦ c m * eAdd ((m : ℝ) * t))
    (fun m _ ↦ ‖c m‖) (fun m ↦ ?_) (fun m ↦ ?_) ?_ intervalIntegrable_const ?_
  · apply Continuous.aestronglyMeasurable
    unfold eAdd
    fun_prop
  · exact Eventually.of_forall fun t _ ↦ by simp [Kl.norm_eAdd]
  · exact Eventually.of_forall fun _ _ ↦ hc.norm
  · exact Eventually.of_forall fun t _ ↦ hs t

/-- The normalized mean is exactly the zeroth Fourier coefficient. -/
theorem scaled_integral_eq_coeff (hw : 0 < w) (hc : Summable c)
    (hs : ∀ x : ℝ, HasSum (fun m : ℤ ↦ c m * eAdd ((m : ℝ) * x / w)) (F x)) :
    (∫ t in (0 : ℝ)..1, F (w * t)) = c 0 := by
  have hn (t : ℝ) : HasSum (fun m : ℤ ↦ c m * eAdd ((m : ℝ) * t)) (F (w * t)) := by
    have e (m : ℤ) : (m : ℝ) * (w * t) / w = m * t := by
      rw [mul_comm w, ← mul_assoc, mul_div_cancel_right₀ _ hw.ne']
    simpa only [e] using hs (w * t)
  rw [← (hasSum_integrals (F := fun t ↦ F (w * t)) hc hn).tsum_eq, tsum_eq_single (0 : ℤ)]
  · simp [eAdd]
  · intro m hm
    rw [intervalIntegral.integral_const_mul, integral_mode_ne_zero hm, mul_zero]

/-- At positive level the vanishing criterion is an equivalence. -/
theorem integral_zero_iff_coeff_zero {d : ℕ} (hq : 0 < q) (hd : 0 < d) (hdq : d ∣ q)
    (hc : Summable c)
    (hs : ∀ x : ℝ, HasSum (fun m : ℤ ↦ c m * eAdd ((m : ℝ) * x / d)) (F x)) :
    (∫ x in (0 : ℝ)..(q : ℝ), F x) = 0 ↔ c 0 = 0 := by
  have hw : 0 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨k, hk⟩ := hdq
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h ↦ by simp [hk, h] at hq
  have e : (q : ℝ) = (k : ℝ) * d := by rw [hk, Nat.cast_mul, mul_comm]
  rw [e, B12.scaled_mean_iff (continuous_of_expansion hc hs)
    (periodic_of_expansion hw hs) hw hkpos 0]
  simp only [add_zero, scaled_integral_eq_coeff hw hc hs]

/-- The exact last field of `IsMaassCuspForm`. Width may depend on the chart,
coefficients on both chart and height. No positive-level assumption is needed. -/
theorem cuspidal_of_fourier
    (hexp : ∀ γ : SL(2, ℤ), ∃ w : ℕ, 0 < w ∧ w ∣ q ∧
      ∀ y : ℝ, ∀ hy : 0 < y, ∃ c : ℤ → ℂ, c 0 = 0 ∧ Summable c ∧
        ∀ x : ℝ, HasSum (fun m : ℤ ↦ c m * eAdd ((m : ℝ) * x / w))
          (f (γ • hpt x y hy))) :
    ∀ γ : SL(2, ℤ), ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0 : ℝ)..(q : ℝ), f (γ • hpt x y hy)) = 0 := by
  intro γ y hy
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp [hq]
  obtain ⟨w, hw, hd, he⟩ := hexp γ
  obtain ⟨c, h0, hc, hs⟩ := he y hy
  exact (integral_zero_iff_coeff_zero (F := fun x ↦ f (γ • hpt x y hy))
    hq hw hd hc hs).mpr h0

/-- Unconditional summation on ℤ suffices without a separate coefficient estimate. -/
theorem cuspidal_of_hasSum
    (hexp : ∀ γ : SL(2, ℤ), ∃ w : ℕ, 0 < w ∧ w ∣ q ∧
      ∀ y : ℝ, ∀ hy : 0 < y, ∃ c : ℤ → ℂ, c 0 = 0 ∧
        ∀ x : ℝ, HasSum (fun m : ℤ ↦ c m * eAdd ((m : ℝ) * x / w))
          (f (γ • hpt x y hy))) :
    ∀ γ : SL(2, ℤ), ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0 : ℝ)..(q : ℝ), f (γ • hpt x y hy)) = 0 := by
  apply cuspidal_of_fourier
  intro γ
  obtain ⟨w, hw, hd, he⟩ := hexp γ
  refine ⟨w, hw, hd, fun y hy ↦ ?_⟩
  obtain ⟨c, h0, hs⟩ := he y hy
  exact ⟨c, h0, summable_coeff (F := fun x ↦ f (γ • hpt x y hy)) hs, hs⟩

#print axioms hasSum_integrals
#print axioms scaled_integral_eq_coeff
#print axioms integral_zero_iff_coeff_zero
#print axioms cuspidal_of_fourier
#print axioms cuspidal_of_hasSum
end C15
end R6
end GoldbachBelowTwo.Hydra051.Independent
