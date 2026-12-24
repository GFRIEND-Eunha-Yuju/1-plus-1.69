import ActualCosets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

open Projective59 SeriesBridge

/-- On the unit circle the characters have the positive phase used in `Fourier`. -/
theorem fourier_one_coe_eAdd (d : ℤ) (x : ℝ) :
    _root_.fourier d (x : AddCircle (1 : ℝ)) = eAdd ((d : ℝ) * x) := by
  rw [fourier_coe_apply, eAdd, Complex.ofReal_one, div_one, Complex.ofReal_mul,
    Complex.ofReal_intCast, mul_assoc (2 * (Real.pi : ℂ) * Complex.I)]

/-- On a period of length one, normalized Haar measure contributes no extra factor. -/
theorem fourierCoeff_one_eAdd (F : AddCircle (1 : ℝ) → ℂ) (d : ℤ) :
    fourierCoeff F d = ∫ u in (0 : ℝ)..1, F u * eAdd (-(d : ℝ) * u) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, div_one, one_smul]
  apply intervalIntegral.integral_congr
  intro u _
  change _root_.fourier (-d) (u : AddCircle (1 : ℝ)) * F u = F u * eAdd (-(d : ℝ) * u)
  rw [fourier_one_coe_eAdd, Int.cast_neg, mul_comm]

/-- Pointwise reconstruction on the real line from the negative-phase integrals.
The conclusion sums over all integer frequencies, including zero. -/
theorem hasSum_eAdd_of_summable {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f 1)
    (hs : Summable (fun d : ℤ ↦ ∫ u in (0 : ℝ)..1, f u * eAdd (-(d : ℝ) * u)))
    (x : ℝ) :
    HasSum (fun d : ℤ ↦ (∫ u in (0 : ℝ)..1, f u * eAdd (-(d : ℝ) * u)) *
      eAdd ((d : ℝ) * x)) (f x) := by
  have hc : Continuous hp.lift := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
    exact hf
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨hp.lift, hc⟩
  have hF (u : ℝ) : F u = f u := hp.lift_coe u
  have hcoeff : fourierCoeff F =
      fun d : ℤ ↦ ∫ u in (0 : ℝ)..1, f u * eAdd (-(d : ℝ) * u) := by
    funext d
    rw [fourierCoeff_one_eAdd]
    simp only [hF]
  have hsum : Summable (fourierCoeff F) := hcoeff.symm ▸ hs
  have h := ContinuousMap.hasSum_apply (hasSum_fourier_series_of_summable hsum)
    (x : AddCircle (1 : ℝ))
  rw [hF] at h
  refine h.congr_fun fun d ↦ ?_
  change _ = fourierCoeff F d * _root_.fourier d (x : AddCircle (1 : ℝ))
  rw [hcoeff, fourier_one_coe_eAdd]

/-- If a table agrees with the horizontal integrals at every positive height, it
reconstructs the original function at every point of the upper half-plane. -/
theorem hasSum_upperLine_of_summable {w : ℍ → ℂ} {A : ℝ → ℤ → ℂ}
    (hc : ∀ k (hk : 0 < k), Continuous (fun x ↦ w (Review208.upperLine k hk x)))
    (hp : ∀ k (hk : 0 < k), Function.Periodic (fun x ↦ w (Review208.upperLine k hk x)) 1)
    (hA : ∀ k (hk : 0 < k) (d : ℤ), A k d =
      ∫ u in (0 : ℝ)..1, w (Review208.upperLine k hk u) * eAdd (-(d : ℝ) * u))
    (hs : ∀ k : ℝ, 0 < k → Summable (A k)) (z : ℍ) :
    HasSum (fun d : ℤ ↦ A z.im d * eAdd ((d : ℝ) * z.re)) (w z) := by
  have hz : Review208.upperLine z.im z.im_pos z.re = z := by
    apply UpperHalfPlane.ext
    exact Complex.re_add_im (z : ℂ)
  have heq : A z.im = fun d : ℤ ↦
      ∫ u in (0 : ℝ)..1, w (Review208.upperLine z.im z.im_pos u) * eAdd (-(d : ℝ) * u) :=
    funext (hA z.im z.im_pos)
  have h := hasSum_eAdd_of_summable (hc z.im z.im_pos) (hp z.im z.im_pos)
    (heq ▸ hs z.im z.im_pos) z.re
  rw [hz] at h
  rw [heq]
  exact h

/-- The two mode evaluations and summability of the actual integrals suffice for
`Fourier`. No values of the integrals at nonpositive heights are required. -/
theorem fourier_of_upperLine_integrals {w : ℍ → ℂ} {t : ℝ} {ρ : ℤ → ℂ} {p r : ℂ}
    (hc : ∀ k (hk : 0 < k), Continuous (fun x ↦ w (Review208.upperLine k hk x)))
    (hp : ∀ k (hk : 0 < k), Function.Periodic (fun x ↦ w (Review208.upperLine k hk x)) 1)
    (hs : ∀ k (hk : 0 < k), Summable (fun d : ℤ ↦
      ∫ u in (0 : ℝ)..1, w (Review208.upperLine k hk u) * eAdd (-(d : ℝ) * u)))
    (hW : ∀ k (hk : 0 < k) (d : ℤ), d ≠ 0 →
      (∫ u in (0 : ℝ)..1, w (Review208.upperLine k hk u) * eAdd (-(d : ℝ) * u)) =
        ρ d * Wzero t k d.natAbs)
    (h0 : ∀ k (hk : 0 < k), (∫ u in (0 : ℝ)..1, w (Review208.upperLine k hk u)) =
      dc (1/2 + (t : ℂ) * Complex.I) (1/2 - (t : ℂ) * Complex.I) p r k) :
    Fourier t w ρ := by
  let A (k : ℝ) (d : ℤ) : ℂ :=
    if hk : 0 < k then
      ∫ u in (0 : ℝ)..1, w (Review208.upperLine k hk u) * eAdd (-(d : ℝ) * u)
    else 0
  have hA (k : ℝ) (hk : 0 < k) (d : ℤ) : A k d =
      ∫ u in (0 : ℝ)..1, w (Review208.upperLine k hk u) * eAdd (-(d : ℝ) * u) :=
    dite_eq_left hk
  refine ⟨A, p, r, hasSum_upperLine_of_summable hc hp hA ?_, ?_, ?_⟩
  · intro k hk
    rw [funext (hA k hk)]
    exact hs k hk
  · intro k hk d hd
    exact (hA k hk d).trans (hW k hk d hd)
  · intro k hk
    rw [hA k hk, ← h0 k hk]
    simp [eAdd]

#print axioms fourier_one_coe_eAdd
#print axioms fourierCoeff_one_eAdd
#print axioms hasSum_eAdd_of_summable
#print axioms hasSum_upperLine_of_summable
#print axioms fourier_of_upperLine_integrals
end GoldbachBelowTwo.Hydra051.Independent
