import Wave9
import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace F09

variable {F g : ℂ → ℂ} {z : ℂ} {a : ℝ}

/-- The real Hessian of a composite, evaluated on one direction twice. -/
theorem chain (hF : ContDiffAt ℝ 2 F (g z)) (hg : ContDiffAt ℝ 2 g z) (v : ℂ) :
    iteratedFDeriv ℝ 2 (F ∘ g) z ![v,v] =
      fderiv ℝ F (g z) (iteratedFDeriv ℝ 2 g z ![v,v]) +
      iteratedFDeriv ℝ 2 F (g z) ![fderiv ℝ g z v, fderiv ℝ g z v] := by
  have dg := hg.differentiableAt (by norm_num)
  have dF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have dv : DifferentiableAt ℝ (fun w => fderiv ℝ g w v) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.clm_apply
      (differentiableAt_const v)
  have e : (fun w => fderiv ℝ (F ∘ g) w v) =ᶠ[𝓝 z]
      (fun w => ((fderiv ℝ F) ∘ g) w (fderiv ℝ g w v)) := by
    filter_upwards [hg.eventually (by simp),
      hg.continuousAt.eventually (hF.eventually (by simp))] with w hw hwF
    rw [fderiv_comp w (hwF.differentiableAt (by norm_num)) (hw.differentiableAt (by norm_num))]
    rfl
  rw [C3.second_apply (hF.comp z hg), e.fderiv_eq, fderiv_clm_apply (dF.comp z dg) dv,
    fderiv_comp z dF dg, C3.second_apply hg, iteratedFDeriv_two_apply]
  rfl

/-- A complex multiplier contributes its squared modulus to the real trace. -/
theorem rotate (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (d : ℂ) :
    B d d + B (Complex.I * d) (Complex.I * d) =
      (Complex.normSq d : ℂ) * (B 1 1 + B Complex.I Complex.I) := by
  have expand (w : ℂ) : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im w).symm
  have e (w : ℂ) : B w w =
      B (w.re • (1 : ℂ) + w.im • Complex.I) (w.re • (1 : ℂ) + w.im • Complex.I) := by
    rw [← expand]
  rw [e d, e (Complex.I * d)]
  simp only [Complex.I_mul_re, Complex.I_mul_im, map_add, map_smul,
    add_apply, smul_apply]
  simp only [Complex.real_smul,
    Complex.normSq_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- Euclidean trace under holomorphic pullback, including at critical points. -/
theorem conformal (hF : ContDiffAt ℝ 2 F (g z)) (hg : AnalyticAt ℂ g z) :
    iteratedFDeriv ℝ 2 (F ∘ g) z ![1,1] +
      iteratedFDeriv ℝ 2 (F ∘ g) z ![Complex.I,Complex.I] =
    (Complex.normSq (deriv g z) : ℂ) *
      (iteratedFDeriv ℝ 2 F (g z) ![1,1] +
        iteratedFDeriv ℝ 2 F (g z) ![Complex.I,Complex.I]) := by
  have h := hg.harmonicAt
  have harm := h.2.eq_of_nhds
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at harm
  change iteratedFDeriv ℝ 2 g z ![1,1] +
    iteratedFDeriv ℝ 2 g z ![Complex.I,Complex.I] = 0 at harm
  have D (v : ℂ) : fderiv ℝ g z v = v * deriv g z := by
    rw [hg.differentiableAt.fderiv_restrictScalars ℝ]
    exact fderiv_eq_smul_deriv v
  rw [chain hF h.1, chain hF h.1, add_add_add_comm, ← map_add, harm, map_zero, zero_add,
    D, D, one_mul]
  simp only [iteratedFDeriv_two_apply]
  exact rotate (fderiv ℝ (fderiv ℝ F) (g z)) (deriv g z)

/-- Total extension used by the project. All derivative claims stay in the upper half-plane. -/
def mob (σ : SL2R) (z : ℂ) : ℂ := ↑(σ • UpperHalfPlane.ofComplex z)

theorem mob_deriv (σ : SL2R) (hz : 0 < z.im) :
    HasDerivAt (mob σ)
      (1 / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ σ) z ^ 2) z := by
  have h := (UpperHalfPlane.hasStrictDerivAt_smul
    (g := Matrix.SpecialLinearGroup.mapGL ℝ σ) (by simp) (⟨z,hz⟩ : ℍ)).hasDerivAt
  rw [show (Matrix.SpecialLinearGroup.mapGL ℝ σ).val.det = 1 by simp, Complex.ofReal_one] at h
  exact h

theorem mob_analytic (σ : SL2R) (hz : 0 < z.im) : AnalyticAt ℂ (mob σ) z := by
  have h : DifferentiableOn ℂ (mob σ) D18.U :=
    fun _ hw => (mob_deriv σ hw).differentiableAt.differentiableWithinAt
  exact h.analyticAt (D18.openU.mem_nhds hz)

theorem mob_height (σ : SL2R) (hz : 0 < z.im) :
    (mob σ z).im ^ 2 = z.im ^ 2 * Complex.normSq (deriv (mob σ) z) := by
  rw [(mob_deriv σ hz).deriv, Complex.normSq_div, map_one, map_pow]
  change (σ • UpperHalfPlane.ofComplex z).im ^ 2 = _
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, MulAction.compHom_smul_def,
    UpperHalfPlane.im_smul_eq_div_normSq, Matrix.SpecialLinearGroup.det_mapGL,
    Units.val_one, abs_one, one_mul, div_pow, ← mul_div_assoc, mul_one]
  rfl

/-- The weight-zero hyperbolic Laplacian commutes with every real unimodular action. -/
theorem laplacian_mob (σ : SL2R) (hz : 0 < z.im)
    (hF : ContDiffAt ℝ 2 F (mob σ z)) :
    laplacian (F ∘ mob σ) z = laplacian F (mob σ z) := by
  have e : ((mob σ z).im : ℂ) ^ 2 =
      (z.im : ℂ) ^ 2 * (Complex.normSq (deriv (mob σ) z) : ℂ) := by
    exact_mod_cast mob_height σ hz
  unfold laplacian
  rw [conformal hF (mob_analytic σ hz), e]
  ring

theorem move (h : SmoothEigen a F) (σ : SL2R) :
    SmoothEigen a (fun z => F ↑(σ • UpperHalfPlane.ofComplex z)) := by
  have im (w : ℂ) : 0 < (mob σ w).im := (σ • UpperHalfPlane.ofComplex w).im_pos
  have sm (w : ℂ) : ContDiffAt ℝ ∞ F (mob σ w) :=
    h.sm.contDiffAt (D18.openU.mem_nhds (im w))
  change SmoothEigen a (F ∘ mob σ)
  constructor
  · intro w hw
    exact ((sm w).comp w ((mob_analytic σ hw).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
  · intro w hw
    rw [laplacian_mob σ hw ((sm w).of_le (by simp))]
    exact h.eig _ (im w)

end F09
end R9
end GoldbachBelowTwo.Hydra051.Independent
