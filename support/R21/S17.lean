import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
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
namespace R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace Cell17
open scoped FourierTransform

def twist (A B : ℝ) (P : ℝ → ℝ → ℂ) (z : ℝ) : ℂ :=
  𝓕 (P z) ((B * Real.exp (4 * z) - A) / (2 * Real.pi))

def D (Y b : ℝ) (P : ℝ → ℝ → ℂ) (z v : ℝ) : ℂ :=
  (Y : ℂ) * deriv (fun t ↦ P t v) z -
    ((4 * b * Real.exp (4 * z) * v : ℝ) : ℂ) * Complex.I * P z v

/-- Real differentiation on a fixed compact interval, from joint C¹ regularity. -/
theorem hasDerivAt_integral_Icc (a b : ℝ) {F : ℝ → ℝ → ℂ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (z : ℝ) :
    HasDerivAt (fun t ↦ ∫ v in Icc a b, F t v)
      (∫ v in Icc a b, deriv (fun t ↦ F t v) z) z := by
  have hK : IsCompact (Icc a b) := isCompact_Icc
  have hf : ContDiffOn ℝ 1 (Function.uncurry F) (univ ×ˢ Icc a b) := hF.contDiffOn
  have hd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := F)
    (x₀ := z) univ_mem hK hK.measure_ne_top (Subset.refl _) hf
  have hc : ContinuousOn (Function.uncurry fun t v ↦ fderiv ℝ (fun x ↦ F x v) t)
      (univ ×ˢ Icc a b) := (hf.fderiv_left isOpen_univ (n := 0)).continuousOn
  have hi : IntegrableOn (fun v ↦ fderiv ℝ (fun x ↦ F x v) z) (Icc a b) :=
    (hc.uncurry_left z (mem_univ z)).integrableOn_compact hK
  have hd' := hasFDerivAt_iff_hasDerivAt.mp hd
  rw [ContinuousLinearMap.integral_apply hi] at hd'
  exact hd'

theorem D_support (Y b : ℝ) {P : ℝ → ℝ → ℂ}
    (h0 : ∀ z v, 1 ≤ |v| → P z v = 0) (z v : ℝ) (hv : 1 ≤ |v|) :
    D Y b P z v = 0 := by
  have he : (fun t ↦ P t v) = (fun _ : ℝ ↦ (0 : ℂ)) := funext fun t ↦ h0 t v hv
  simp [D, he, h0 z v hv]

private def phase (A B z v : ℝ) : ℂ :=
  Complex.exp (((A - B * Real.exp (4 * z)) * v : ℝ) * Complex.I)

private theorem twist_eq_Icc (A B : ℝ) {P : ℝ → ℝ → ℂ}
    (h0 : ∀ z v, 1 ≤ |v| → P z v = 0) (z : ℝ) :
    twist A B P z = ∫ v in Icc (-1 : ℝ) 1, phase A B z v * P z v := by
  rw [twist, Real.fourier_real_eq_integral_exp_smul]
  trans ∫ v : ℝ, phase A B z v * P z v
  · refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have he : -2 * Real.pi * v * ((B * Real.exp (4 * z) - A) / (2 * Real.pi)) =
        (A - B * Real.exp (4 * z)) * v := by
      field_simp [Real.pi_ne_zero]
      ring
    simp only [he, smul_eq_mul, phase]
  · symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    have h : 1 ≤ |v| := le_of_not_gt fun h ↦ hv (abs_le.mp h.le)
    rw [h0 z v h, mul_zero]

private theorem phase_mul_deriv (A B Y : ℝ) {P : ℝ → ℝ → ℂ}
    (hP : ContDiff ℝ ∞ (Function.uncurry P)) (z v : ℝ) :
    (Y : ℂ) * deriv (fun t ↦ phase A B t v * P t v) z =
      phase A B z v * D Y (Y * B) P z v := by
  have hp : Differentiable ℝ (fun t ↦ P t v) :=
    (hP.differentiable (by simp)).comp (f := fun t : ℝ ↦ (t, v)) (by fun_prop)
  have hExp := ((hasDerivAt_id' z).const_mul (4 : ℝ)).exp
  have hArg := ((hExp.const_mul B).const_sub A).mul_const v
  have he := hArg.ofReal_comp.mul_const Complex.I
  have hd := he.cexp.mul (hp z).hasDerivAt
  unfold phase D
  erw [hd.deriv]
  push_cast
  ring

private theorem hasDerivAt_twist_aux (A B : ℝ) {P : ℝ → ℝ → ℂ}
    (hP : ContDiff ℝ ∞ (Function.uncurry P))
    (h0 : ∀ z v, 1 ≤ |v| → P z v = 0) (z : ℝ) :
    HasDerivAt (twist A B P)
      (∫ v in Icc (-1 : ℝ) 1, deriv (fun t ↦ phase A B t v * P t v) z) z := by
  rw [show twist A B P = _ from funext (twist_eq_Icc A B h0)]
  apply hasDerivAt_integral_Icc (-1) 1 (F := fun t v ↦ phase A B t v * P t v)
  apply ContDiff.mul _ (hP.of_le (by simp))
  change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ phase A B p.1 p.2)
  unfold phase
  apply ContDiff.cexp
  refine ContDiff.mul ?_ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp
    (f := fun p : ℝ × ℝ ↦ (A - B * Real.exp (4 * p.1)) * p.2) (by fun_prop)

/-- The scalar weight also scales the frequency coefficient in the amplitude derivative. -/
theorem mul_deriv_twist (A B Y : ℝ) {P : ℝ → ℝ → ℂ}
    (hP : ContDiff ℝ ∞ (Function.uncurry P))
    (h0 : ∀ z v, 1 ≤ |v| → P z v = 0) (z : ℝ) :
    (Y : ℂ) * deriv (twist A B P) z = twist A B (D Y (Y * B) P) z := by
  rw [(hasDerivAt_twist_aux A B hP h0 z).deriv, ← integral_const_mul,
    twist_eq_Icc A B (D_support Y (Y * B) h0)]
  exact integral_congr_ae (Eventually.of_forall (phase_mul_deriv A B Y hP z))

theorem hasDerivAt_twist (A B : ℝ) {P : ℝ → ℝ → ℂ}
    (hP : ContDiff ℝ ∞ (Function.uncurry P))
    (h0 : ∀ z v, 1 ≤ |v| → P z v = 0) (z : ℝ) :
    HasDerivAt (twist A B P) (twist A B (D 1 B P) z) z := by
  have he : deriv (twist A B P) z = twist A B (D 1 B P) z := by
    simpa only [Complex.ofReal_one, one_mul] using mul_deriv_twist A B 1 hP h0 z
  rw [← he]
  exact (hasDerivAt_twist_aux A B hP h0 z).differentiableAt.hasDerivAt

#print axioms hasDerivAt_integral_Icc
#print axioms D_support
#print axioms twist_eq_Icc
#print axioms phase_mul_deriv
#print axioms hasDerivAt_twist_aux
#print axioms mul_deriv_twist
#print axioms hasDerivAt_twist

end Cell17
end R21
end GoldbachBelowTwo.Hydra051.Independent
