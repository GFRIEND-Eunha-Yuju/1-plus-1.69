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


namespace F08

/-- Differentiation commutes with translation by one on the entire real line. -/
private lemma periodic_deriv {f : ℝ → ℂ} (hp : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  have eq : (fun t ↦ f (t + 1)) = f := funext hp
  intro x
  rw [← deriv_comp_add_const f 1 x, eq]

/-- The logarithmic derivative of the negative Fourier phase, with its sign. -/
private def phaseRate (n : ℤ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℝ)) : ℂ)

private lemma phase_deriv (n : ℤ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ eAdd (-(n : ℝ) * t))
      (eAdd (-(n : ℝ) * x) * phaseRate n) x := by
  have h : HasDerivAt (fun t : ℝ ↦ -(n : ℝ) * t) (-(n : ℝ)) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-(n : ℝ))
  exact (h.ofReal_comp.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp

private lemma phaseRate_sq (n : ℤ) : phaseRate n ^ 2 = -(frequency n : ℂ) ^ 2 := by
  have hs : ((n.natAbs : ℝ) : ℂ) ^ 2 = ((n : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
    apply congrArg Complex.ofReal
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun k : ℤ ↦ (k : ℝ)) (Int.natAbs_sq n)
  simp only [phaseRate, frequency, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_pow, neg_sq, Complex.I_sq, hs]
  ring

/-- One integration by parts with the integer Fourier phase on a full period. -/
private lemma parts {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1)
    (n : ℤ) :
    (∫ x in (0 : ℝ)..1, deriv f x * eAdd (-(n : ℝ) * x)) =
      -((∫ x in (0 : ℝ)..1, f x * eAdd (-(n : ℝ) * x)) * phaseRate n) := by
  let w (x : ℝ) := eAdd (-(n : ℝ) * x)
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun x ↦
    (phase_deriv n x).continuousAt
  have hw10 : w 1 = w 0 := by
    have h1 : w 1 = 1 := by
      simpa only [w, mul_one, Int.cast_neg] using HoloAL.eAdd_intCast (-n)
    have h0 : w 0 = 1 := by
      simpa only [w, mul_zero, Int.cast_zero] using HoloAL.eAdd_intCast 0
    exact h1.trans h0.symm
  have hf10 : f 1 = f 0 := by simpa only [zero_add] using hp 0
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hf
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 1) (u := f) (u' := deriv f) (v := w) (v' := fun x ↦ w x * phaseRate n)
    (fun x _ ↦ (hd x).hasDerivAt) (fun x _ ↦ phase_deriv n x)
    (hd'.continuous.intervalIntegrable _ _)
    ((hw.mul continuous_const).intervalIntegrable _ _)
  rw [hw10, hf10, sub_self, zero_sub] at ibp
  simp_rw [← mul_assoc, intervalIntegral.integral_mul_const] at ibp
  exact (neg_eq_iff_eq_neg.mp ibp.symm)

/-- The horizontal second derivative multiplies each slice by minus the squared frequency. -/
theorem horizontal {a : ℝ} {F : ℂ → ℂ} (h : ModeData a F) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, deriv (deriv (fun s ↦ atXY F s y)) x * eAdd (-(n : ℝ) * x)) =
      -(frequency n : ℂ) ^ 2 * slice F n y := by
  let f (s : ℝ) := atXY F s y
  have hf : ContDiff ℝ ∞ f := by
    exact h.sm.comp_contDiff (f := fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * Complex.I)
      (Complex.ofRealCLM.contDiff.add contDiff_const) (fun s ↦ by simpa using hy)
  have hp : Function.Periodic f 1 := fun x ↦ h.per x y hy
  change (∫ x in (0 : ℝ)..1, deriv (deriv f) x * eAdd (-(n : ℝ) * x)) =
    -(frequency n : ℂ) ^ 2 * (∫ x in (0 : ℝ)..1, f x * eAdd (-(n : ℝ) * x))
  rw [parts (contDiff_infty_iff_deriv.mp hf).2 (periodic_deriv hp) n, parts hf hp n,
    ← phaseRate_sq]
  ring

#print axioms horizontal

end F08
end R9
end GoldbachBelowTwo.Hydra051.Independent
