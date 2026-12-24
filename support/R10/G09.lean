import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G09

/-- Read a signed mode at a single height depending only on the eigenvalue and frequency.
The value zero outside the range of the recovery theorem is a convention. -/
def coeff (f : ℍ → ℂ) (a : ℝ) (n : ℤ) : ℂ :=
  if h : 0 < a ∧ n ≠ 0 then
    let y := (R9.F11.nonzero h.1 h.2).choose
    R9.slice (f ∘ UpperHalfPlane.ofComplex) n y / R9.radial a n y
  else 0

variable {f : ℍ → ℂ} {a y : ℝ} {n : ℤ} {r : ℤ → ℂ} {t : ℂ}

/-- The slice identity holds even at a zero of the radial factor. -/
theorem slice_eq_mul (ha : 0 < a) (ht : 1/4 + t ^ 2 = (a : ℂ))
    (hf : B9.Fourier t r f) (hn : n ≠ 0) (hy : 0 < y) :
    R9.slice (f ∘ UpperHalfPlane.ofComplex) n y = r n * R9.radial a n y := by
  have hs := B9.sym_of_fourier ht hf
  have e := extract (a := mode150 a r y) (v := fun x ↦ f (Review200.PrintedRaw.line y hy x))
    (fun x _ ↦ by simpa only [sub_zero] using (hs y hy).hasSum (hs.abs ha hy) x) n
  have line_eq (x : ℝ) : R9.atXY (f ∘ UpperHalfPlane.ofComplex) x y =
      f (Review200.PrintedRaw.line y hy x) :=
    congrArg f (UpperHalfPlane.ofComplex_apply (Review200.PrintedRaw.line y hy x))
  simp only [R9.slice, line_eq]
  simpa only [mode150, ite_eq_right hn, R9.radial] using e

/-- A single paired expansion suffices, with either choice of spectral parameter. -/
theorem eq_coeff (ha : 0 < a) (ht : 1/4 + t ^ 2 = (a : ℂ))
    (hf : B9.Fourier t r f) (hn : n ≠ 0) : r n = coeff f a n := by
  rw [coeff, dite_eq_left (And.intro ha hn)]
  obtain ⟨hy, hw⟩ := (R9.F11.nonzero ha hn).choose_spec
  exact (eq_div_iff hw).mpr (slice_eq_mul ha ht hf hn hy).symm

variable {q : ℕ} [NeZero q]

/-- Recover the stored coefficient in any normalized chart, for both signs of n. -/
theorem rhoW_eq_coeff (A : R7.Level q) (σ : SL2R) (hσ : IsScalingMatrix q σ)
    (i : ℕ) {n : ℤ} (hn : n ≠ 0) :
    A.S.F.rhoW i σ n = coeff (fun z ↦ A.S.F.form i (σ • z)) (A.S.F.ev i) n :=
  eq_coeff (A.S.rows.positive i) (A.S.eig i) (A.spatial σ hσ i) hn

/-- The same quotient works at every positive height with nonzero denominator. -/
theorem rhoW_eq_integral (A : R7.Level q) (σ : SL2R) (hσ : IsScalingMatrix q σ)
    (i : ℕ) {n : ℤ} (hn : n ≠ 0) (hy : 0 < y) (hw : R9.radial (A.S.F.ev i) n y ≠ 0) :
    A.S.F.rhoW i σ n =
      (∫ x in (0 : ℝ)..1, A.S.F.form i (σ • hpt x y hy) * eAdd (-(n : ℝ) * x)) /
        R9.radial (A.S.F.ev i) n y := by
  apply (eq_div_iff hw).mpr
  have e := slice_eq_mul (A.S.rows.positive i) (A.S.eig i) (A.spatial σ hσ i) hn hy
  simpa only [R9.slice, fun x ↦ R9.F18.atXY_hpt (fun z ↦ A.S.F.form i (σ • z)) x y hy]
    using e.symm

#print axioms coeff
#print axioms slice_eq_mul
#print axioms eq_coeff
#print axioms rhoW_eq_coeff
#print axioms rhoW_eq_integral

end G09
end R10
end GoldbachBelowTwo.Hydra051.Independent
