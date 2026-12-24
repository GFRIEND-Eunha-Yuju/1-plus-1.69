import FullZero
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

variable {q : ℕ} [NeZero q]


namespace FullTest
open Z216.Fold.Print (realLine)
open Z216.Fold.Print.T17.LocalJ
variable {f : ℝ → ℂ}

/-- The page 151 weight-zero Bessel transforms. At zero use the order
derivative of the antisymmetric numerator on the whole positive axis. -/
def kernel151 (b : Bool) (f : ℝ → ℂ) (t : ℂ) : ℂ :=
  if b then 8 * Complex.cosh (Real.pi*t) *
    ∫ x in Set.Ioi (0:ℝ), besselK (2*Complex.I*t) x * f x / (x:ℂ)
  else if t = 0 then
    -4 * deriv (fun w : ℂ => ∫ x in Ioi (0:ℝ),
      (besselJ w x - besselJ (-w) x) * f x / (x : ℂ)) 0
  else 2 * Real.pi * Complex.I / Complex.sinh (Real.pi*t) *
    ∫ x in Set.Ioi (0:ℝ), (besselJ (2*Complex.I*t) x - besselJ (-(2*Complex.I*t)) x) * f x / (x:ℂ)

theorem kernel_eq (hf : FoldPairs.test f) (b : Bool) (t : ℂ) :
    kernel151 b f t = transform b f (realLine false f 0) t := by
  have e : (fun w : ℂ => ∫ x in Ioi (0:ℝ),
      (besselJ w x - besselJ (-w) x) * f x / (x : ℂ)) = numeratorFull f :=
    funext (on_supportFull hf)
  rw [kernel151,transform,actual_zeroFull hf,e]
  rfl

theorem cont_zero (hf : FoldPairs.test f) : ContinuousAt (kernel151 false f) 0 := by
  apply continuousAt_iff_punctured_nhds.mpr
  simp only [show kernel151 false f = transform false f (realLine false f 0) from
    funext (kernel_eq hf false)]
  have val : transform false f (realLine false f 0) 0 = value0Full f := by
    simp [transform,actual_zeroFull hf]
  rw [val]
  exact complex_zeroFull hf _

theorem kernel_even (b : Bool) (f : ℝ → ℂ) (t : ℂ) :
    kernel151 b f (-t) = kernel151 b f t := by
  cases b
  · by_cases ht : t = 0
    · simp [ht]
    simp only [kernel151,Bool.false_eq_true,↓reduceIte,neg_eq_zero,ht,mul_neg,
      Complex.sinh_neg,neg_neg,div_neg]
    have a (x : ℝ) :
        (besselJ (-(2*Complex.I*t)) x - besselJ (2*Complex.I*t) x) * f x / (x:ℂ) =
      -((besselJ (2*Complex.I*t) x - besselJ (-(2*Complex.I*t)) x) * f x / (x:ℂ)) := by ring
    simp only [a,integral_neg,neg_mul_neg]
  · simp [kernel151,Review207.Scalar216.besselK_even]

theorem parameter_eq (hf : FoldPairs.test f) (b : Bool) {x : ℝ} {t : ℂ}
    (h : 1/4 + t ^ 2 = (x:ℂ)) :
    Complex.cosh (Real.pi*t) = Complex.cosh (Real.pi*spec x) ∧
    kernel151 b f t = transform b f (realLine false f 0) (spec x) := by
  have hs : t ^ 2 = spec x ^ 2 := add_left_cancel (h.trans (spec_sq x).symm)
  rw [← kernel_eq hf]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h'|h' <;> simp [h',kernel_even]

theorem ae_value (hf : FoldPairs.test f) (b : Bool) :
    (fun t : ℝ => kernel151 b f t) =ᵐ[volume] Scalar208.kernel b f := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht
  exact (kernel_eq hf b t).trans (real_transform b f _ (Or.inl ht))

#print axioms kernel_eq
#print axioms kernel_even
#print axioms cont_zero
#print axioms parameter_eq
end FullTest
end GoldbachBelowTwo.Hydra051.Independent
