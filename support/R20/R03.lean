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
namespace R20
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

namespace R03

/-- The negative sign in the arctangent gives the positive imaginary coefficient. -/
theorem cosh_arctan_phase {p : ℝ} (hp : 0 < p) (d v : ℝ) :
    -(Real.sqrt (p ^ 2 + d ^ 2) : ℂ) *
        Complex.cosh ((v : ℂ) + Real.arctan (-d / p) * Complex.I) =
      -(p : ℂ) * Real.cosh v + Complex.I * d * Real.sinh v := by
  have hr : Real.sqrt (p ^ 2 + d ^ 2) = p * Real.sqrt (1 + (-d / p) ^ 2) := by
    have he : p ^ 2 + d ^ 2 = p ^ 2 * (1 + (-d / p) ^ 2) := by
      field_simp
    rw [he, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]
  have hq : 0 < Real.sqrt (1 + (-d / p) ^ 2) := by positivity
  have hc : Real.sqrt (p ^ 2 + d ^ 2) * Real.cos (Real.arctan (-d / p)) = p := by
    rw [hr, Real.cos_arctan]
    field_simp
  have hs : Real.sqrt (p ^ 2 + d ^ 2) * Real.sin (Real.arctan (-d / p)) = -d := by
    rw [hr, Real.sin_arctan]
    field_simp
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  calc
    _ = -((Real.sqrt (p ^ 2 + d ^ 2) : ℂ) * Real.cos (Real.arctan (-d / p))) * Real.cosh v -
          Complex.I * ((Real.sqrt (p ^ 2 + d ^ 2) : ℂ) * Real.sin (Real.arctan (-d / p))) *
            Real.sinh v := by ring
    _ = _ := by
      rw [← Complex.ofReal_mul, hc, ← Complex.ofReal_mul, hs, Complex.ofReal_neg]
      ring

/-- A single angle in the open strip works for every real argument. -/
theorem exists_cosh_phase {p : ℝ} (hp : 0 < p) (d : ℝ) :
    ∃ θ : ℝ, |θ| < Real.pi / 2 ∧ ∀ v : ℝ,
      -(Real.sqrt (p ^ 2 + d ^ 2) : ℂ) * Complex.cosh ((v : ℂ) + θ * Complex.I) =
        -(p : ℂ) * Real.cosh v + Complex.I * d * Real.sinh v :=
  ⟨Real.arctan (-d / p), abs_lt.mpr (Real.arctan_mem_Ioo _), cosh_arctan_phase hp d⟩

/-- Exponentiating preserves the identity with the same choice of angle. -/
theorem exists_exp_phase {p : ℝ} (hp : 0 < p) (d : ℝ) :
    ∃ θ : ℝ, |θ| < Real.pi / 2 ∧ ∀ v : ℝ,
      Complex.exp (-(Real.sqrt (p ^ 2 + d ^ 2) : ℂ) *
        Complex.cosh ((v : ℂ) + θ * Complex.I)) =
      Complex.exp (-(p : ℂ) * Real.cosh v + Complex.I * d * Real.sinh v) := by
  obtain ⟨θ, hθ, h⟩ := exists_cosh_phase hp d
  exact ⟨θ, hθ, fun v ↦ congrArg Complex.exp (h v)⟩

#print axioms cosh_arctan_phase
#print axioms exists_cosh_phase
#print axioms exists_exp_phase

end R03
end R20
end GoldbachBelowTwo.Hydra051.Independent
