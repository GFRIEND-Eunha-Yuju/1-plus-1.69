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

namespace G05

variable (q : ℕ) [NeZero q] (A : R7.Level q)

/-- Mixed Maass term at (I, Wq). The sign only changes the outgoing frequency
and the transform. Factoring out the real square root is valid for total tsums. -/
theorem M_eq (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (_hf : FoldPairs.test f) :
    R9.Paper.M A.S b h n f =
      (Real.sqrt ((h : ℝ) * n) : ℂ) * ∑' i : ℕ,
        conj (A.S.F.rhoW i 1 h) *
          A.S.F.rhoW i (fricke q (NeZero.pos q)) (if b then -(n : ℤ) else (n : ℤ)) /
          Complex.cosh (Real.pi * A.S.t i) * FullTest.kernel151 b f (A.S.t i) := by
  have idx : Review101.idx b n = if b then -(n : ℤ) else (n : ℤ) := by cases b <;> rfl
  rw [R9.Paper.M, ← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [R6.Sources.wt, idx]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- Positive frequency at Wq, with the J transform including its value at zero. -/
theorem M_plus (h n : ℕ) (f : ℝ → ℂ) (hf : FoldPairs.test f) :
    R9.Paper.M A.S false h n f =
      (Real.sqrt ((h : ℝ) * n) : ℂ) * ∑' i : ℕ,
        conj (A.S.F.rhoW i 1 h) * A.S.F.rhoW i (fricke q (NeZero.pos q)) (n : ℤ) /
          Complex.cosh (Real.pi * A.S.t i) * FullTest.kernel151 false f (A.S.t i) :=
  M_eq q A false h n f hf

/-- Negative frequency at Wq, with the K transform and the same positive scale. -/
theorem M_minus (h n : ℕ) (f : ℝ → ℂ) (hf : FoldPairs.test f) :
    R9.Paper.M A.S true h n f =
      (Real.sqrt ((h : ℝ) * n) : ℂ) * ∑' i : ℕ,
        conj (A.S.F.rhoW i 1 h) * A.S.F.rhoW i (fricke q (NeZero.pos q)) (-(n : ℤ)) /
          Complex.cosh (Real.pi * A.S.t i) * FullTest.kernel151 true f (A.S.t i) :=
  M_eq q A true h n f hf

/-- The prefactor is strictly positive on the original frequency range. -/
theorem sqrt_pos {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    0 < Real.sqrt ((h : ℝ) * n) := by
  positivity

/-- The denominator does not vanish, including at exceptional spectral parameters. -/
theorem cosh_ne (i : ℕ) : Complex.cosh (Real.pi * A.S.t i) ≠ 0 := by
  rw [A.branch, Function.comp_apply]
  exact EKLimit.cosh_ne (EKBlock.strip_spec_pos (A.S.rows.positive i))

#print axioms M_eq
#print axioms M_plus
#print axioms M_minus
#print axioms sqrt_pos
#print axioms cosh_ne

end G05
end R10
end GoldbachBelowTwo.Hydra051.Independent
