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

namespace G08

attribute [local instance] Incident.fin
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

/-- Extract the common T17 factor. The integral stays inside the finite cusp sum. -/
theorem continuous_eq (A : R7.Level q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    R6.Page.continuous A.J b h n f =
      (1 / (4 * Real.pi) : ℂ) * ∑ j : A.J.ι, ∫ t : ℝ,
        conj (A.J.X t j (h : ℤ)) * A.J.Y t j (if b then -(n : ℤ) else (n : ℤ)) *
          ((Real.sqrt ((h : ℝ) * n) : ℂ) / (Real.cosh (Real.pi * t) : ℂ)) *
          kernel151 b f t := by
  unfold R6.Page.continuous
  rw [← Finset.mul_sum]
  cases b <;> rfl

/-- Absolute integrability and the mixed I,Wq term, with no GRH or trace input. -/
theorem mixed (u : Topa24) (A : R7.Level q) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    (∀ j : A.J.ι, Integrable (fun t : ℝ =>
      conj (A.J.X t j (h : ℤ)) * A.J.Y t j (if b then -(n : ℤ) else (n : ℤ)) *
        ((Real.sqrt ((h : ℝ) * n) : ℂ) / (Real.cosh (Real.pi * t) : ℂ)) *
        kernel151 b f t)) ∧
    R6.Page.continuous A.J b h n f =
      (1 / (4 * Real.pi) : ℂ) * ∑ j : A.J.ι, ∫ t : ℝ,
        conj (A.J.X t j (h : ℤ)) * A.J.Y t j (if b then -(n : ℤ) else (n : ℤ)) *
          ((Real.sqrt ((h : ℝ) * n) : ℂ) / (Real.cosh (Real.pi * t) : ℂ)) *
          kernel151 b f t := by
  refine ⟨?_, continuous_eq A b h n f⟩
  cases b
  · exact F06.waves u A.J false hh hn hf
  · exact F06.waves u A.J true hh hn hf

/-- The positive-frequency specialization, with the J transform at all real t. -/
theorem plus (u : Topa24) (A : R7.Level q)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    (∀ j : A.J.ι, Integrable (fun t : ℝ =>
      conj (A.J.X t j (h : ℤ)) * A.J.Y t j (n : ℤ) *
        ((Real.sqrt ((h : ℝ) * n) : ℂ) / (Real.cosh (Real.pi * t) : ℂ)) *
        kernel151 false f t)) ∧
    R6.Page.continuous A.J false h n f =
      (1 / (4 * Real.pi) : ℂ) * ∑ j : A.J.ι, ∫ t : ℝ,
        conj (A.J.X t j (h : ℤ)) * A.J.Y t j (n : ℤ) *
          ((Real.sqrt ((h : ℝ) * n) : ℂ) / (Real.cosh (Real.pi * t) : ℂ)) *
          kernel151 false f t :=
  mixed u A false hh hn hf

/-- The negative-frequency specialization, with the K transform. -/
theorem minus (u : Topa24) (A : R7.Level q)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    (∀ j : A.J.ι, Integrable (fun t : ℝ =>
      conj (A.J.X t j (h : ℤ)) * A.J.Y t j (-(n : ℤ)) *
        ((Real.sqrt ((h : ℝ) * n) : ℂ) / (Real.cosh (Real.pi * t) : ℂ)) *
        kernel151 true f t)) ∧
    R6.Page.continuous A.J true h n f =
      (1 / (4 * Real.pi) : ℂ) * ∑ j : A.J.ι, ∫ t : ℝ,
        conj (A.J.X t j (h : ℤ)) * A.J.Y t j (-(n : ℤ)) *
          ((Real.sqrt ((h : ℝ) * n) : ℂ) / (Real.cosh (Real.pi * t) : ℂ)) *
          kernel151 true f t :=
  mixed u A true hh hn hf

/-- Rewrite just the continuous contribution in the R9 mixed numerical identity. -/
theorem line_iff (A : R7.Level q) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    R9.Paper.line A b h n f hf ↔
      Geometry17.finiteSide q b h n hf = R9.Paper.M A.S b h n f +
        (1 / (4 * Real.pi) : ℂ) * (∑ j : A.J.ι, ∫ t : ℝ,
          conj (A.J.X t j (h : ℤ)) * A.J.Y t j (if b then -(n : ℤ) else (n : ℤ)) *
            ((Real.sqrt ((h : ℝ) * n) : ℂ) / (Real.cosh (Real.pi * t) : ℂ)) *
            kernel151 b f t) + R9.Paper.H A.H q b h n f := by
  rw [R9.Paper.line, continuous_eq A b h n f]

end G08
end R10
end GoldbachBelowTwo.Hydra051.Independent
