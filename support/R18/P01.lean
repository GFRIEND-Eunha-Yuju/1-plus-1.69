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
namespace R18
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
namespace P01

variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

/-- The summand inside the tsum in R17.Printed.row, in its printed order. -/
def term (C : Spatial.CuspBasis q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) (i : ℕ) : ℂ :=
  conj (Fiber.rho C 1 i h) *
    Fiber.rho C (TwoCusps.chart q w) i (Kuz.signed b n) *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / Complex.cosh (Real.pi * spec (C.ev i))) *
      Kuz.transform b f (spec (C.ev i))

theorem term_eq (C : Spatial.CuspBasis q) (w b : Bool)
    (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) (i : ℕ) :
    term C w b h n f i = R17.Truncated.row C w b h n f i := by
  rw [term, R17.Truncated.row, R17.N19.product_div_four C w b hh hn i,
    ← mul_div_assoc, mul_comm _ (Real.sqrt ((h:ℝ)*n) : ℂ)]

/-- D instantiates DI. The resulting sieve applies to every C at level q. -/
theorem limit (D : Original.Bases) (s : R17.Anchor.DI)
    (C : Spatial.CuspBasis q) (w b : Bool) (hh : 0 < h) (hn : 0 < n)
    (hf : FoldPairs.test f) :
    Tendsto (fun N => ∑ i ∈ Finset.range N, term C w b h n f i)
      atTop (𝓝 (R17.Printed.row C w b h n f)) := by
  have sv := R15.Rotate.sieve D ((R15.Rotate.theorem2 D).mp (s D))
  have hs : Summable (term C w b h n f) :=
    (R17.Truncated.summable_row C sv w b hh hn hf).congr
      (fun i => (term_eq C w b hh hn f i).symm)
  exact hs.hasSum.tendsto_sum_nat

end P01
end R18
end GoldbachBelowTwo.Hydra051.Independent
