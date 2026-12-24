import N19
import K18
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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Truncated
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Kuz R10.Journal Pairing ClassicalSeries
attribute [local instance] Incident.fin
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

def row (C : Spatial.CuspBasis q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) (i : ℕ) :=
  (conj (C.rows.coeff 1 i h) * C.rows.coeff (TwoCusps.chart q w) i (Kuz.signed b n) / 4) /
    Complex.cosh (Real.pi * spec (C.ev i)) * Kuz.transform b f (spec (C.ev i))

theorem summable_row (C : Spatial.CuspBasis q) (s : R7.Published.Sieve)
    (w b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Summable (row C w b h n f) := by
  have eq (i : ℕ) : row C w b h n f i =
      conj (H17.X C i h) * H17.coeff C (TwoCusps.chart q w) i (Kuz.signed b n) *
        H17.weight C (Kuz.transform b f) i := by
    rw [row,N19.product_div_four C w b hh hn i]
    simp only [H17.X,H17.coeff,H17.weight,H17.abs_signed,Int.natAbs_natCast,
      map_mul,Complex.conj_ofReal,Real.sqrt_mul (Nat.cast_nonneg h),Complex.ofReal_mul,
      div_eq_mul_inv]
    ring
  cases w
  · exact (K18.summable C Proven.topa s b h n hf).congr fun i => (eq i).symm
  · exact (H17.summable_transform C Proven.topa s b h n hf).congr fun i => (eq i).symm

theorem limit_discrete (C : Spatial.CuspBasis q) (s : R7.Published.Sieve)
    (w b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (fun N => ∑ i ∈ Finset.range N, row C w b h n f i)
      atTop (𝓝 (TwoCusps.discrete C w b h n f)) := by
  rw [← N19.discreteK_eq C w b hh hn f]
  exact (summable_row C s w b hh hn hf).hasSum.tendsto_sum_nat

#print axioms limit_discrete
end Truncated
end R17
end GoldbachBelowTwo.Hydra051.Independent
