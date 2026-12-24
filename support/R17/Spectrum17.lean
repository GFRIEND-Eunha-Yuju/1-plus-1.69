import Integral17
import Maass17
import N20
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


def partialSum (D : Original.Bases) (q : ℕ) [NeZero q] (w b : Bool)
    (h n : ℕ) (f : ℝ → ℂ) (N : ℕ) : ℂ :=
  (∑ i ∈ Finset.range N, row (D q) w b h n f i) +
    (1/(16*Real.pi):ℂ) * (∫ t in window N, pairK (classicalFamily q) w b h n f (fun _ => 1) t) +
    ∑ j ∈ Finset.range N, N20.weightTerm q (D.atQ q).H w b h n f (2*j+2)

def spectral (D : Original.Bases) (q : ℕ) [NeZero q] (w b : Bool)
    (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  TwoCusps.discrete (D q) w b h n f +
    (1/(16*Real.pi):ℂ) * (∫ t : ℝ, pairK (classicalFamily q) w b h n f (fun _ => 1) t) +
      TwoCusps.regular q (D.atQ q).H w b h n f

theorem limit (D : Original.Bases) (s : Rotate.Infinity D) (q : ℕ) [NeZero q]
    (w b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (partialSum D q w b h n f) atTop (𝓝 (spectral D q w b h n f)) :=
  ((limit_discrete (D q) (Rotate.sieve D s) w b hh hn hf).add
    ((limit_integral (classicalFamily q) w b h n hf).const_mul (1/(16*Real.pi):ℂ))).add
    (N20.tendsto_regular (q:=q) D s w b hh hn hf)

#print axioms limit
end Truncated
end R17
end GoldbachBelowTwo.Hydra051.Independent
