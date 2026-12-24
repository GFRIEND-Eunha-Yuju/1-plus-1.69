import Finish22
import Push21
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
namespace R23
open R22
open R21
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

namespace Part04

/-- A real spectral eigenvalue makes the Whittaker kernel real at every real argument. -/
theorem realKernel {t : ℂ} {a : ℝ} (he : 1 / 4 + t ^ 2 = (a : ℂ)) (y : ℝ) :
    conj (W0 (Complex.I * t) y) = W0 (Complex.I * t) y := by
  have hs : conj t ^ 2 = t ^ 2 := by
    have hc := congrArg (starRingEnd ℂ) he
    simp only [map_add, map_div₀, map_one, map_ofNat, map_pow, Complex.conj_ofReal] at hc
    exact add_left_cancel (hc.trans he.symm)
  unfold W0 besselK
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with ht | ht <;>
    simp only [map_mul, Complex.conj_ofReal, ← Complex.cosh_conj, Complex.conj_I, ht,
      neg_mul, mul_neg, neg_neg, Complex.cosh_neg]

#print axioms realKernel

end Part04
end R23
end GoldbachBelowTwo.Hydra051.Independent
