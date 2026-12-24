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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace M10
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase

variable {h n : ℕ} {f g : ℝ → ℂ}

/-- Use K12's summable family in the identity chart, whose scale is one. -/
private theorem geo_terms (q : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    TwoCusps.geometric q false b h n f = ∑' d, K12.term q b h n f d := by
  change (∑' d : R8.E11.Moduli q,
    kloosterman h (Kuz.signed b n) d.val / (d.val : ℂ) *
      f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / d.val)) = _
  refine tsum_congr fun d ↦ ?_
  simp only [K12.term, K12.coeff, H09.L, Nat.cast_one, Real.sqrt_one, mul_one,
    Complex.ofReal_natCast, div_eq_mul_inv, mul_assoc]

theorem geo_add (q : ℕ) [NeZero q] (b : Bool)
    (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    TwoCusps.geometric q false b h n (f + g) =
      TwoCusps.geometric q false b h n f + TwoCusps.geometric q false b h n g := by
  rw [geo_terms]
  refine Eq.trans ?_ ((K12.term_sum q b h n hf).add (K12.term_sum q b h n hg)).tsum_eq
  refine tsum_congr fun d ↦ ?_
  simp only [K12.term, H09.L, Pi.add_apply, mul_add]

theorem geo_smul (q : ℕ) [NeZero q] (b : Bool)
    (a : ℂ) (hf : FoldPairs.test f) :
    TwoCusps.geometric q false b h n (a • f) =
      a * TwoCusps.geometric q false b h n f := by
  rw [geo_terms]
  refine Eq.trans ?_ ((K12.term_sum q b h n hf).mul_left a).tsum_eq
  refine tsum_congr fun d ↦ ?_
  simp only [K12.term, H09.L, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm _ a, mul_left_comm _ a]

theorem geo_unit (q : ℕ) [NeZero q] (b : Bool)
    (c : R8.E11.Moduli q)
    (hc : ∀ d : R8.E11.Moduli q,
      f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / d.val) = if d = c then 1 else 0) :
    TwoCusps.geometric q false b h n f =
      kloosterman h (Kuz.signed b n) c.val / (c.val : ℂ) := by
  rw [geo_terms, tsum_eq_single c]
  · simp only [K12.term, K12.coeff, H09.L, Nat.cast_one, Real.sqrt_one, mul_one,
      Complex.ofReal_natCast, hc c, ite_true]
    rw [div_eq_mul_inv]
  · intro d hd
    simp only [K12.term, H09.L, Nat.cast_one, Real.sqrt_one, mul_one, hc d,
      hd, ite_false, mul_zero]

#print axioms geo_add
#print axioms geo_smul
#print axioms geo_unit
end M10
end R16
end GoldbachBelowTwo.Hydra051.Independent
