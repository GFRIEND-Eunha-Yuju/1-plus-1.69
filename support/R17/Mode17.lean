import Bruhat17
import N04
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

namespace Bruhat
open Orbital R10.Kuz
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

theorem mass : (∫ x : ℝ, N12.η x) = 1 := by
  rw [← N02.unfold_int N12.smooth_η.continuous N12.compact_η 0]
  simp [N12.periodize_η]

theorem exact_value (q : ℕ) [NeZero q] (w b : Bool) (hh : 0 < h) (hn : 0 < n)
    (hf : FoldPairs.test f) (x : ℝ) :
    value q w b h n f N12.η x * eAdd (-(signed b n:ℝ)*x) =
      TwoCusps.geometric q w b h n f := by
  rw [wave_eq,Orbital.pointwise (good q w hh hn hf N12.smooth_η.continuous N12.compact_η),
    ← geo]
  refine tsum_congr fun c => ?_
  rw [← phase_sum,← tsum_mul_right]
  refine tsum_congr fun p => ?_
  unfold piece profile
  have z : (∑' k : ℤ, N12.η (x + k + p.val.2/c.val)) = 1 := by
    refine Eq.trans ?_ (N12.periodize_η (x+p.val.2/c.val))
    exact tsum_congr fun k => congrArg N12.η (by ring)
  rw [tsum_mul_left,z,mul_one]

theorem pure (q : ℕ) [NeZero q] (w b : Bool) (hh : 0 < h) (hn : 0 < n)
    (hf : FoldPairs.test f) (x : ℝ) :
    value q w b h n f N12.η x =
      TwoCusps.geometric q w b h n f * eAdd ((signed b n:ℝ)*x) := by
  rw [← exact_value q w b hh hn hf x,mul_assoc,← Kl.eAdd_add,neg_mul,neg_add_cancel]
  simp [eAdd]

theorem all_frequencies (q : ℕ) [NeZero q] (w b : Bool) (hh : 0 < h) (hn : 0 < n)
    (hf : FoldPairs.test f) (j : ℤ) :
    (∫ x in (0:ℝ)..1, value q w b h n f N12.η x * eAdd (-(j:ℝ)*x)) =
      if signed b n = j then TwoCusps.geometric q w b h n f else 0 := by
  simp_rw [pure q w b hh hn hf,mul_assoc]
  rw [intervalIntegral.integral_const_mul,N04.delta]
  split <;> simp

#print axioms mass
#print axioms pure
#print axioms all_frequencies
end Bruhat
end R17
end GoldbachBelowTwo.Hydra051.Independent
