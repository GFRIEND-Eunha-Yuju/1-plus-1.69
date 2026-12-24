import FrontR25
import Front23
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
namespace R26
open R25
open R24
open R23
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

namespace Lemma19

/-- The mixed-time scattering quotient is bounded also on the diagonal,
where division by zero in ℂ gives zero. -/
theorem lip_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (Φ : ι → ι → ℝ → ℂ) (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (j k : ι) (t s : ℝ)
    (hu : (∑ l, Φ j l t * conj (Φ k l t)) = if j = k then (1 : ℂ) else 0)
    (hb : ∀ l, ‖Φ j l t‖ ≤ B)
    (hl : ∀ l, ‖Φ k l t - Φ k l s‖ ≤ L * |t - s|) :
    ‖((if j = k then (1 : ℂ) else 0) - (∑ l, Φ j l t * conj (Φ k l s))) /
      (((t - s : ℝ) : ℂ) * Complex.I)‖ ≤ (Fintype.card ι : ℝ) * B * L := by
  by_cases hts : t = s
  · subst s
    rw [sub_self, Complex.ofReal_zero, zero_mul, div_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) hL
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hts))).2
  rw [← hu, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _l : ι, B * (L * |t - s|) := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← mul_sub, ← map_sub, norm_mul, Complex.norm_conj]
      exact mul_le_mul (hb l) (hl l) (norm_nonneg _) hB
    _ = (Fintype.card ι : ℝ) * B * L * |t - s| := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

#print axioms lip_bound

end Lemma19
end R26
end GoldbachBelowTwo.Hydra051.Independent
