import Direct7
import E04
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
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace E14

/-- At ε = 1/2 the endpoint cost is bounded by the error term of Discrete27. -/
private theorem spike_cost {q n : ℕ} [NeZero q] (hn : 1 ≤ n) {V : ℝ} (hV : 1 ≤ V) :
    ((n : ℝ) / 2) ^ (1 + (1 / 2 : ℝ)) / q ≤
      ((q : ℝ) * n * V) * Real.sqrt (q.gcd n) * Real.sqrt n / q := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqr : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hg : 1 ≤ Real.sqrt (q.gcd n) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast (show 1 ≤ q.gcd n from Nat.gcd_pos_of_pos_left n hq)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
  calc
    _ ≤ (n : ℝ) ^ (1 + (1 / 2 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hnr]) (by norm_num)
    _ = (n : ℝ) * Real.sqrt n := by rw [Real.rpow_add hnr, Real.rpow_one, Real.sqrt_eq_rpow]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact (le_mul_of_one_le_left hnr.le hqr).trans
        ((le_mul_of_one_le_right (by positivity) hV).trans
          (le_mul_of_one_le_right (by positivity) hg))

/-- The published sieve gives the first discrete moment bound for every Bare basis. -/
theorem discrete27 (s : R7.Published.Sieve) :
    ∀ (q : ℕ) [NeZero q], ∀ S : Bare q, Independent.Discrete27 q S.F := by
  obtain ⟨M, hM, bound⟩ := E04.signed_spike s (ε := 1 / 2) (by norm_num)
  intro q hq S
  obtain ⟨H, _⟩ := R6.holomorphic (q := q)
  refine ⟨M, hM.le, ?_⟩
  intro b n hn V hV I cut
  have hI : I = mc17 (S.base H).discrete V := by
    ext i
    exact (cut i).trans (mc17_iff (S.base H).discrete ((S.base H).pos i) hV).symm
  subst I
  refine le_trans (le_of_eq ?_) ((bound q S H b n hn V hV).trans ?_)
  · apply Finset.sum_congr rfl
    intro i _
    rw [(B4.cosh_weight (a := S.F.ev i) (S.rows.positive i)).1, div_eq_mul_inv, inv_inv]
    ring
  · exact mul_le_mul_of_nonneg_left
      (add_le_add_right (spike_cost (q := q) hn hV) _) hM.le

#check @discrete27
#print axioms discrete27
end E14
end R8
end GoldbachBelowTwo.Hydra051.Independent
