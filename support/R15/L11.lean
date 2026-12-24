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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace L11
open WitnessMove Paper39 P39

/-- The right endpoint of the half-open band picks out exactly one coefficient. -/
theorem sum_delta (n : ℕ) (hn : 0 < n) (f : ℕ → ℂ) :
    (∑ j ∈ dyadic ((n : ℝ) / 2), (if j = n then (1 : ℂ) else 0) * f j) = f n := by
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have mem : n ∈ dyadic ((n : ℝ) / 2) := by
    rw [dyadic_ends n (show 1 / 2 ≤ (n : ℝ) / 2 by linarith)]
    constructor <;> linarith
  rw [Finset.sum_eq_single_of_mem n mem]
  · simp
  · intro j _ hj
    simp [hj]

/-- At infinity the single-frequency G17 Maass sum equals four times the Maass
    diagonal in R9.Original.Point, with the full closed spectral window. -/
theorem maass_diagonal (D : R9.Original.Bases) (q : ℕ) [NeZero q]
    (N : ℕ) (hN : 1 ≤ N) (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ (D q).rows.cut N, ((Complex.cosh (Real.pi * spec ((D q).rows.ev i)))⁻¹).re *
      ‖∑ j ∈ dyadic ((n : ℝ) / 2),
        (if j = n then (1 : ℂ) else 0) * (D q).rows.coeff 1 i j‖ ^ 2) =
    4 * (∑ i ∈ mc17 ((D.atQ q).S.base (D.atQ q).H).discrete N,
      (n : ℝ) * ‖(D.atQ q).S.F.rhoW i 1 n‖ ^ 2 /
        (Complex.cosh (Real.pi * (D.atQ q).S.t i)).re) := by
  have ev : (D.atQ q).S.F.ev = (D q).ev := (R10.G15.level_data (D q)).1
  have param (i : ℕ) : (D.atQ q).S.t i = spec ((D q).ev i) :=
    (congrFun (D.atQ q).branch i).trans (congrArg spec (congrFun ev i))
  have cut : (D q).rows.cut N = mc17 ((D.atQ q).S.base (D.atQ q).H).discrete N := by
    ext i
    rw [R9.F02.mem_window _ _ (show 1 ≤ (N : ℝ) by exact_mod_cast hN), param i]
    exact Set.Finite.mem_toFinset _
  refine (R10.G17.maass_eq D q 1 ((D q).rows.cut N) ((n : ℝ) / 2)
    (fun j ↦ if j = n then 1 else 0)).trans ?_
  rw [cut, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [param i, sum_delta n hn, ← mul_div_assoc, mul_comm (4 : ℝ)]
  apply congrArg (fun x : ℝ ↦ x / (Complex.cosh (Real.pi * spec ((D q).ev i))).re)
  simpa only [Spatial.priceCoeff, Int.natAbs_natCast] using
    (div_eq_iff (by norm_num : (4 : ℝ) ≠ 0)).mp
      (R10.G15.normalization ((D.atQ q).S.F.rhoW i 1) n)

#print axioms sum_delta
#print axioms maass_diagonal
end L11
end R15
end GoldbachBelowTwo.Hydra051.Independent
