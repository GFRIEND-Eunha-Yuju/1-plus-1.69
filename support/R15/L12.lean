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

namespace L12
open Paper39 WitnessMove P39

/-- The ordinary Fourier moment and the holomorphic part of the point sum
at the same cutoff. The form family need not satisfy a basis hypothesis. -/
theorem qMoment_eq_point (H : HolData) (F : Maa) (T : ℝ) (n : ℕ) (hn : 0 < n) :
    B5.qMoment H ⌊T⌋₊ n = 4 * Real.pi *
      (∑ i ∈ hc17 (table F H) T, ((i.1.val - 1).factorial : ℝ) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (H.form i.1.val i.2)) /
          holoScale i.1.val n‖ ^ 2 * n) := by
  refine (G16.diagonal H ⌊T⌋₊ hn).symm.trans ?_
  rw [← G14.third_sum T n F H, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hr, he⟩ := Finset.mem_filter.mp hk
  have hk2 := (Finset.mem_Icc.mp hr).1
  obtain ⟨j, hj⟩ := he
  have hpow : k / 2 * 2 = k - 1 + 1 := by omega
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
      ((n : ℝ) * ‖bhmRho72 k n (H.form k i)‖ ^ 2) =
    4 * Real.pi * (((k - 1).factorial : ℝ) *
      ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (H.form k i)) / holoScale k n‖ ^ 2 * n)
  rw [bhmRho72_scale, psiQ, Int.toNat_natCast, R12.Hol.atI, norm_mul, mul_pow _ _ 2,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    ← pow_mul, hpow, pow_succ]
  field_simp

/-- At infinity the test concentrated on the closed right endpoint selects
the point diagonal, including for nonintegral weight cutoffs. -/
theorem holSum_delta_real (H : HolData) (F : Maa) (T : ℝ) (hT : 1 ≤ T)
    (n : ℕ) (hn : 0 < n) :
    holSum H (P39.slashCoeff H 1) T ((n : ℝ) / 2) (fun j ↦ if j = n then 1 else 0) =
      4 * Real.pi *
        (∑ i ∈ hc17 (table F H) T, ((i.1.val - 1).factorial : ℝ) *
          ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (H.form i.1.val i.2)) /
            holoScale i.1.val n‖ ^ 2 * n) := by
  have hfloor : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by simpa using hT)
  have ht : 1 ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast hfloor
  rw [← qMoment_eq_point H F T n hn, ← B5.spike_eq H ⌊T⌋₊ hn,
    G17.hol_eq hT, G17.hol_eq ht, Nat.floor_natCast]
  rfl

/-- The exact holomorphic diagonal in R9.Original.Point at natural height. -/
theorem holSum_delta (H : HolData) (F : Maa) (N : ℕ) (hN : 1 ≤ N)
    (n : ℕ) (hn : 0 < n) :
    holSum H (P39.slashCoeff H 1) N ((n : ℝ) / 2) (fun j ↦ if j = n then 1 else 0) =
      4 * Real.pi *
        (∑ i ∈ hc17 (table F H) N, ((i.1.val - 1).factorial : ℝ) *
          ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (H.form i.1.val i.2)) /
            holoScale i.1.val n‖ ^ 2 * n) :=
  holSum_delta_real H F N (by exact_mod_cast hN) n hn

#print axioms qMoment_eq_point
#print axioms holSum_delta_real
#print axioms holSum_delta
end L12
end R15
end GoldbachBelowTwo.Hydra051.Independent
