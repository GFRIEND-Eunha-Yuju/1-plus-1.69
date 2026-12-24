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

namespace L16
open Paper39 WitnessMove P39

/-- The original Maass estimate tested only at positive natural heights. -/
def MaassNat (D : R9.Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q], ∀ T : ℕ, 1 ≤ T →
    ∀ m : ℕ, 1 ≤ m →
      let A := D.atQ q
      (∑ i ∈ mc17 (A.S.base A.H).discrete T, (m : ℝ) * ‖A.S.F.rhoW i 1 m‖ ^ 2 /
        (Complex.cosh (Real.pi * A.S.t i)).re) ≤
        C * ((q : ℝ) * T * m) ^ ε * (T : ℝ) ^ 2 * (m : ℝ) ^ (2 * (7/64) : ℝ)

/-- Every contribution is nonnegative, including those at exceptional parameters. -/
theorem summand_nonneg {q : ℕ} [NeZero q] (A : R7.Level q) (m i : ℕ) :
    0 ≤ (m : ℝ) * ‖A.S.F.rhoW i 1 m‖ ^ 2 / (Complex.cosh (Real.pi * A.S.t i)).re := by
  have hd : 0 < (Complex.cosh (Real.pi * A.S.t i)).re := by
    rw [R6.Sources.cosh_param]
    exact B3.denominator_pos ((A.S.base A.H).pos i)
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _)) hd.le

/-- Increasing the closed window can only increase its Maass mass. -/
theorem window_mono {q : ℕ} [NeZero q] (A : R7.Level q) (m : ℕ)
    {T U : ℝ} (hT : 1 ≤ T) (hTU : T ≤ U) :
    (∑ i ∈ mc17 (A.S.base A.H).discrete T, (m : ℝ) * ‖A.S.F.rhoW i 1 m‖ ^ 2 /
      (Complex.cosh (Real.pi * A.S.t i)).re) ≤
    ∑ i ∈ mc17 (A.S.base A.H).discrete U, (m : ℝ) * ‖A.S.F.rhoW i 1 m‖ ^ 2 /
      (Complex.cosh (Real.pi * A.S.t i)).re := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    apply (R9.F02.mem_window A.S A.H (hT.trans hTU) i).mpr
    exact ((R9.F02.mem_window A.S A.H hT i).mp hi).trans hTU
  · exact fun i _ _ ↦ summand_nonneg A m i

/-- Rounding up costs at most the factor 2^(2+ε), uniformly in q and m. -/
theorem ceil_cost (q m : ℕ) {ε C T : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hT : 1 ≤ T) :
    C * ((q : ℝ) * ⌈T⌉₊ * m) ^ ε * (⌈T⌉₊ : ℝ) ^ 2 * (m : ℝ) ^ (2 * (7/64) : ℝ) ≤
      (C * (2 : ℝ) ^ (2 + ε)) * ((q : ℝ) * T * m) ^ ε * T ^ 2 *
        (m : ℝ) ^ (2 * (7/64) : ℝ) := by
  have ht := one_pos.trans_le hT
  have hc : (⌈T⌉₊ : ℝ) ≤ 2 * T := by linarith [Nat.ceil_lt_add_one ht.le]
  have hbase : (q : ℝ) * ⌈T⌉₊ * m ≤ 2 * ((q : ℝ) * T * m) := by
    calc
      _ ≤ (q : ℝ) * (2 * T) * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg q))
          (Nat.cast_nonneg m)
      _ = _ := by ring
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ C * (2 * ((q : ℝ) * T * m)) ^ ε * (2 * T) ^ 2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hε.le) hC)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2) 2 ε, Real.rpow_two, mul_pow]
      ring

variable (D : R9.Original.Bases)

/-- Restricting to natural heights preserves the constant. -/
theorem maassNat_of_maass (h : R9.Original.Maass D) : MaassNat D := by
  intro ε hε
  obtain ⟨C, bound⟩ := h ε hε
  refine ⟨C, ?_⟩
  intro q hq T hT m hm
  exact bound q T (by exact_mod_cast hT) m hm

/-- The natural-height estimate implies the full real-height estimate for the same bases. -/
theorem maass_of_maassNat (h : MaassNat D) : R9.Original.Maass D := by
  intro ε hε
  obtain ⟨C, bound⟩ := h ε hε
  have hC : 0 ≤ C := by
    have h1 := bound 1 1 le_rfl 1 le_rfl
    have h0 := (Finset.sum_nonneg (fun i _ ↦ summand_nonneg (D.atQ 1) 1 i)).trans h1
    simpa only [Nat.cast_one, one_mul, Real.one_rpow, one_pow, mul_one] using h0
  refine ⟨C * (2 : ℝ) ^ (2 + ε), ?_⟩
  intro q hq T hT m hm
  have hN : 1 ≤ ⌈T⌉₊ := Nat.ceil_pos.mpr (one_pos.trans_le hT)
  exact (window_mono (D.atQ q) m hT (Nat.le_ceil T)).trans
    ((bound q ⌈T⌉₊ hN m hm).trans (ceil_cost q m hε hC hT))

/-- Natural heights suffice for the original Maass estimate. -/
theorem maass_iff_maassNat : R9.Original.Maass D ↔ MaassNat D :=
  ⟨maassNat_of_maass D, maass_of_maassNat D⟩

#print axioms summand_nonneg
#print axioms window_mono
#print axioms ceil_cost
#print axioms maassNat_of_maass
#print axioms maass_of_maassNat
#print axioms maass_iff_maassNat
end L16
end R15
end GoldbachBelowTwo.Hydra051.Independent
