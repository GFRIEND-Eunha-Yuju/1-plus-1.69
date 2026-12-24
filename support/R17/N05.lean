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

namespace N05

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open Reverse64.Phase

variable (q : ℕ) [NeZero q] (w : Bool)

/-- In either chart each modulus has a unique positive integer index
bounded by the modulus itself. -/
private theorem indices :
    ∃ (T : Set ℕ) (e : T ≃ modulusSet q 1 (R13.TwoCusps.chart q w)),
      ∀ c : T, 1 ≤ (c.val : ℝ) ∧ (c.val : ℝ) ≤ (e c).val := by
  cases w with
  | false =>
    refine ⟨{a : ℕ | 0 < a ∧ q ∣ a}, R8.E11.moduli q, fun c ↦ ⟨?_, le_rfl⟩⟩
    exact_mod_cast (show 1 ≤ c.val from c.property.1)
  | true =>
    change ∃ (T : Set ℕ) (e : T ≃ modulusSet q 1 (fricke q (NeZero.pos q))),
      ∀ c : T, 1 ≤ (c.val : ℝ) ∧ (c.val : ℝ) ≤ (e c).val
    rw [moduli_eq (fricke_shifts (NeZero.pos q))]
    refine ⟨AdmC q, modEquiv (NeZero.pos q), fun c ↦ ⟨?_, ?_⟩⟩
    · exact_mod_cast (show 1 ≤ c.val from c.property.1)
    · change (c.val : ℝ) ≤ c.val * Real.sqrt q
      apply le_mul_of_one_le_right (Nat.cast_nonneg _)
      exact Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ q from NeZero.pos q))

theorem val_pos (γ : modulusSet q 1 (R13.TwoCusps.chart q w)) :
    0 < γ.val := γ.property.1

theorem one_le_val (γ : modulusSet q 1 (R13.TwoCusps.chart q w)) :
    1 ≤ γ.val := by
  obtain ⟨T, e, he⟩ := indices q w
  obtain ⟨c, rfl⟩ := e.surjective γ
  exact (he c).1.trans (he c).2

theorem small (A : ℝ) :
    {γ : modulusSet q 1 (R13.TwoCusps.chart q w) | γ.val ^ 2 ≤ A}.Finite := by
  obtain ⟨T, e, he⟩ := indices q w
  obtain ⟨R, hR⟩ := exists_nat_gt (Real.sqrt A)
  have ht : {c : T | c.val < R}.Finite :=
    (Set.finite_Iio R).preimage (Set.injOn_of_injective Subtype.val_injective)
  refine (ht.image e).subset ?_
  intro γ hγ
  obtain ⟨c, rfl⟩ := e.surjective γ
  refine ⟨c, ?_, rfl⟩
  exact Nat.cast_lt.mp (((he c).2.trans (Real.le_sqrt_of_sq_le hγ)).trans_lt hR)

theorem reps_finite (γ : modulusSet q 1 (R13.TwoCusps.chart q w)) :
    (doubleCosetReps q 1 (R13.TwoCusps.chart q w) γ.val).Finite := by
  revert γ
  cases w with
  | false =>
    change ∀ γ : modulusSet q 1 1, (doubleCosetReps q 1 1 γ.val).Finite
    intro γ
    obtain ⟨c, rfl⟩ := (R8.E11.moduli q).surjective γ
    change (doubleCosetReps q 1 1 (c.val : ℝ)).Finite
    rw [doubleCosetReps_one c.property.2]
    exact Finset.finite_toSet _
  | true =>
    change ∀ γ : modulusSet q 1 (fricke q (NeZero.pos q)),
      (doubleCosetReps q 1 (fricke q (NeZero.pos q)) γ.val).Finite
    rw [moduli_eq (fricke_shifts (NeZero.pos q))]
    intro γ
    apply (reps_bij (fricke_shifts (NeZero.pos q)) γ.property.1).finite_iff_finite.mpr
    obtain ⟨c, rfl⟩ := (modEquiv (NeZero.pos q)).surjective γ
    change (doubleCosetReps q 1 (sigmaCusp q 1) (c.val * Real.sqrt q)).Finite
    rw [doubleCosetReps_sigmaOne (NeZero.pos q) c.property.1 c.property.2]
    exact Finset.finite_toSet _

#print axioms small
#print axioms val_pos
#print axioms one_le_val
#print axioms reps_finite

end N05
end R17
end GoldbachBelowTwo.Hydra051.Independent
