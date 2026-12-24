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

namespace N08

theorem unique {A B : SL2R} (hc : ent A 1 0 ≠ 0)
    (ha : ent A 0 0 = ent B 0 0) (h : ent A 1 0 = ent B 1 0)
    (hd : ent A 1 1 = ent B 1 1) : A = B := by
  have detB := ent_det B
  rw [← ha, ← hd, ← h] at detB
  have hb : ent A 0 1 = ent B 0 1 := by
    apply mul_right_cancel₀ hc
    exact sub_right_inj.mp ((ent_det A).trans detB.symm)
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact h
  · exact hd

#print axioms unique

/-- Left multiplication by the integral translation of step n. -/
def leftShift (n : ℤ) (g : SL2R) : SL2R :=
  intSL 1 n 0 1 (by simp) * g

theorem leftShift_spec {q : ℕ} {g : SL2R} (hg : InGamma0 q g) (σ : SL2R) (n : ℤ) :
    InGamma0 q (leftShift n g) ∧
    ent (leftShift n g * σ) 1 0 = ent (g * σ) 1 0 ∧
    ent (leftShift n g * σ) 1 1 = ent (g * σ) 1 1 ∧
    ent (leftShift n g * σ) 0 0 = ent (g * σ) 0 0 + (n : ℝ) * ent (g * σ) 1 0 := by
  let T := intSL 1 n 0 1 (by simp)
  have ht : InGamma0 q T := inGamma0_intSL q 1 n 0 1 (by simp) (dvd_zero _)
  refine ⟨inGamma0_mul ht hg, ?_⟩
  have t00 : ent T 0 0 = ((1 : ℤ) : ℝ) := rfl
  have t01 : ent T 0 1 = (n : ℝ) := rfl
  have t10 : ent T 1 0 = ((0 : ℤ) : ℝ) := rfl
  have t11 : ent T 1 1 = ((1 : ℤ) : ℝ) := rfl
  rw [show leftShift n g = T * g from rfl, mul_assoc]
  simp only [lsEnt_mul T, t00, t01, t10, t11, Int.cast_one, Int.cast_zero,
    zero_mul, zero_add, one_mul, and_self]

theorem normalize {q : ℕ} {g σ : SL2R} (hg : InGamma0 q g)
    (hc : 0 < ent (g * σ) 1 0) :
    let g' := leftShift (-⌊ent (g * σ) 0 0 / ent (g * σ) 1 0⌋) g
    InGamma0 q g' ∧
    ent (g' * σ) 1 0 = ent (g * σ) 1 0 ∧
    ent (g' * σ) 1 1 = ent (g * σ) 1 1 ∧
    0 ≤ ent (g' * σ) 0 0 ∧ ent (g' * σ) 0 0 < ent (g * σ) 1 0 := by
  obtain ⟨hg', hc', hd', ha'⟩ := leftShift_spec hg σ (-⌊ent (g * σ) 0 0 / ent (g * σ) 1 0⌋)
  refine ⟨hg', hc', hd', ?_⟩
  rw [ha', Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  have hlo := (le_div_iff₀ hc).mp (Int.floor_le (ent (g * σ) 0 0 / ent (g * σ) 1 0))
  have hhi := (div_lt_iff₀ hc).mp (Int.lt_floor_add_one (ent (g * σ) 0 0 / ent (g * σ) 1 0))
  rw [add_mul, one_mul] at hhi
  exact ⟨sub_nonneg.mpr hlo, (sub_lt_iff_lt_add').mpr hhi⟩

#print axioms leftShift_spec
#print axioms normalize

end N08
end R17
end GoldbachBelowTwo.Hydra051.Independent
