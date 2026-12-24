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
namespace R24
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
namespace Unit13
open Review208

private theorem rows_of_zero (A B : SL2R) (h : ent (A * B⁻¹) 1 0 = 0) :
    ∃ u : ℝ, u ≠ 0 ∧ ent A 1 0 = u * ent B 1 0 ∧ ent A 1 1 = u * ent B 1 1 := by
  let C := A * B⁻¹
  have h10 : C.val 1 0 = 0 := h
  have h11 : C.val 1 1 ≠ 0 := by
    intro hz
    have hd := C.property
    rw [Matrix.det_fin_two] at hd
    simp [h10, hz] at hd
  have hCB : C * B = A := inv_mul_cancel_right A B
  have entry (j : Fin 2) : ent A 1 j = C.val 1 1 * ent B 1 j := by
    rw [← hCB]
    simp only [ent, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      h10, zero_mul, zero_add]
  exact ⟨C.val 1 1, h11, entry 0, entry 1⟩

/-- The selected lift and the orbital representative have proportional bottom rows. -/
theorem rows {q : ℕ} [NeZero q] (r : Orbital.Reps q true) :
    let A := Null22.realM (Select22.index q r).val
    let B := r.val * TwoCusps.chart q true
    ∃ u : ℝ, u ≠ 0 ∧ ent A 1 0 = u * ent B 1 0 ∧ ent A 1 1 = u * ent B 1 1 := by
  let i := (Select22.index q r).val
  have h : ent (i.out.val * r.val⁻¹) 1 0 = 0 :=
    (Select22.key_iff r i.out).mp (Quotient.out_eq i)
  apply rows_of_zero
  change ent (i.out.val * TwoCusps.chart q true * (r.val * TwoCusps.chart q true)⁻¹) 1 0 = 0
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  exact h

#print axioms rows
end Unit13
end R24
end GoldbachBelowTwo.Hydra051.Independent
