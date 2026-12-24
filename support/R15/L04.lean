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

namespace L04

open R11.H11 GoodOp

variable {q : ℕ} [NeZero q] {H : HolData}

/-- Row i gives the coordinates of the Fricke transform of basis vector i.
The conjugate-linear Petersson slot receives basis vector j. -/
def frickeMatrix (q : ℕ) [NeZero q] (H : HolData) (k : Weights false)
    (i j : Ix H k) : ℂ :=
  holInner (areaAt q) k.val (H.form k.val j)
    (slashH (fricke q (NeZero.pos q)) k.val (H.form k.val i))

/-- Pointwise Fricke expansion with the Petersson coordinates. -/
theorem fricke_onb_apply (a : B2.AreaHol q H) (k : Weights false) (i : Ix H k) (z : ℍ) :
    slashH (fricke q (NeZero.pos q)) k.val (H.form k.val i) z =
      ∑ j, frickeMatrix q H k i j * H.form k.val j z := by
  have hf := R12.I21.fricke_hol ((a k).1 i)
  rw [R12.Hol.atW] at hf
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, frickeMatrix, holInner] using
    congrFun (R12.I23.expansion a k hf) z

/-- One matrix expands all Fricke-transformed basis vectors at all points. -/
theorem fricke_onb (a : B2.AreaHol q H) (k : Weights false) :
    ∃ A : Fin (H.dim k.val) → Fin (H.dim k.val) → ℂ, ∀ i z,
      slashH (fricke q (NeZero.pos q)) k.val (H.form k.val i) z =
        ∑ j, A i j * H.form k.val j z :=
  ⟨frickeMatrix q H k, fricke_onb_apply a k⟩

/-- Any pointwise Fricke expansion acts on all width-one coefficients, including n = 0. -/
theorem fricke_coeff_of_expansion (a : B2.AreaHol q H) (k : Weights false)
    (A : Ix H k → Ix H k → ℂ)
    (hA : ∀ i z, slashH (fricke q (NeZero.pos q)) k.val (H.form k.val i) z =
      ∑ j, A i j * H.form k.val j z) (i : Ix H k) (n : ℕ) :
    P39.slashCoeff H (fricke q (NeZero.pos q)) k i n =
      ∑ j, A i j * P39.slashCoeff H 1 k j n := by
  have h := fun j ↦ R12.I15.chart ((a k).1 j) (charts (NeZero.pos q)).1
  have e : R12.I15.expansion (slashH (fricke q (NeZero.pos q)) k.val (H.form k.val i))
      (fun m ↦ ∑ j, A i j * P39.slashCoeff H 1 k j m) := by
    intro z
    rw [hA i z]
    simpa only [P39.slashCoeff, R12.Hol.atI, Finset.sum_mul] using
      hasSum_sum (s := Finset.univ) (fun j _ ↦ ((h j).2.smul (A i j)) z)
  exact e.coeff (R12.I15.chart ((a k).1 i) (B7.scalingW (NeZero.pos q))).1 n

/-- The same matrix acts on the R11 normalized columns. -/
theorem fricke_col_of_expansion (a : B2.AreaHol q H) (k : Weights false)
    (A : Ix H k → Ix H k → ℂ)
    (hA : ∀ i z, slashH (fricke q (NeZero.pos q)) k.val (H.form k.val i) z =
      ∑ j, A i j * H.form k.val j z) (i : Ix H k) (n : ℕ) :
    H11.col H (fricke q (NeZero.pos q)) k n i = ∑ j, A i j * H11.col H 1 k n j := by
  simp only [H11.col, fricke_coeff_of_expansion a k A hA i n, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

/-- Simultaneous function and q-expansion identities with the same matrix. -/
theorem fricke_onb_coeff (a : B2.AreaHol q H) (k : Weights false) :
    ∃ A : Fin (H.dim k.val) → Fin (H.dim k.val) → ℂ,
      (∀ i z, slashH (fricke q (NeZero.pos q)) k.val (H.form k.val i) z =
        ∑ j, A i j * H.form k.val j z) ∧
      (∀ i n, P39.slashCoeff H (fricke q (NeZero.pos q)) k i n =
        ∑ j, A i j * P39.slashCoeff H 1 k j n) :=
  ⟨frickeMatrix q H k, fricke_onb_apply a k,
    fricke_coeff_of_expansion a k _ (fricke_onb_apply a k)⟩

#print axioms fricke_onb_apply
#print axioms fricke_onb
#print axioms fricke_coeff_of_expansion
#print axioms fricke_col_of_expansion
#print axioms fricke_onb_coeff

end L04
end R15
end GoldbachBelowTwo.Hydra051.Independent
