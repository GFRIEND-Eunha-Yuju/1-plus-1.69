import JournalFinal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17

open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace Independent
open Review189 Review161 Cut59
open EKUnique

/-- The shifted real-part window contains every exceptional parameter even at U = 1. -/
theorem disc_box_eq_mc17 {T : Maa} {H : HolData} (dt : (table T H).Discrete)
    {U : ℝ} (hU : 1 ≤ U) :
    box (fun i ↦ spec (T.ev i)) U = (mc17 dt (U - 1) : Set ℕ) := by
  ext i
  simp only [box, Set.mem_ofPred_eq, Finset.mem_coe, mc17, Set.Finite.mem_toFinset]
  change 1 + |(spec (T.ev i)).re| ≤ U ↔ T.ev i ≤ 1 / 4 + (U - 1) ^ 2
  by_cases he : T.ev i < 1 / 4
  · have hz : (spec (T.ev i)).re = 0 := by
      rw [spec, ite_eq_left he, Complex.mul_re, Complex.neg_re, Complex.I_re,
        Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero]
    rw [hz, abs_zero, add_zero]
    exact iff_of_true hU (he.le.trans (le_add_of_nonneg_right (sq_nonneg _)))
  · rw [spec, ite_eq_right he, Complex.ofReal_re, abs_of_nonneg (Real.sqrt_nonneg _),
      add_comm, ← le_sub_iff_add_le, Real.sqrt_le_left (sub_nonneg.mpr hU)]
    constructor <;> intro h <;> linarith

/-- The Unit column norm recovers the raw Whittaker coefficient, with its exact weight. -/
theorem disc_square_eq {T : Maa} (hp : ∀ i, 0 < T.ev i) (b : Bool) (n i : ℕ) :
    squareCol (fun i (_ : Unit) ↦ disc T b n i) i =
      mWeight (T.ev i) * n * ‖T.rhoW i 1 (Review101.idx b n)‖ ^ 2 := by
  simp only [squareCol, Fintype.sum_unique, disc, norm_mul, mul_pow,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n),
    Real.sq_sqrt (weight_pos_of_pos (hp i)).le]
  rw [mul_comm (n : ℝ)]

/-- A quadratic bound for unshifted finite spectral cuts supplies the counting-measure
diagonal of the opposite trace. The constant need not be assumed nonnegative. -/
theorem discShell {T : Maa} {H : HolData} (dt : (table T H).Discrete)
    (hp : ∀ i, 0 < T.ev i) {b : Bool} {n : ℕ} {C : ℝ}
    (h : ∀ U : ℝ, 1 ≤ U →
      (∑ i ∈ mc17 dt U, mWeight (T.ev i) * n *
        ‖T.rhoW i 1 (Review101.idx b n)‖ ^ 2) ≤ C * U ^ 2) :
    DiscEstimate T b n := by
  have hC : 0 ≤ C := by
    have h1 := h 1 le_rfl
    rw [one_pow, mul_one] at h1
    exact (Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (weight_pos_of_pos (hp i)).le (Nat.cast_nonneg n)) (sq_nonneg _)).trans h1
  refine ⟨C, hC, ?_⟩
  intro U hU
  rw [disc_box_eq_mc17 dt hU]
  have hi : IntegrableOn (squareCol (fun i (_ : Unit) ↦ disc T b n i))
      (mc17 dt (U - 1) : Set ℕ) Measure.count := by
    rw [← (mc17 dt (U - 1) : Set ℕ).biUnion_of_singleton]
    simp [integrableOn_finset_iUnion]
  refine ⟨hi, ?_⟩
  rw [setIntegral_finset _ hi]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    disc_square_eq hp]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (h U hU)
  · intro i hi'
    simp only [mc17, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi' ⊢
    exact hi'.trans (add_le_add_right (by nlinarith : (U - 1) ^ 2 ≤ U ^ 2) _)
  · intro i _ _
    exact mul_nonneg (mul_nonneg (weight_pos_of_pos (hp i)).le (Nat.cast_nonneg n))
      (sq_nonneg _)

#print axioms disc_box_eq_mc17
#print axioms disc_square_eq
#print axioms discShell
end GoldbachBelowTwo.Hydra051.Independent
