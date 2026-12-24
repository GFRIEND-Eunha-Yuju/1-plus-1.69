import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J06

variable {I J : Type*}

/-- Relabel each copy by the time block containing its point. -/
private def blockIndex (x : I → ℝ) (a : ℝ) : I × ℤ ≃ I × ℤ where
  toFun p := (p.1, ⌊x p.1 / a⌋ + p.2)
  invFun p := (p.1, p.2 - ⌊x p.1 / a⌋)
  left_inv := by rintro ⟨i, n⟩; simp
  right_inv := by rintro ⟨i, n⟩; simp

variable [Fintype I] [Fintype J]

private def blocks (I : Type*) [Fintype I] (N : ℕ) : Finset (I × ℤ) :=
  Finset.univ ×ˢ Finset.Ico (0 : ℤ) (N : ℤ)

private theorem card_blocks (N : ℕ) :
    (blocks I N).card = Fintype.card I * N := by
  simp [blocks, Finset.card_product, Int.card_Ico]

private theorem mem_blocks_iff (x : I → ℝ) {a : ℝ} (ha : 0 < a) (N : ℕ) (p : I × ℤ) :
    blockIndex x a p ∈ blocks I N ↔
      0 ≤ x p.1 + a * p.2 ∧ x p.1 + a * p.2 < (N : ℝ) * a := by
  have heq : (blockIndex x a p).2 = ⌊(x p.1 + a * p.2) / a⌋ := by
    rw [add_div, mul_div_cancel_left₀ _ ha.ne', Int.floor_add_intCast]
    rfl
  simp only [blocks, Finset.mem_product, Finset.mem_univ, true_and]
  rw [heq, Finset.mem_Ico,
    Int.floor_nonneg, Int.floor_lt, Int.cast_natCast, le_div_iff₀ ha, zero_mul, div_lt_iff₀ ha]

/-- A time-preserving injection compares the counts in two nested half-open windows.
Labels are retained, so coincident points on distinct copies count separately. -/
theorem card_mul_le_of_window (x : I → ℝ) (y : J → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : I × ℤ → J × ℤ) (hf : Function.Injective f)
    (h : ∀ p : I × ℤ, x p.1 + a * p.2 = y (f p).1 + b * (f p).2)
    (N M : ℕ) (hw : (N : ℝ) * a ≤ (M : ℝ) * b) :
    Fintype.card I * N ≤ Fintype.card J * M := by
  rw [← card_blocks, ← card_blocks]
  refine Finset.card_le_card_of_injOn (blockIndex y b ∘ f ∘ (blockIndex x a).symm) ?_
    ((blockIndex y b).injective.comp (hf.comp (blockIndex x a).symm.injective)).injOn
  intro p hp
  let q := (blockIndex x a).symm p
  have hq : blockIndex x a q ∈ blocks I N := by
    simpa only [q, Equiv.apply_symm_apply] using (show p ∈ blocks I N from hp)
  obtain ⟨hlo, hhi⟩ := (mem_blocks_iff x ha N q).mp hq
  change blockIndex y b (f q) ∈ blocks J M
  rw [mem_blocks_iff y hb, ← h q]
  exact ⟨hlo, hhi.trans_le hw⟩

/-- Comparing windows of length N * a with the next whole number of b-blocks costs
at most one extra point per target label. Taking N arbitrarily large removes this error. -/
theorem card_mul_le_of_periodic_injection (x : I → ℝ) (y : J → ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (f : I × ℤ → J × ℤ) (hf : Function.Injective f)
    (h : ∀ p : I × ℤ, x p.1 + a * p.2 = y (f p).1 + b * (f p).2) :
    (Fintype.card I : ℝ) * b ≤ (Fintype.card J : ℝ) * a := by
  by_contra! hlt
  obtain ⟨N, hN⟩ := exists_nat_gt ((Fintype.card J : ℝ) * b /
    ((Fintype.card I : ℝ) * b - (Fintype.card J : ℝ) * a))
  have hgap := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hN
  let M := ⌈(N : ℝ) * a / b⌉₊
  have hw : (N : ℝ) * a ≤ (M : ℝ) * b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have hu : (M : ℝ) * b ≤ (N : ℝ) * a + b := by
    have hnn : 0 ≤ (N : ℝ) * a / b := by positivity
    have he := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hnn).le hb.le
    rwa [add_mul, div_mul_cancel₀ _ hb.ne', one_mul] at he
  have hc : (Fintype.card I : ℝ) * N ≤ (Fintype.card J : ℝ) * M := by
    exact_mod_cast card_mul_le_of_window x y ha hb f hf h N M hw
  have hj : 0 ≤ (Fintype.card J : ℝ) := by positivity
  linarith only [hgap, mul_le_mul_of_nonneg_right hc hb.le, mul_le_mul_of_nonneg_left hu hj]

/-- A matching of all labelled times forces equality of the two densities. -/
theorem card_mul_eq_of_periodic_equiv (x : I → ℝ) (y : J → ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (e : (I × ℤ) ≃ (J × ℤ))
    (h : ∀ p : I × ℤ, x p.1 + a * p.2 = y (e p).1 + b * (e p).2) :
    (Fintype.card I : ℝ) * b = (Fintype.card J : ℝ) * a := by
  refine le_antisymm (card_mul_le_of_periodic_injection x y ha hb e e.injective h)
    (card_mul_le_of_periodic_injection y x hb ha e.symm e.symm.injective ?_)
  intro q
  simpa only [Equiv.apply_symm_apply] using (h (e.symm q)).symm

/-- Unit spacing on the source side. No rationality or distinctness is required. -/
theorem card_eq_of_periodic_equiv (x : I → ℝ) (y : J → ℝ) {d : ℝ} (hd : 0 < d)
    (e : (I × ℤ) ≃ (J × ℤ))
    (h : ∀ (i : I) (n : ℤ), x i + n = y (e (i, n)).1 + d * (e (i, n)).2) :
    (Fintype.card J : ℝ) = d * (Fintype.card I : ℝ) := by
  have he := card_mul_eq_of_periodic_equiv x y zero_lt_one hd e
    (fun p ↦ by simpa only [one_mul] using h p.1 p.2)
  simpa only [mul_one, mul_comm d] using he.symm

#print axioms card_mul_le_of_window
#print axioms card_mul_le_of_periodic_injection
#print axioms card_mul_eq_of_periodic_equiv
#print axioms card_eq_of_periodic_equiv

end J06
end R13
end GoldbachBelowTwo.Hydra051.Independent
