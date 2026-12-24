import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace H16

variable {p c : ℕ} [NeZero p] [NeZero c] [NeZero (p * c)]

/-- The remainder modulo c and the quotient by c index all residues modulo p*c. -/
theorem coeff_bijective :
    Function.Bijective (fun z : ZMod c × ZMod p ↦
      (z.1.val : ZMod (p * c)) + (c : ZMod (p * c)) * z.2.val) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, Nat.mul_comm]⟩
  intro x
  have hq : x.val / c < p := (Nat.div_lt_iff_lt_mul (NeZero.pos c)).mpr x.val_lt
  refine ⟨(↑x.val, ↑(x.val / c)), ?_⟩
  change (((x.val : ZMod c).val : ZMod (p * c)) +
    (c : ZMod (p * c)) * ((↑(x.val / c) : ZMod p).val : ZMod (p * c))) = x
  rw [ZMod.val_natCast_of_lt hq, ZMod.val_natCast, ← Nat.cast_mul, ← Nat.cast_add,
    Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- Split a complete sum into the c residue classes, with p lifts per class. -/
theorem sum_coeff (f : ZMod (p * c) → ℂ) :
    ∑ x, f x = ∑ y : ZMod c, ∑ j : ZMod p, f (y.val + (c : ZMod (p * c)) * j.val) := by
  rw [← Fintype.sum_prod_type']
  exact ((coeff_bijective (p := p) (c := c)).sum_comp f).symm

omit [NeZero (p * c)] in
/-- Multiplication by p forgets the lift index and does not wrap the first digit. -/
theorem mul_coeff_val (y : ZMod c) (j : ZMod p) :
    ((p : ZMod (p * c)) * (y.val + (c : ZMod (p * c)) * j.val)).val = p * y.val := by
  have hpc : (p : ZMod (p * c)) * (c : ZMod (p * c)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  rw [mul_add, ← mul_assoc, hpc, zero_mul, add_zero, ← Nat.cast_mul]
  exact ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left y.val_lt (NeZero.pos p))

/-- The congruence has one possible first coordinate and no restriction on the second. -/
theorem mul_coeff_eq_iff (b : ZMod (p * c)) (y : ZMod c) (j : ZMod p) :
    (p : ZMod (p * c)) * (y.val + (c : ZMod (p * c)) * j.val) = b ↔
      p ∣ b.val ∧ y = (↑(b.val / p) : ZMod c) := by
  rw [← (ZMod.val_injective (p * c)).eq_iff, mul_coeff_val]
  constructor
  · intro h
    rw [← h, Nat.mul_div_cancel_left _ (NeZero.pos p), ZMod.natCast_zmod_val]
    exact ⟨dvd_mul_right _ _, rfl⟩
  · rintro ⟨hd, rfl⟩
    have hq : b.val / p < c := (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr
      (by rw [Nat.mul_comm c p]; exact b.val_lt)
    rw [ZMod.val_natCast_of_lt hq, Nat.mul_div_cancel' hd]

/-- Sum over the solutions of p*x = b, using the canonical representative of b. -/
theorem sum_linear (b : ZMod (p * c)) (f : ZMod (p * c) → ℂ) :
    (∑ x : ZMod (p * c), if (p : ZMod (p * c)) * x = b then f x else 0) =
      if p ∣ b.val then
        ∑ j : ZMod p, f (↑(b.val / p) + (c : ZMod (p * c)) * j.val)
      else 0 := by
  rw [sum_coeff (p := p) (c := c), Finset.sum_comm]
  have hq : b.val / p < c := (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr
    (by rw [Nat.mul_comm c p]; exact b.val_lt)
  by_cases hd : p ∣ b.val
  · simp only [mul_coeff_eq_iff, hd, true_and, ite_true, Fintype.sum_ite_eq',
      ZMod.val_natCast_of_lt hq]
  · simp only [mul_coeff_eq_iff, hd, false_and, ite_false, Finset.sum_const_zero]

/-- Filtered version of the linear congruence sum. -/
theorem sum_linear_filter (b : ZMod (p * c)) (f : ZMod (p * c) → ℂ) :
    (∑ x : ZMod (p * c) with (p : ZMod (p * c)) * x = b, f x) =
      if p ∣ b.val then
        ∑ j : ZMod p, f (↑(b.val / p) + (c : ZMod (p * c)) * j.val)
      else 0 := by
  rw [Finset.sum_filter]
  exact sum_linear b f

omit [NeZero c] [NeZero (p * c)] in
/-- A c-periodic weight is constant on the p lifts of any residue. -/
theorem sum_lifts_periodic (f : ZMod (p * c) → ℂ) (hf : Function.Periodic f (c : ZMod (p * c)))
    (a : ZMod (p * c)) :
    (∑ j : ZMod p, f (a + (c : ZMod (p * c)) * j.val)) = (p : ℂ) * f a := by
  have he (j : ZMod p) : f (a + (c : ZMod (p * c)) * j.val) = f a := by
    rw [mul_comm (c : ZMod (p * c)) (j.val : ZMod (p * c))]
    exact hf.nat_mul j.val a
  simp only [he, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- A complete sum of a c-periodic weight is p times the single-period sum. -/
theorem sum_periodic (f : ZMod (p * c) → ℂ) (hf : Function.Periodic f (c : ZMod (p * c))) :
    ∑ x, f x = (p : ℂ) * ∑ y : ZMod c, f y.val := by
  rw [sum_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ sum_lifts_periodic f hf y.val

/-- A c-periodic weight summed over the solutions of p*x = b. -/
theorem sum_linear_periodic (b : ZMod (p * c)) (f : ZMod (p * c) → ℂ)
    (hf : Function.Periodic f (c : ZMod (p * c))) :
    (∑ x : ZMod (p * c) with (p : ZMod (p * c)) * x = b, f x) =
      if p ∣ b.val then (p : ℂ) * f ↑(b.val / p) else 0 := by
  rw [sum_linear_filter, sum_lifts_periodic f hf]

end H16
end R11
end GoldbachBelowTwo.Hydra051.Independent
