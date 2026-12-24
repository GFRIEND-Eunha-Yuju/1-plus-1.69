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

namespace H07
open GoldbachBelowTwo.Spectral

/-! Orthogonality for a complete lift modulo p*c. Neither primality nor coprimality is needed. -/

variable (p : ℕ) [NeZero p]

/-- Identify the project's phase with the standard additive character, including modulus one. -/
theorem ePhase_eq_stdAddChar (x : ZMod p) :
    ePhase p x = ZMod.stdAddChar x := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
  rw [R1b.ePhase_intCast, ZMod.stdAddChar_coe, mul_div_assoc]

/-- The zero frequency is detected by divisibility in ℤ, also for negative frequencies. -/
theorem sum_stdAddChar_mul (a : ℤ) :
    (∑ j : ZMod p, ZMod.stdAddChar (j * (a : ZMod p))) =
      if (p : ℤ) ∣ a then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  by_cases ha : (p : ℤ) ∣ a <;> simp [ZMod.intCast_zmod_eq_zero_iff_dvd, ha]

/-- Use the canonical residue only for the exponential, keeping the frequency integral. -/
theorem stdAddChar_mul_exp (a : ℤ) (j : ZMod p) :
    ZMod.stdAddChar (j * (a : ZMod p)) =
      Complex.exp (2 * Real.pi * Complex.I * a * j.val / p) := by
  have h : j * (a : ZMod p) = ((a * (j.val : ℤ) : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
  rw [h, ZMod.stdAddChar_coe, Int.cast_mul, Int.cast_natCast, ← mul_assoc]

/-- Complete sum of p-th roots over the residue classes. -/
theorem sum_exp_zmod (a : ℤ) :
    (∑ j : ZMod p, Complex.exp (2 * Real.pi * Complex.I * a * j.val / p)) =
      if (p : ℤ) ∣ a then (p : ℂ) else 0 := by
  simp_rw [← stdAddChar_mul_exp p a]
  exact sum_stdAddChar_mul p a

/-- Complete sum in the usual range 0 ≤ j < p. -/
theorem sum_exp_range (a : ℤ) :
    (∑ j ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * a * j / p)) =
      if (p : ℤ) ∣ a then (p : ℂ) else 0 := by
  refine Eq.trans ?_ (sum_exp_zmod p a)
  refine Finset.sum_bij (fun j _ ↦ (j : ZMod p)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i hi j hj hij
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using congrArg ZMod.val hij
  · exact fun j _ ↦ ⟨j.val, Finset.mem_range.mpr j.val_lt, ZMod.natCast_zmod_val j⟩
  · intro j hj
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]

variable (c : ℕ) [NeZero c] [NeZero (p * c)]

/-- Cancelling the cofactor in the exponent computes one term of the lift. -/
theorem ePhase_add_lift (a : ℤ) (x : ZMod (p * c)) (j : ZMod p) :
    ePhase (p * c) (x + (a : ZMod (p * c)) * (c : ZMod (p * c)) * j.val) =
      ePhase (p * c) x * ZMod.stdAddChar (j * (a : ZMod p)) := by
  rw [ePhase_eq_stdAddChar, AddChar.map_add_eq_mul, ← ePhase_eq_stdAddChar _ x,
    ← ePhase_eq_stdAddChar, stdAddChar_mul_exp]
  have h : (a : ZMod (p * c)) * (c : ZMod (p * c)) * j.val =
      ((a * c * j.val : ℤ) : ZMod (p * c)) := by push_cast; rfl
  rw [h, R1b.ePhase_intCast]
  push_cast
  have hc : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  congr 2
  field_simp

/-- A complete translated lift survives exactly at frequencies divisible by p. -/
theorem sum_ePhase_add_lift (a : ℤ) (x : ZMod (p * c)) :
    (∑ j : ZMod p, ePhase (p * c)
      (x + (a : ZMod (p * c)) * (c : ZMod (p * c)) * j.val)) =
      if (p : ℤ) ∣ a then (p : ℂ) * ePhase (p * c) x else 0 := by
  simp_rw [ePhase_add_lift p c a x]
  rw [← Finset.mul_sum, sum_stdAddChar_mul]
  split <;> simp [mul_comm]

end H07
end R11
end GoldbachBelowTwo.Hydra051.Independent
