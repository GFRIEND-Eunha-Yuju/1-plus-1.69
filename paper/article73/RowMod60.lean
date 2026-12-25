import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

/-! Integral completion of a primitive lower row with prescribed residues.
No division in `ZMod q` is needed, even for `q = 0` or `q = 1`. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace GoldbachBelowTwo.Hydra051.RowMod60

/-- Lift both entries of a specified modular top row without changing the integer bottom row. -/
theorem lift_row {q : ℕ} {c d : ℤ} (hcd : IsCoprime c d) {a b : ZMod q}
    (h : a * (d : ZMod q) - b * (c : ZMod q) = 1) :
    ∃ A B : ℤ, A * d - B * c = 1 ∧ (A : ZMod q) = a ∧ (B : ZMod q) = b := by
  obtain ⟨u, v, hbez⟩ := hcd
  have hm : (u : ZMod q) * (c : ZMod q) + (v : ZMod q) * (d : ZMod q) = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ ↦ (z : ZMod q)) hbez
  -- Start at (v,-u). The displacement to (a,b) is (v*b + u*a) times (c,d).
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective ((v : ZMod q) * b + (u : ZMod q) * a)
  refine ⟨v + t * c, -u + t * d, ?_, ?_, ?_⟩
  · linear_combination hbez
  · rw [Int.cast_add, Int.cast_mul, ht]
    linear_combination a * hm - (v : ZMod q) * h
  · rw [Int.cast_add, Int.cast_neg, Int.cast_mul, ht]
    linear_combination b * hm + (u : ZMod q) * h

/-- Original determinant and level test, with `l` the integral lower-right entry of the frame. -/
theorem row_iff (q w : ℕ) (l c d : ℤ) :
    (∃ A B : ℤ, A * d - B * c = 1 ∧ (q : ℤ) ∣ (w : ℤ) * A + l * c) ↔
    IsCoprime c d ∧ ∃ a b : ZMod q,
      a * (d : ZMod q) - b * (c : ZMod q) = 1 ∧
      (w : ZMod q) * a + (l : ZMod q) * (c : ZMod q) = 0 := by
  constructor
  · rintro ⟨A, B, hd, hq⟩
    refine ⟨⟨-B, A, ?_⟩, (A : ZMod q), (B : ZMod q), ?_, ?_⟩
    · linear_combination hd
    · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one] using
        congrArg (fun z : ℤ ↦ (z : ZMod q)) hd
    · simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq
  · rintro ⟨hcd, a, b, hd, hq⟩
    obtain ⟨A, B, hAB, ha, _⟩ := lift_row hcd hd
    refine ⟨A, B, hAB, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, ha]
    exact hq

#print axioms lift_row
#print axioms row_iff
end GoldbachBelowTwo.Hydra051.RowMod60
