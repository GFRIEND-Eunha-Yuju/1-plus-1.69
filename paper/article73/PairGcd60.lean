import Mathlib.Algebra.Group.Prod
import Mathlib.Data.PNat.Defs
import Mathlib.RingTheory.Coprime.Lemmas

/-! Split a nonzero integer pair into its positive content and a signed primitive pair.
Both directions compute, with no choice of representatives modulo sign. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace GoldbachBelowTwo.Hydra051.PairGcd60

/-- The full signed primitive lattice, including all four primitive axis vectors. -/
abbrev Primitive := {v : ℤ × ℤ // IsCoprime v.1 v.2}

/-- The integer lattice with just the origin removed. -/
abbrev Nonzero := {v : ℤ × ℤ // v ≠ 0}

/-- A primitive pair scaled by a natural number has precisely that gcd. -/
@[simp] theorem gcd_scale (n : ℕ) (v : Primitive) :
    Int.gcd ((n : ℤ) * v.1.1) ((n : ℤ) * v.1.2) = n := by
  rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.mp v.property, Nat.mul_one]
  rfl

/-- Positivity uses nonvanishing of the pair, not of a specific coordinate. -/
theorem gcd_pos (v : Nonzero) : 0 < Int.gcd v.1.1 v.1.2 := by
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨hc, hd⟩ := Int.gcd_eq_zero_iff.mp h
  exact v.property (Prod.ext hc hd)

/-- Multiply by the positive content; invert by computing gcd and two exact divisions. -/
def equiv : ({n : ℕ // 0 < n} × Primitive) ≃ Nonzero where
  toFun p := ⟨((p.1.1 : ℤ) * p.2.1.1, (p.1.1 : ℤ) * p.2.1.2), by
    intro h
    have hz := Int.gcd_eq_zero_iff.mpr
      (And.intro (congrArg Prod.fst h) (congrArg Prod.snd h))
    exact (Nat.ne_of_gt p.1.property) ((gcd_scale p.1.1 p.2).symm.trans hz)⟩
  invFun v := ⟨⟨Int.gcd v.1.1 v.1.2, gcd_pos v⟩,
    ⟨(v.1.1 / (Int.gcd v.1.1 v.1.2 : ℤ), v.1.2 / (Int.gcd v.1.1 v.1.2 : ℤ)),
      Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd (gcd_pos v))⟩⟩
  left_inv p := by
    have hn : (p.1.1 : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt p.1.property)
    refine Prod.ext (Subtype.ext (gcd_scale p.1.1 p.2)) (Subtype.ext (Prod.ext ?_ ?_))
    · change (p.1.1 : ℤ) * p.2.1.1 /
        (Int.gcd ((p.1.1 : ℤ) * p.2.1.1) ((p.1.1 : ℤ) * p.2.1.2) : ℤ) = p.2.1.1
      rw [gcd_scale, Int.mul_ediv_cancel_left _ hn]
    · change (p.1.1 : ℤ) * p.2.1.2 /
        (Int.gcd ((p.1.1 : ℤ) * p.2.1.1) ((p.1.1 : ℤ) * p.2.1.2) : ℤ) = p.2.1.2
      rw [gcd_scale, Int.mul_ediv_cancel_left _ hn]
  right_inv v := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (Int.mul_comm _ _).trans (Int.ediv_mul_cancel (Int.gcd_dvd_left v.1.1 v.1.2))
    · exact (Int.mul_comm _ _).trans (Int.ediv_mul_cancel (Int.gcd_dvd_right v.1.1 v.1.2))

/-- The positive-naturals spelling of the same equivalence. -/
abbrev pnatEquiv : (ℕ+ × Primitive) ≃ Nonzero := equiv

/-- Formula for forward reindexing. -/
@[simp] theorem equiv_apply (p : {n : ℕ // 0 < n} × Primitive) :
    (equiv p).1 = ((p.1.1 : ℤ) * p.2.1.1, (p.1.1 : ℤ) * p.2.1.2) := rfl

/-- The inverse scale is the unsigned gcd. -/
@[simp] theorem equiv_symm_fst (v : Nonzero) :
    (equiv.symm v).1.1 = Int.gcd v.1.1 v.1.2 := rfl

/-- The inverse vector keeps both signs. -/
@[simp] theorem equiv_symm_snd (v : Nonzero) :
    (equiv.symm v).2.1 =
      (v.1.1 / (Int.gcd v.1.1 v.1.2 : ℤ), v.1.2 / (Int.gcd v.1.1 v.1.2 : ℤ)) := rfl

/-- Forward simplification when the positive factor is written `ℕ+`. -/
@[simp] theorem pnatEquiv_apply (p : ℕ+ × Primitive) :
    (pnatEquiv p).1 = ((p.1.1 : ℤ) * p.2.1.1, (p.1.1 : ℤ) * p.2.1.2) := rfl

/-- Positive-natural projection, with the `ℕ+` coercion. -/
@[simp] theorem pnatEquiv_symm_fst (v : Nonzero) :
    ((pnatEquiv.symm v).1 : ℕ) = Int.gcd v.1.1 v.1.2 := rfl

/-- Primitive component of the `ℕ+` version. -/
@[simp] theorem pnatEquiv_symm_snd (v : Nonzero) :
    (pnatEquiv.symm v).2.1 =
      (v.1.1 / (Int.gcd v.1.1 v.1.2 : ℤ), v.1.2 / (Int.gcd v.1.1 v.1.2 : ℤ)) := rfl

#print axioms equiv
#print axioms pnatEquiv
#print axioms equiv_apply
#print axioms equiv_symm_fst
#print axioms equiv_symm_snd
end GoldbachBelowTwo.Hydra051.PairGcd60
