import ThetaBase60
/-! Parametrize each full residue fibre, including the origin in the zero fibre. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace GoldbachBelowTwo.Hydra051.ThetaBase60
open SeedMeasure60
variable {q : ℕ} [NeZero q]

def grid (r : Res q) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((r.1.val : ℤ) + (q : ℤ) * v.1, (r.2.val : ℤ) + (q : ℤ) * v.2)

@[simp] theorem reduce_grid (r : Res q) (v : ℤ × ℤ) : reduce q (grid r v) = r := by
  apply Prod.ext <;> simp only [reduce, grid, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

private theorem grid_coord (x : ZMod q) (a : ℤ) (h : (a : ZMod q) = x) :
    (x.val : ℤ) + (q : ℤ) * ((a - (x.val : ℤ)) / (q : ℤ)) = a := by
  have hd : (q : ℤ) ∣ a - (x.val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val, h]
  rw [mul_comm, Int.ediv_mul_cancel hd, add_comm, sub_add_cancel]

/-- The inverse divides the two signed differences by the modulus exactly. -/
def gridEquiv (r : Res q) : (ℤ × ℤ) ≃ {v : ℤ × ℤ // reduce q v = r} where
  toFun v := ⟨grid r v, reduce_grid r v⟩
  invFun w := ((w.val.1 - (r.1.val : ℤ)) / (q : ℤ), (w.val.2 - (r.2.val : ℤ)) / (q : ℤ))
  left_inv v := by
    have hq : (q : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (NeZero.ne q)
    apply Prod.ext <;> simp only [grid, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hq]
  right_inv w := by
    apply Subtype.ext
    exact Prod.ext (grid_coord r.1 w.val.1 (congrArg Prod.fst w.property))
      (grid_coord r.2 w.val.2 (congrArg Prod.snd w.property))

@[simp] theorem gridEquiv_apply (r : Res q) (v : ℤ × ℤ) :
    (gridEquiv r v).val = grid r v := rfl

#check gridEquiv
#check gridEquiv_apply
#print axioms reduce_grid
#print axioms gridEquiv
#print axioms gridEquiv_apply
end GoldbachBelowTwo.Hydra051.ThetaBase60
