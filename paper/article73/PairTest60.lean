import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Data.ZMod.Basic

/-! The determinant test alone excludes any nonunit common scalar of a residue pair. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace GoldbachBelowTwo.Hydra051.PairTest60

variable {q : ℕ}

/-- The two modular conditions on the bottom row, in the order `(c, d)`. -/
def P (w : ℕ) (l : ℤ) (r : ZMod q × ZMod q) : Prop :=
  ∃ A B : ZMod q, A * r.2 - B * r.1 = 1 ∧ (w : ZMod q) * A + (l : ZMod q) * r.1 = 0

/-- A determinant witness supplies the inverse `A * r.2 - B * r.1` of the scalar. -/
theorem isUnit_of_P_smul {w : ℕ} {l : ℤ} {n : ZMod q} {r : ZMod q × ZMod q}
    (h : P w l (n • r)) : IsUnit n := by
  obtain ⟨A, B, hdet, _⟩ := h
  change A * (n * r.2) - B * (n * r.1) = 1 at hdet
  refine isUnit_of_dvd_one ⟨A * r.2 - B * r.1, ?_⟩
  rw [mul_sub, mul_left_comm n A, mul_left_comm n B, hdet]

variable (w : ℕ) (l : ℤ) {n : ZMod q}

/-- No positivity, primality, or squarefreeness assumption on the modulus is needed. -/
theorem not_P_smul (hn : ¬ IsUnit n) (r : ZMod q × ZMod q) : ¬ P w l (n • r) :=
  fun h ↦ hn (isUnit_of_P_smul h)

/-- Even an arbitrary further scalar cannot restore a determinant-one completion. -/
theorem P_smul_smul_eq_false (a : ZMod q) (hn : ¬ IsUnit n) (r : ZMod q × ZMod q) :
    P w l (a • (n • r)) = False := by
  rw [smul_comm a n r]
  exact propext (iff_false_intro (not_P_smul w l hn (a • r)))

/-- The bundled unit action used in Fourier sums over `(ZMod q)ˣ`. -/
theorem P_unit_smul_smul_eq_false (a : (ZMod q)ˣ) (hn : ¬ IsUnit n) (r : ZMod q × ZMod q) :
    P w l (a • (n • r)) = False :=
  P_smul_smul_eq_false w l (a : ZMod q) hn r

/-- Natural content not coprime to the level, with the same unit action. -/
theorem P_unit_smul_natCast_smul_eq_false (a : (ZMod q)ˣ) {j : ℕ} (hj : ¬ j.Coprime q)
    (r : ZMod q × ZMod q) : P w l (a • ((j : ZMod q) • r)) = False :=
  P_unit_smul_smul_eq_false w l a (fun h ↦ hj ((ZMod.isUnit_iff_coprime j q).mp h)) r

#print axioms isUnit_of_P_smul
#print axioms not_P_smul
#print axioms P_smul_smul_eq_false
#print axioms P_unit_smul_smul_eq_false
#print axioms P_unit_smul_natCast_smul_eq_false

end GoldbachBelowTwo.Hydra051.PairTest60
