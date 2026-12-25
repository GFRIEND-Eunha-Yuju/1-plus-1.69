import Packet60
/-! Fourier inversion for any action of the units of the original modulus.
R59_RawFamily (2): the inverse occurs in the coefficient, not in the L-factor. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section
open scoped Classical ComplexConjugate
open Finset DirichletCharacter
namespace GoldbachBelowTwo.Hydra051.Character60
open Packet60
variable {q : ℕ} [NeZero q] {R : Type*} [MulAction (ZMod q)ˣ R]
variable (P : R → ℂ) (r : R)

/-- The original-modulus coefficient. Only the character is conjugated. -/
def b (χ : CharQ q) : ℂ :=
  (Fintype.card (ZMod q)ˣ : ℂ)⁻¹ *
    ∑ a : (ZMod q)ˣ, P (a • r) * χ (↑(a⁻¹) : ZMod q)

theorem b_eq (χ : CharQ q) :
    b P r χ = (Fintype.card (ZMod q)ˣ : ℂ)⁻¹ *
      ∑ a : (ZMod q)ˣ, P (a • r) * conj (χ (a : ZMod q)) := by
  unfold b
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  rw [map_units_inv, Complex.inv_eq_conj (unit_norm_eq_one χ a)]

/-- Translation by a unit multiplies each coefficient by the same character. -/
theorem b_smul (n : (ZMod q)ˣ) (χ : CharQ q) :
    b P (n • r) χ = b P r χ * χ (n : ZMod q) := by
  unfold b
  rw [mul_assoc (Fintype.card (ZMod q)ˣ : ℂ)⁻¹, sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight n) _ _ fun a ↦ ?_
  change P (a • n • r) * χ (↑(a⁻¹) : ZMod q) =
    P ((a * n) • r) * χ (↑((a * n)⁻¹) : ZMod q) * χ (n : ZMod q)
  have ha : (a * n)⁻¹ * n = a⁻¹ := by
    rw [mul_comm a n, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [mul_smul, mul_assoc, ← map_mul, ← Units.val_mul, ha]

/-- The forward formula, without a freeness hypothesis on the action. -/
theorem sum_b_mul (n : (ZMod q)ˣ) :
    (∑ χ : CharQ q, b P r χ * χ (n : ZMod q)) = P (n • r) := by
  have hp : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [b_eq, ZMod.card_units_eq_totient, mul_assoc (q.totient : ℂ)⁻¹, sum_mul]
  rw [← mul_sum, sum_comm]
  calc
    _ = (q.totient : ℂ)⁻¹ * ∑ a : (ZMod q)ˣ,
        P (a • r) * (if a = n then (q.totient : ℂ) else 0) := by
      congr 1
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← RawFourier59.dual n a, mul_sum]
      exact sum_congr rfl fun χ _ ↦ by ring
    _ = _ := by
      simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      rw [mul_comm (P (n • r)), inv_mul_cancel_left₀ hp]

theorem sum_b : (∑ χ : CharQ q, b P r χ) = P r := by
  simpa only [Units.val_one, map_one, mul_one, one_smul] using sum_b_mul P r (1 : (ZMod q)ˣ)

#check sum_b
#check b_smul
#print axioms b_eq
#print axioms b_smul
#print axioms sum_b_mul
#print axioms sum_b
end GoldbachBelowTwo.Hydra051.Character60
