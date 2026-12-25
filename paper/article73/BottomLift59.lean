import BottomRow59
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Coprime.Lemmas
/-! Bottom row with an actual lift, and the full translation lattice. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace GoldbachBelowTwo.Hydra051.BottomRow59
variable {w R C D : ℕ} {r u v : ℤ}

theorem exists_lift (hw : 0 < w) (a : (ZMod (w.gcd R))ˣ) :
    ∃ u v r : ℤ, u*r-w*v=1 ∧ (u : ZMod (w.gcd R)) = a.val := by
  let : NeZero w := ⟨hw.ne'⟩
  obtain ⟨x,hx⟩ := ZMod.unitsMap_surjective (Nat.gcd_dvd_left w R) a
  obtain ⟨r,b,h⟩ := (ZMod.val_coe_unit_coprime x).isCoprime
  refine ⟨x.val.val,-b,r,by linear_combination h,?_⟩
  rw [Int.cast_natCast, ← hx, ZMod.unitsMap_val, ← ZMod.cast_natCast (Nat.gcd_dvd_left w R),
    ZMod.natCast_zmod_val]

/-- No coprimality or congruence preconditions are required on the left. -/
theorem test_iff (hw : 0 < w) (a : (ZMod (w.gcd R))ˣ)
    (hm : u*r-w*v=1) (ha : (u : ZMod (w.gcd R)) = a.val) :
    (∃ A B : ℤ, A*D+(w:ℤ)*C*B=1 ∧ (w:ℤ)*R ∣ (w:ℤ)*A+r*(-(w:ℤ)*C)) ↔
      D.Coprime (C*w) ∧ C.Coprime R ∧ a.val = (C : ZMod (w.gcd R))*D := by
  simp only [level_iff (by exact_mod_cast hw.ne' : (w:ℤ) ≠ 0)]
  change (∃ A B, Row w R C D r A B) ↔ _
  rw [admissible_iff hm, ← ha, ← Nat.cast_mul, ← Nat.isCoprime_iff_coprime,
    ← Nat.isCoprime_iff_coprime, Nat.mul_comm C w, Nat.cast_mul]
  have eqv := ZMod.intCast_eq_intCast_iff_dvd_sub u ((C:ℤ)*D) (Nat.gcd w R)
  push_cast at eqv
  simp only [Nat.cast_mul,eqv]
  <;> rfl

/-- If two level-compatible completions exist, they differ by a translation. -/
theorem same_row {w R C D A B A' B' : ℤ} (h : Row w R C D r A B)
    (h' : Row w R C D r A' B') :
    ∃ j : ℤ, A' = A-j*(w*C) ∧ B'=B+j*D ∧ R ∣ w*C*j := by
  let j := A*B'-A'*B
  have ha : A' = A-j*(w*C) := by
    unfold j
    linear_combination A*h'.1 - A'*h.1
  have hb : B' = B+j*D := by
    unfold j
    linear_combination B*h'.1 - B'*h.1
  exact ⟨j,ha,hb,(translate_iff h j).mp (by rwa [← ha, ← hb])⟩

/-- Width `H = R/gcd(w,R)` is exact: neither a subgroup nor a multiple cover. -/
theorem width (hR : 0 < R) (hC : C.Coprime R) (j : ℤ) :
    (R:ℤ) ∣ (w:ℤ)*C*j ↔ (↑(R/(w.gcd R)) : ℤ) ∣ j := by
  let g := w.gcd R
  have hg : 0 < g := Nat.gcd_pos_of_pos_right w hR
  have h₁ : (g:ℤ) * (↑(R/g):ℤ) = R := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right w R)
  have h₂ : (g:ℤ) * (↑(w/g):ℤ) = w := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left w R)
  have hc : IsCoprime (↑(R/g):ℤ) (↑(w/g):ℤ) := (Nat.coprime_div_gcd_div_gcd hg).symm.isCoprime
  rw [mul_comm (w:ℤ) (C:ℤ),mul_assoc,hC.symm.isCoprime.dvd_mul_left_iff,← h₁,← h₂,mul_assoc,
    mul_dvd_mul_iff_left (by exact_mod_cast hg.ne' : (g:ℤ) ≠ 0),hc.dvd_mul_left_iff]

#print axioms exists_lift
#print axioms test_iff
#print axioms same_row
#print axioms width
end GoldbachBelowTwo.Hydra051.BottomRow59
