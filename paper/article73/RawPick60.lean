import ZeroRow60
/-! Choose the sign in a genuine parabolic coset and normalize its integral bottom row.
The Euclidean translation is used only for the witnesses of `admits`, not for the coset. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
open GoldbachBelowTwo.V7Port.Spectral Review208
namespace GoldbachBelowTwo.Hydra051.RawPick60
open Projective59 OrbitRead59
variable {q : ℕ}

private lemma negative (i : Review189.IndexB q) (c : ↥(ZeroRow60.nonzero i)) :
    ∃ γ : GammaAt q, Quotient.mk _ γ = c.val ∧ ent ((frame i).mat⁻¹ * γ.1) 1 0 < 0 := by
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep c.val
  rcases lt_or_gt_of_ne (c.property γ hγ) with h | h
  · exact ⟨γ, hγ, h⟩
  have hn : InGamma0 q (-γ.1) := by
    obtain ⟨M, hM, hd⟩ := γ.2
    refine ⟨-M, ?_, dvd_neg.mpr hd⟩
    intro r s
    change -ent γ.1 r s = ((-M r s : ℤ) : ℝ)
    rw [hM, Int.cast_neg]
  let δ : GammaAt q := ⟨-γ.1, hn⟩
  refine ⟨δ, Eq.trans ?_ hγ, ?_⟩
  · apply Quotient.sound
    change ent ((chart i)⁻¹ * (-γ.1 * γ.1⁻¹) * chart i) 1 0 = 0
    rw [neg_mul, mul_inv_cancel, mul_neg, mul_one, neg_mul, inv_mul_cancel]
    change -ent (1 : SL2R) 1 0 = 0
    simp [ent]
  · change ent ((frame i).mat⁻¹ * (-γ.1)) 1 0 < 0
    rw [mul_neg]
    exact neg_neg_of_pos h

private lemma normalize (i : Review189.IndexB q) (A B L R : ℤ)
    (hL : L < 0) (hdet : A*R - B*L = 1)
    (hlevel : (q:ℤ) ∣ (i.1.val:ℤ)*A + lower i*L) :
    ∃ (C D : ℕ) (j : ℤ), 0 < C ∧ D < C*i.1.val ∧ admits i C D ∧
      L = -((C*i.1.val : ℕ) : ℤ) ∧ R = (D:ℤ) + ((C*i.1.val : ℕ) : ℤ)*j := by
  have hw := Nat.pos_of_mem_divisors i.1.property
  have hwq : (i.1.val:ℤ) ∣ (q:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors i.1.property)
  have hwL : (i.1.val:ℤ) ∣ L := by
    obtain ⟨u, v, he, _⟩ := lift_det i
    have hc : IsCoprime (i.1.val:ℤ) (lower i) := ⟨-v, u, by linear_combination he⟩
    apply hc.dvd_of_dvd_mul_left
    exact (dvd_add_right (dvd_mul_right _ A)).mp (dvd_trans hwq hlevel)
  obtain ⟨r, hr⟩ := dvd_neg.mpr hwL
  have hrp : 0 < r := by
    have hpos : 0 < (i.1.val:ℤ)*r := hr ▸ neg_pos.mpr hL
    exact pos_of_mul_pos_right hpos (Int.natCast_nonneg _)
  let C := r.toNat
  have hC : 0 < C := by unfold C; omega
  have hl : L = -((C*i.1.val : ℕ) : ℤ) := by
    rw [Nat.cast_mul, show (C:ℤ) = r from Int.toNat_of_nonneg hrp.le, mul_comm r, ← hr, neg_neg]
  let N : ℤ := (C*i.1.val : ℕ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hC hw)
  let D := (R % N).toNat
  let j := R / N
  have hd : (D:ℤ) = R % N := Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne')
  have hD : D < C*i.1.val := by
    have hlt : (D:ℤ) < N := hd ▸ Int.emod_lt_of_pos R hN
    unfold N at hlt
    exact_mod_cast hlt
  have hR : R = (D:ℤ) + ((C*i.1.val : ℕ) : ℤ)*j := by
    rw [hd]
    exact (Int.emod_add_mul_ediv R N).symm
  refine ⟨C, D, j, hC, hD, ⟨A, B + A*j, ?_, ?_⟩, hl, hR⟩
  · rw [hR, hl, Nat.cast_mul] at hdet
    linear_combination hdet
  · rw [hl, Nat.cast_mul, mul_comm (C:ℤ), ← neg_mul] at hlevel
    exact hlevel

/-- Every nonzero coset has an oriented representative with an admissible residue. -/
theorem pick {q : ℕ} (i : Review189.IndexB q) (c : ↥(ZeroRow60.nonzero i)) :
    ∃ (γ : Review208.GammaAt q) (C D : ℕ) (j : ℤ),
      Quotient.mk _ γ = c.val ∧ 0 < C ∧ D < C*i.1.val ∧ OrbitRead59.admits i C D ∧
      ent ((Projective59.frame i).mat⁻¹*γ.1) 1 0 = -((C*i.1.val:ℕ):ℝ) ∧
      ent ((Projective59.frame i).mat⁻¹*γ.1) 1 1 = (D:ℝ)+((C*i.1.val:ℕ):ℝ)*j := by
  obtain ⟨γ, hγ, hneg⟩ := negative i c
  obtain ⟨P, hP, hq⟩ := γ.2
  have h1 : InGamma0 1 γ.1 := ⟨P, hP, by simp⟩
  obtain ⟨M, hM, _⟩ := inGamma0_mul (inGamma0_inv (integral (frame i))) h1
  have hdet := Review200.PrintedRaw.det_one ((frame i).mat⁻¹ * γ.1)
  simp only [hM] at hdet hneg
  have he : P 1 0 = (i.1.val:ℤ)*M 0 0 + lower i*M 1 0 := by
    apply Int.cast_injective (α := ℝ)
    calc
      (P 1 0:ℝ) = ent ((frame i).mat * ((frame i).mat⁻¹ * γ.1)) 1 0 := by
        rw [mul_inv_cancel_left, hP]
      _ = _ := by
        rw [lsEnt_mul, hM, hM, Int.cast_add, Int.cast_mul, Int.cast_mul]
        rfl
  rw [he] at hq
  obtain ⟨C, D, j, hC, hD, ha, hl, hr⟩ := normalize i (M 0 0) (M 0 1) (M 1 0) (M 1 1)
    (by exact_mod_cast hneg) (by exact_mod_cast hdet) hq
  refine ⟨γ, C, D, j, hγ, hC, hD, ha, ?_, ?_⟩
  · simp only [hM, hl, Int.cast_neg, Int.cast_natCast]
  · simp only [hM, hr, Int.cast_add, Int.cast_mul, Int.cast_natCast]

#print axioms pick
end GoldbachBelowTwo.Hydra051.RawPick60
