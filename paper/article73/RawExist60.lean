import ZeroRow60
/-! Realize and read the signed bottom row before width scaling, for every integer shift. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw
namespace GoldbachBelowTwo.Hydra051.RawExist60
open Projective59 OrbitRead59
variable {q : ℕ}

private lemma first_col (i : IndexB q) (g : SL2R) (A : ℤ) (C : ℕ)
    (ha : ent g 0 0 = (A : ℝ)) (hc : ent g 1 0 = -((C * i.1.val : ℕ) : ℝ)) :
    ent ((frame i).mat * g) 1 0 =
      (((i.1.val : ℤ) * A + lower i * (-(i.1.val : ℤ) * C) : ℤ) : ℝ) := by
  rw [lsEnt_mul, ha, hc, show ent (frame i).mat 1 0 = ((i.1.val : ℤ) : ℝ) from rfl,
    show ent (frame i).mat 1 1 = (lower i : ℝ) from rfl]
  push_cast
  ring

/-- Multiply the chosen frame by the integral completion translated on the right by -j. -/
theorem realize (i : Review189.IndexB q) {C D : ℕ} (h : OrbitRead59.admits i C D) (j : ℤ) :
    ∃ γ : Review208.GammaAt q,
      ent ((Projective59.frame i).mat⁻¹ * γ.1) 1 0 = -((C * i.1.val : ℕ) : ℝ) ∧
      ent ((Projective59.frame i).mat⁻¹ * γ.1) 1 1 = (D : ℝ) + ((C * i.1.val : ℕ) : ℝ) * j := by
  obtain ⟨A, B, hdet, hq⟩ := h
  let v : Lift := ⟨A, B - A * j, -((C : ℤ) * i.1.val), D + (C : ℤ) * i.1.val * j, by
    linear_combination hdet⟩
  have hc : ent v.mat 1 0 = -((C * i.1.val : ℕ) : ℝ) := by
    change ((-((C : ℤ) * i.1.val) : ℤ) : ℝ) = _
    push_cast
    rfl
  have hd : ent v.mat 1 1 = (D : ℝ) + ((C * i.1.val : ℕ) : ℝ) * j := by
    change (((D : ℤ) + (C : ℤ) * i.1.val * j : ℤ) : ℝ) = _
    push_cast
    rfl
  obtain ⟨M, hM, _⟩ := inGamma0_mul (integral (frame i)) (integral v)
  have he := Int.cast_injective (α := ℝ) ((hM 1 0).symm.trans (first_col i v.mat A C rfl hc))
  refine ⟨⟨(frame i).mat * v.mat, M, hM, by rw [he]; exact hq⟩, ?_⟩
  simpa only [inv_mul_cancel_left] using And.intro hc hd

/-- Undo the same translation in the upper right entry, without imposing a range on D. -/
theorem read (i : Review189.IndexB q) {C D : ℕ} (j : ℤ) (γ : Review208.GammaAt q)
    (hc : ent ((Projective59.frame i).mat⁻¹ * γ.1) 1 0 = -((C * i.1.val : ℕ) : ℝ))
    (hd : ent ((Projective59.frame i).mat⁻¹ * γ.1) 1 1 =
      (D : ℝ) + ((C * i.1.val : ℕ) : ℝ) * j) : OrbitRead59.admits i C D := by
  obtain ⟨N, hN, hq⟩ := γ.2
  have hi : InGamma0 1 γ.1 := ⟨N, hN, by simp⟩
  let g := (frame i).mat⁻¹ * γ.1
  obtain ⟨M, hM, _⟩ := inGamma0_mul (inGamma0_inv (integral (frame i))) hi
  have he := first_col i g (M 0 0) C (hM 0 0) hc
  have hg : (frame i).mat * g = γ.1 := mul_inv_cancel_left _ _
  rw [hg] at he
  have hl := Int.cast_injective (α := ℝ) ((hN 1 0).symm.trans he)
  have hdet : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two, ent] using g.2
  unfold g at hdet
  rw [hM 0 0, hd, hM 0 1, hc] at hdet
  have hz : M 0 0 * (D + (C : ℤ) * i.1.val * j) - M 0 1 * (-((C : ℤ) * i.1.val)) = 1 := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    simpa only [Nat.cast_mul] using hdet
  refine ⟨M 0 0, M 0 1 + M 0 0 * j, ?_, by rw [← hl]; exact hq⟩
  linear_combination hz

#print axioms realize
#print axioms read
end GoldbachBelowTwo.Hydra051.RawExist60
