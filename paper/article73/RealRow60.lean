import RawExist60
/-! Signed integral rows in the unscaled frame, including the parabolic row. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw
namespace GoldbachBelowTwo.Hydra051.RealRow60
open Projective59
variable {q : ℕ} {c d : ℤ}

/-- An integral completion of the prescribed row satisfying the original level test. -/
def admits (i : IndexB q) (c d : ℤ) : Prop :=
  ∃ A B : ℤ, A * d - B * c = 1 ∧
    (q : ℤ) ∣ (i.1.val : ℤ) * A + OrbitRead59.lower i * c

private lemma first_col (i : IndexB q) (g : SL2R) (A c : ℤ)
    (ha : ent g 0 0 = (A : ℝ)) (hc : ent g 1 0 = (c : ℝ)) :
    ent ((frame i).mat * g) 1 0 =
      (((i.1.val : ℤ) * A + OrbitRead59.lower i * c : ℤ) : ℝ) := by
  rw [lsEnt_mul, ha, hc, show ent (frame i).mat 1 0 = ((i.1.val : ℤ) : ℝ) from rfl,
    show ent (frame i).mat 1 1 = (OrbitRead59.lower i : ℝ) from rfl]
  simp only [Int.cast_add, Int.cast_mul]

/-- No division by the first entry, and no restriction on either sign. -/
theorem realize (i : IndexB q) (h : admits i c d) :
    ∃ γ : GammaAt q, ent ((frame i).mat⁻¹ * γ.1) 1 0 = (c : ℝ) ∧
      ent ((frame i).mat⁻¹ * γ.1) 1 1 = (d : ℝ) := by
  obtain ⟨A, B, hdet, hq⟩ := h
  let v : Lift := ⟨A, B, c, d, hdet⟩
  obtain ⟨M, hM, _⟩ := inGamma0_mul (integral (frame i)) (integral v)
  have he := Int.cast_injective (α := ℝ) ((hM 1 0).symm.trans (first_col i v.mat A c rfl rfl))
  refine ⟨⟨(frame i).mat * v.mat, M, hM, by rw [he]; exact hq⟩, ?_⟩
  simp only [inv_mul_cancel_left]
  exact ⟨rfl, rfl⟩

/-- Every actual representative supplies an integral row and a level-compatible completion. -/
theorem exists_row (i : IndexB q) (γ : GammaAt q) :
    ∃ c d : ℤ, ent ((frame i).mat⁻¹ * γ.1) 1 0 = (c : ℝ) ∧
      ent ((frame i).mat⁻¹ * γ.1) 1 1 = (d : ℝ) ∧ admits i c d := by
  obtain ⟨N, hN, hq⟩ := γ.2
  have hi : InGamma0 1 γ.1 := ⟨N, hN, by simp⟩
  let g := (frame i).mat⁻¹ * γ.1
  obtain ⟨M, hM, _⟩ := inGamma0_mul (inGamma0_inv (integral (frame i))) hi
  have he := first_col i g (M 0 0) (M 1 0) (hM 0 0) (hM 1 0)
  have hg : (frame i).mat * g = γ.1 := mul_inv_cancel_left _ _
  rw [hg] at he
  have hl := Int.cast_injective (α := ℝ) ((hN 1 0).symm.trans he)
  have hdet : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two, ent] using g.2
  unfold g at hdet
  rw [hM 0 0, hM 1 1, hM 0 1, hM 1 0] at hdet
  exact ⟨M 1 0, M 1 1, hM 1 0, hM 1 1, M 0 0, M 0 1,
    by exact_mod_cast hdet, by rw [← hl]; exact hq⟩

theorem read (i : IndexB q) (γ : GammaAt q)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = (c : ℝ))
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (d : ℝ)) : admits i c d := by
  obtain ⟨c', d', hc', hd', h⟩ := exists_row i γ
  have ec := Int.cast_injective (α := ℝ) (hc'.symm.trans hc)
  have ed := Int.cast_injective (α := ℝ) (hd'.symm.trans hd)
  rwa [ec, ed] at h

theorem admits_iff (i : IndexB q) (c d : ℤ) :
    admits i c d ↔ ∃ γ : GammaAt q, ent ((frame i).mat⁻¹ * γ.1) 1 0 = (c : ℝ) ∧
      ent ((frame i).mat⁻¹ * γ.1) 1 1 = (d : ℝ) := by
  exact ⟨realize i, fun ⟨γ, hc, hd⟩ ↦ read i γ hc hd⟩

/-- Negate both rows, so the determinant stays one while the level entry changes sign. -/
theorem neg {i : IndexB q} (h : admits i c d) : admits i (-c) (-d) := by
  obtain ⟨A, B, hdet, hq⟩ := h
  refine ⟨-A, -B, by simpa only [neg_mul_neg] using hdet, ?_⟩
  rw [mul_neg, mul_neg, ← neg_add, dvd_neg]
  exact hq

theorem neg_iff (i : IndexB q) (c d : ℤ) : admits i (-c) (-d) ↔ admits i c d :=
  ⟨fun h ↦ by simpa only [neg_neg] using neg h, neg⟩

theorem det_coprime {A B : ℤ} (h : A * d - B * c = 1) : IsCoprime c d :=
  ⟨-B, A, by linear_combination h⟩

theorem coprime {i : IndexB q} (h : admits i c d) : IsCoprime c d := by
  obtain ⟨_, _, hdet, _⟩ := h
  exact det_coprime hdet

/-- At first entry zero the level test is still present, and the other entry is a unit. -/
theorem zero_iff (i : IndexB q) (d : ℤ) :
    admits i 0 d ↔ (q : ℤ) ∣ (i.1.val : ℤ) ∧ (d = 1 ∨ d = -1) := by
  constructor
  · rintro ⟨A, B, hdet, hq⟩
    simp only [mul_zero, sub_zero, add_zero] at hdet hq
    have hw := dvd_mul_of_dvd_left hq d
    rw [mul_assoc, hdet, mul_one] at hw
    exact ⟨hw, Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨A, by rw [mul_comm, hdet]⟩)⟩
  · rintro ⟨hw, h⟩
    have hp : admits i 0 1 := ⟨1, 0, by simp, by simpa only [mul_one, mul_zero, add_zero] using hw⟩
    rcases h with rfl | rfl
    · exact hp
    · simpa only [neg_zero] using neg hp

/-- Compatibility with the previously unfolded natural row, for every translation. -/
theorem shift_iff (i : IndexB q) (C D : ℕ) (j : ℤ) :
    admits i (-((C * i.1.val : ℕ) : ℤ)) ((D : ℤ) + ((C * i.1.val : ℕ) : ℤ) * j) ↔
      OrbitRead59.admits i C D := by
  rw [admits_iff]
  simp only [Int.cast_neg, Int.cast_natCast, Int.cast_add, Int.cast_mul]
  exact ⟨fun ⟨γ, hc, hd⟩ ↦ RawExist60.read i j γ hc hd, fun h ↦ RawExist60.realize i h j⟩

#print axioms realize
#print axioms exists_row
#print axioms read
#print axioms admits_iff
#print axioms neg
#print axioms neg_iff
#print axioms det_coprime
#print axioms coprime
#print axioms zero_iff
#print axioms shift_iff
end GoldbachBelowTwo.Hydra051.RealRow60
