import GoldbachBelowTwo.External.V7Port.Spectral.LargeSieveCusp

/-! R57. The lower-left gap and the full stabilizer in the right chart σ₁.
The translation parameter is fixed before the point of the upper half-plane. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped UpperHalfPlane MatrixGroups
open GoldbachBelowTwo.V7Port.Spectral

namespace GoldbachBelowTwo.Hydra051.StripMatrix57

variable {q : ℕ} {g : SL(2, ℤ)}

/-- The gap uses only the integrality of the original matrix, not the level condition. -/
theorem lower_left (hq : 0 < q) (g : SL(2, ℤ)) :
    ent ((sigmaCusp q 1)⁻¹ * (g : SL2R) * sigmaCusp q 1) 1 0 =
      (q : ℝ) * ((g 1 0 + g 1 1 - g 0 0 - g 0 1 : ℤ) : ℝ) := by
  calc
    _ = Real.sqrt (q : ℝ) ^ 2 * ((g 1 0 + g 1 1 - g 0 0 - g 0 1 : ℤ) : ℝ) := by
      simp only [ent, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        coe_sigmaCusp q 1 hq, Matrix.adjugate_fin_two_of, Matrix.mul_apply,
        Fin.sum_univ_two]
      generalize Real.sqrt (q : ℝ) = r
      simp; ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg q)]

/-- The sign is outside the entire translation matrix: for diagonal `-1` the
translation exponent is the negative of the upper-right entry. -/
theorem signed_translation {J M : SL2R} (hs : IsScalingMatrix q J)
    (hg : InGamma0 q (J * M * J⁻¹)) (hc : ent M 1 0 = 0) :
    ∃ n : ℤ, M = ((ModularGroup.T ^ n : SL(2, ℤ)) : SL2R) ∨
      M = -((ModularGroup.T ^ n : SL(2, ℤ)) : SL2R) := by
  obtain ⟨b, _, hb, hpm⟩ := (hs M).mp ⟨hc, hg⟩
  unfold ent at hb hc hpm
  rcases hpm with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · refine ⟨b, Or.inl ?_⟩
    ext i j
    change M i j = (((ModularGroup.T ^ b : SL(2, ℤ)) i j : ℤ) : ℝ)
    rw [ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · refine ⟨-b, Or.inr ?_⟩
    ext i j
    change M i j = -(((ModularGroup.T ^ (-b) : SL(2, ℤ)) i j : ℤ) : ℝ)
    rw [ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

/-- Matrix version. At level zero the first alternative is automatic. -/
theorem strip_matrix_form (hg : g ∈ CongruenceSubgroup.Gamma0 q) :
    let J := sigmaCusp q 1
    let M := J⁻¹ * (g : SL2R) * J
    (q : ℝ) ≤ |ent M 1 0| ∨ ∃ n : ℤ, M = ((ModularGroup.T ^ n : SL(2, ℤ)) : SL2R) ∨
      M = -((ModularGroup.T ^ n : SL(2, ℤ)) : SL2R) := by
  intro J M
  rcases Nat.eq_zero_or_pos q with hq | hq
  · left; rw [hq, Nat.cast_zero]; exact abs_nonneg _
  let k : ℤ := g 1 0 + g 1 1 - g 0 0 - g 0 1
  have he : ent M 1 0 = (q : ℝ) * k := lower_left hq g
  by_cases hk : k = 0
  · right
    have hs : IsScalingMatrix q J := by
      simpa only [mul_one] using isScalingMatrix_sigmaCusp q 1 hq (Nat.coprime_one_right q)
    apply signed_translation hs _ (by rw [he, hk, Int.cast_zero, mul_zero])
    rw [show J * M * J⁻¹ = (g : SL2R) by unfold M; group]
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg
    exact ⟨g.val, fun _ _ ↦ rfl, hg⟩
  · left
    have hk1 : (1 : ℤ) ≤ |k| := Int.add_one_le_of_lt (abs_pos.mpr hk)
    rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    exact le_mul_of_one_le_right (Nat.cast_nonneg q) (by exact_mod_cast hk1)

/-- The integral and real actions agree on the nose after the standard embedding. -/
theorem cast_smul (g : SL(2, ℤ)) (w : ℍ) : (g : SL2R) • w = g • w := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply (R := ℝ),
    UpperHalfPlane.coe_specialLinearGroup_apply (R := ℤ)]
  simp

/-- One integer works for the whole chart, not merely for one collision. -/
theorem strip_matrix (hg : g ∈ CongruenceSubgroup.Gamma0 q) :
    let J := sigmaCusp q 1
    let M := J⁻¹ * (g : SL2R) * J
    (q : ℝ) ≤ |ent M 1 0| ∨ ∃ n : ℤ, ∀ w : ℍ, M • w = (n : ℝ) +ᵥ w := by
  intro J M
  rcases strip_matrix_form hg with h | ⟨n, hn⟩
  · exact Or.inl h
  right
  refine ⟨n, fun w ↦ ?_⟩
  have ht : ((ModularGroup.T ^ n : SL(2, ℤ)) : SL2R) • w = (n : ℝ) +ᵥ w := by
    rw [cast_smul, UpperHalfPlane.modular_T_zpow_smul]
  rcases hn with hn | hn
  · exact (congrArg (fun A : SL2R ↦ A • w) hn).trans ht
  · exact (congrArg (fun A : SL2R ↦ A • w) hn).trans
      ((UpperHalfPlane.neg_smul (Matrix.SpecialLinearGroup.mapGL ℝ
        ((ModularGroup.T ^ n : SL(2, ℤ)) : SL2R)) w).trans ht)

/-- Pointwise form matching `HighStrip57.smul_eq_of_translation`. -/
theorem strip_matrix_at (hg : g ∈ CongruenceSubgroup.Gamma0 q) (w : ℍ) :
    let J := sigmaCusp q 1
    let M := J⁻¹ * (g : SL2R) * J
    (q : ℝ) ≤ |ent M 1 0| ∨ ∃ n : ℤ, M • w = (n : ℝ) +ᵥ w := by
  rcases strip_matrix hg with h | ⟨n, hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨n, hn w⟩

#check strip_matrix
#check strip_matrix_at
#print axioms lower_left
#print axioms signed_translation
#print axioms strip_matrix_form
#print axioms cast_smul
#print axioms strip_matrix
#print axioms strip_matrix_at

end GoldbachBelowTwo.Hydra051.StripMatrix57
