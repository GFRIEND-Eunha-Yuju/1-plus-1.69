import EndJournal37

/-! Normalize a lifted cusp by the positive square root of its integral width. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu Review208

namespace GoldbachBelowTwo.Hydra051.Bridge38

/-- The width criterion and the upper triangular stabilizer of `u.mat` give a
width-one chart with the same projective cusp as the lift. -/
theorem scale_lift {q : ℕ} (u : Review200.PrintedRaw.Lift) (w : ℤ) (hw : 0 < w)
    (hd : ∀ j : ℤ, (q : ℤ) ∣ u.c ^ 2 * j ↔ w ∣ j)
    (hc : ∀ g : SL2R, ent g 1 0 = 0 →
      (InGamma0 q (u.mat * g * u.mat⁻¹) ↔
        ∃ j : ℤ, ent g 0 1 = j ∧ (q : ℤ) ∣ u.c ^ 2 * j ∧
          ((ent g 0 0 = 1 ∧ ent g 1 1 = 1) ∨ (ent g 0 0 = -1 ∧ ent g 1 1 = -1)))) :
    ∃ σ : SL2R, IsScalingMatrix q σ ∧ ent (σ⁻¹ * u.mat) 1 0 = 0 := by
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  let s := Real.sqrt (w : ℝ)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hw').ne'
  have hs2 : s ^ 2 = (w : ℝ) := Real.sq_sqrt hw'.le
  let D : SL2R := ⟨!![s, 0; 0, s⁻¹], by rw [Matrix.det_fin_two_of]; simp [hs]⟩
  have d00 : ent D 0 0 = s := rfl
  have d01 : ent D 0 1 = 0 := rfl
  have d10 : ent D 1 0 = 0 := rfl
  have d11 : ent D 1 1 = s⁻¹ := rfl
  obtain ⟨ia, ib, ic, id'⟩ := lsEnt_inv D
  refine ⟨u.mat * D, ?_, ?_⟩
  · intro g
    by_cases hg : ent g 1 0 = 0
    case neg => simp [hg]
    let G := D * g * D⁻¹
    have he : u.mat * D * g * (u.mat * D)⁻¹ = u.mat * G * u.mat⁻¹ := by
      unfold G
      group
    -- Conjugation preserves the two diagonal signs and multiplies the shear by w.
    have entries : ent G 1 0 = 0 ∧ ent G 0 1 = (w : ℝ) * ent g 0 1 ∧
        ent G 0 0 = ent g 0 0 ∧ ent G 1 1 = ent g 1 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [G, lsEnt_mul, ia, ib, ic, id', d00, d01, d10, d11, hg,
          neg_zero, mul_zero, zero_mul, add_zero, zero_add]
      · rw [mul_right_comm, ← sq, hs2]
      · rw [mul_right_comm, mul_inv_cancel₀ hs, one_mul]
      · rw [mul_right_comm, inv_mul_cancel₀ hs, one_mul]
    obtain ⟨h10, h01, h00, h11⟩ := entries
    rw [he, hc G h10, h01, h00, h11]
    constructor
    · rintro ⟨_, j, hj, hjd, hsign⟩
      obtain ⟨k, rfl⟩ := (hd j).mp hjd
      rw [Int.cast_mul] at hj
      exact ⟨k, hg, mul_left_cancel₀ hw'.ne' hj, hsign⟩
    · rintro ⟨k, _, hk, hsign⟩
      exact ⟨hg, w * k, by rw [hk, Int.cast_mul], (hd _).mpr (dvd_mul_right w k), hsign⟩
  · rw [show (u.mat * D)⁻¹ * u.mat = D⁻¹ by group, ic, d10, neg_zero]

#print axioms scale_lift
end GoldbachBelowTwo.Hydra051.Bridge38
