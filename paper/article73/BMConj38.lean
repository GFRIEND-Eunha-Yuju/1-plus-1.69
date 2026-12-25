import EndJournal37

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open GoldbachBelowTwo.V7Port.Spectral

namespace GoldbachBelowTwo.Hydra051.Bridge38

/-- For an integral lift, conjugating an upper triangular element imposes exactly
    the width condition on its integral translation, also at level zero. -/
theorem conj_iff (q : ℕ) (u : Review200.PrintedRaw.Lift) (g : SL2R) (hg : ent g 1 0 = 0) :
    InGamma0 q (u.mat * g * u.mat⁻¹) ↔
      ∃ j : ℤ, ent g 0 1 = j ∧ (q : ℤ) ∣ u.c ^ 2 * j ∧
        ((ent g 0 0 = 1 ∧ ent g 1 1 = 1) ∨ (ent g 0 0 = -1 ∧ ent g 1 1 = -1)) := by
  have hu : InGamma0 1 u.mat := inGamma0_intSL 1 u.a u.b u.c u.d u.det (by simp)
  have lower (x j : ℤ) (hx : ent (u.mat * g * u.mat⁻¹) 1 0 = x) (hj : ent g 0 1 = j)
      (hs : (ent g 0 0 = 1 ∧ ent g 1 1 = 1) ∨ (ent g 0 0 = -1 ∧ ent g 1 1 = -1)) :
      (q : ℤ) ∣ x ↔ (q : ℤ) ∣ u.c ^ 2 * j := by
    have he : ent g 0 0 = ent g 1 1 := by
      rcases hs with ⟨ha,hd⟩ | ⟨ha,hd⟩ <;> exact ha.trans hd.symm
    have hreal : (x : ℝ) = ((-(u.c ^ 2 * j) : ℤ) : ℝ) := by
      rw [← hx]
      simp only [lsEnt_mul, (lsEnt_inv u.mat).1, (lsEnt_inv u.mat).2.2.1, hg, hj, he,
        show ent u.mat 1 0 = (u.c : ℝ) from rfl, show ent u.mat 1 1 = (u.d : ℝ) from rfl]
      push_cast
      ring
    have hch : x = -(u.c ^ 2 * j) := by exact_mod_cast hreal
    rw [hch, dvd_neg]
  constructor
  · rintro ⟨M,hM,hq⟩
    have h1 : InGamma0 1 (u.mat * g * u.mat⁻¹) := ⟨M,hM,by simp⟩
    have hi := inGamma0_mul (inGamma0_mul (inGamma0_inv hu) h1) hu
    rw [show u.mat⁻¹ * (u.mat * g * u.mat⁻¹) * u.mat = g by group] at hi
    obtain ⟨j,_,hj,hs⟩ := (isScalingMatrix_one 1 g).mp ⟨hg,by simpa using hi⟩
    exact ⟨j,hj,(lower _ j (hM 1 0) hj hs).mp hq,hs⟩
  · rintro ⟨j,hj,hq,hs⟩
    have hi : InGamma0 1 g := by
      simpa using ((isScalingMatrix_one 1 g).mpr ⟨j,hg,hj,hs⟩).2
    obtain ⟨M,hM,_⟩ := inGamma0_mul (inGamma0_mul hu hi) (inGamma0_inv hu)
    exact ⟨M,hM,(lower _ j (hM 1 0) hj hs).mpr hq⟩

#print axioms conj_iff
end GoldbachBelowTwo.Hydra051.Bridge38
