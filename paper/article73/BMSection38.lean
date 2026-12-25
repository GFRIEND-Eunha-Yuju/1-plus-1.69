import EndJournal37
/-! A section of the height orbits covers every nonzero integral column once
scaling matrices are available for unimodular lifts. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical Matrix UpperHalfPlane
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu Review208
open Review200.PrintedRaw
namespace GoldbachBelowTwo.Hydra051.Bridge38

/-- Pick one scaling matrix per seed. Bézout supplies a primitive lift of each
projective point, and orbit equality transports it to the chosen representative. -/
theorem seed_section (q : ℕ)
    (hs : ∀ u : Review200.PrintedRaw.Lift, ∃ σ : SL2R,
      IsScalingMatrix q σ ∧ ent (σ⁻¹ * u.mat) 1 0 = 0) :
    ∃ σ : Review205.Seeds q → SL2R, (∀ i, IsScalingMatrix q (σ i)) ∧
      (∀ i, i.val = Review205.orbit q (σ i)) ∧ Review200.PrintedRaw.Covers q σ := by
  have reps : ∀ i : Review205.Seeds q, ∃ τ : SL2R,
      IsScalingMatrix q τ ∧ i.val = Review205.orbit q τ := fun i ↦ i.property
  choose σ hσ ho using reps
  refine ⟨σ, hσ, ho, ?_⟩
  intro x y hxy
  let g := (x.gcd y : ℤ)
  have hg : g ≠ 0 := Int.natCast_ne_zero.mpr (Int.gcd_pos_iff.mpr hxy).ne'
  have hx : g * (x / g) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have hy : g * (y / g) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have hd : x / g * x.gcdA y - (-x.gcdB y) * (y / g) = 1 := by
    apply mul_left_cancel₀ hg
    rw [mul_sub, ← mul_assoc, hx, mul_left_comm g, hy, mul_one]
    linear_combination -(Int.gcd_eq_gcd_ab x y)
  let u : Review200.PrintedRaw.Lift := ⟨x / g, -x.gcdB y, y / g, x.gcdA y, hd⟩
  obtain ⟨τ, hτ, hp⟩ := hs u
  have hcol : ent τ 0 0 * (y : ℝ) = ent τ 1 0 * (x : ℝ) := by
    rw [lsEnt_mul, (lsEnt_inv τ).2.2.1, (lsEnt_inv τ).2.2.2] at hp
    change -ent τ 1 0 * ((x / g : ℤ) : ℝ) + ent τ 0 0 * ((y / g : ℤ) : ℝ) = 0 at hp
    rw [← hx, ← hy, Int.cast_mul, Int.cast_mul]
    linear_combination (g : ℝ) * hp
  let i : Review205.Seeds q := ⟨Review205.orbit q τ, τ, hτ, rfl⟩
  obtain ⟨γ, hγ, he⟩ := (same_iff_orbit hτ (hσ i)).mpr (ho i)
  refine ⟨i, γ, hγ, ?_⟩
  let b := τ⁻¹ * γ * σ i
  have hb : ent b 1 0 = 0 := he
  rw [show γ * σ i = τ * b by unfold b; group]
  simp only [lsEnt_mul, hb, mul_zero, add_zero]
  linear_combination (ent b 0 0) * hcol

#print axioms seed_section
end GoldbachBelowTwo.Hydra051.Bridge38
