import ScalarRoot63

/-! Reversing the two Fricke charts preserves the very same matrices,
not just their lower-left entries. In particular the frequencies do not move. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Matrix
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review200.PrintedRaw (fricke)

namespace GoldbachBelowTwo.Hydra051.Reverse64
variable {q : ℕ}

/-- For `g = [a,b; q*c,d]`, the matrix `W*g*W` is `[-d,c; q*b,-a]`. -/
theorem sandwich (hq : 0 < q) {g : SL2R} (hg : InGamma0 q g) :
    InGamma0 q (fricke q hq * g * fricke q hq) := by
  obtain ⟨M, hM, c, hc⟩ := hg
  have hn : Real.sqrt (q : ℝ) ≠ 0 := by positivity
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  refine ⟨!![-M 1 1, c; (q : ℤ) * M 0 1, -M 0 0], ?_, dvd_mul_right _ (M 0 1)⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [lsEnt_mul, hM, hc] <;> simp [fricke, ent] <;>
    field_simp <;> rw [hs]
  ring

/-- Transport any predicate on the whole product. The inverse sandwich is
obtained by applying the forward sandwich to `g⁻¹` and then inverting. -/
theorem transport (hq : 0 < q) (P : SL2R → Prop) :
    (∃ g : SL2R, InGamma0 q g ∧ P ((fricke q hq)⁻¹ * g * 1)) ↔
    (∃ g : SL2R, InGamma0 q g ∧ P ((1 : SL2R)⁻¹ * g * fricke q hq)) := by
  simp only [mul_one, inv_one, one_mul]
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨(fricke q hq)⁻¹ * g * (fricke q hq)⁻¹, ?_, ?_⟩
    · simpa only [mul_inv_rev, inv_inv, mul_assoc] using
        inGamma0_inv (sandwich hq (inGamma0_inv hg))
    · rwa [mul_assoc _ (fricke q hq)⁻¹, inv_mul_cancel, mul_one]
  · rintro ⟨g, hg, h⟩
    refine ⟨_, sandwich hq hg, ?_⟩
    rwa [← mul_assoc, inv_mul_cancel_left]

theorem moduli (hq : 0 < q) :
    modulusSet q (fricke q hq) 1 = modulusSet q 1 (fricke q hq) := by
  apply Set.ext
  intro γ
  exact and_congr Iff.rfl (transport hq (fun A => ent A 1 0 = γ))

theorem reps (hq : 0 < q) (γ : ℝ) :
    doubleCosetReps q (fricke q hq) 1 γ = doubleCosetReps q 1 (fricke q hq) γ := by
  apply Set.ext
  intro p
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  exact transport hq (fun A => ent A 1 0 = γ ∧ ent A 0 0 = p.1 ∧ ent A 1 1 = p.2)

/-- Identical ordered representatives at every modulus; no summability or
support hypotheses on the geometric test are needed. -/
theorem side (hq : 0 < q) (m n : ℤ) (f : ℝ → ℂ) :
    kloostermanSide q (fricke q hq) 1 m n f =
    kloostermanSide q 1 (fricke q hq) m n f := by
  unfold kloostermanSide
  rw [moduli hq]
  simp only [kloostermanSum, reps hq]

#print axioms side
end GoldbachBelowTwo.Hydra051.Reverse64
