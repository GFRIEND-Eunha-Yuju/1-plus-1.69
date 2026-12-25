import ZeroRow60

/-! The raw integral lower row, up to a simultaneous sign, identifies a parabolic coset.
The width scaling belongs to the chart and is not applied to the entries in `class_iff`. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu Review208
namespace GoldbachBelowTwo.Hydra051.RawClass60
open Projective59
variable {q : ℕ}

/-- Only the relative matrix needs to be integral. No nonzero entry is required. -/
theorem rows_iff {x y : SL2R} (hint : InGamma0 1 (x * y⁻¹)) :
    ent (x * y⁻¹) 1 0 = 0 ↔
      (ent x 1 0 = ent y 1 0 ∧ ent x 1 1 = ent y 1 1) ∨
      (ent x 1 0 = -ent y 1 0 ∧ ent x 1 1 = -ent y 1 1) := by
  constructor
  · intro hc
    obtain ⟨_, _, _, hs⟩ := (isScalingMatrix_one 1 (x * y⁻¹)).mp ⟨hc, by simpa using hint⟩
    have he (j : Fin 2) : ent x 1 j = ent (x * y⁻¹) 1 1 * ent y 1 j := by
      calc
        ent x 1 j = ent (x * y⁻¹ * y) 1 j := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = _ := by rw [lsEnt_mul, hc, zero_mul, zero_add]
    rcases hs with ⟨_, hd⟩ | ⟨_, hd⟩
    · simp only [hd, one_mul] at he
      exact Or.inl ⟨he 0, he 1⟩
    · simp only [hd, neg_one_mul] at he
      exact Or.inr ⟨he 0, he 1⟩
  · rintro (⟨hc, hd⟩ | ⟨hc, hd⟩) <;>
      rw [lsEnt_mul, (lsEnt_inv y).1, (lsEnt_inv y).2.2.1, hc, hd] <;> ring

/-- Any integral frame at the same cusp works, even before fixing a width. -/
theorem class_iff_of_frame {σ M : SL2R} (hσ : IsScalingMatrix q σ) (hM : InGamma0 1 M)
    (ha : ent (σ⁻¹ * M) 1 0 = 0) (γ δ : GammaAt q) :
    Quotient.mk (parabolicRel hσ) γ = Quotient.mk _ δ ↔
      (ent (M⁻¹ * γ.1) 1 0 = ent (M⁻¹ * δ.1) 1 0 ∧
       ent (M⁻¹ * γ.1) 1 1 = ent (M⁻¹ * δ.1) 1 1) ∨
      (ent (M⁻¹ * γ.1) 1 0 = -ent (M⁻¹ * δ.1) 1 0 ∧
       ent (M⁻¹ * γ.1) 1 1 = -ent (M⁻¹ * δ.1) 1 1) := by
  have hi (η : GammaAt q) : InGamma0 1 (M⁻¹ * η.1) := by
    obtain ⟨a, he, _⟩ := η.2
    exact inGamma0_mul (inGamma0_inv hM) ⟨a, he, by simp⟩
  refine Iff.trans ?_ (rows_iff (x := M⁻¹ * γ.1) (y := M⁻¹ * δ.1)
    (inGamma0_mul (hi γ) (inGamma0_inv (hi δ))))
  constructor
  · intro he
    have hp : parabolic σ γ δ := Quotient.exact he
    unfold parabolic at hp
    rw [show M⁻¹ * γ.1 * (M⁻¹ * δ.1)⁻¹ =
      (σ⁻¹ * M)⁻¹ * (σ⁻¹ * (γ.1 * δ.1⁻¹) * σ) * (σ⁻¹ * M) by group]
    exact triangle (triangle (Projective59.reverse ha) hp) ha
  · intro hp
    apply Quotient.sound
    change ent (σ⁻¹ * (γ.1 * δ.1⁻¹) * σ) 1 0 = 0
    rw [show σ⁻¹ * (γ.1 * δ.1⁻¹) * σ =
      (σ⁻¹ * M) * (M⁻¹ * γ.1 * (M⁻¹ * δ.1)⁻¹) * (σ⁻¹ * M)⁻¹ by group]
    exact triangle (triangle ha hp) (Projective59.reverse ha)

/-- Equality in the actual quotient is equality of the two raw rows modulo ±1. -/
theorem class_iff (i : Review189.IndexB q) (γ δ : Review208.GammaAt q) :
    Quotient.mk (Review208.parabolicRel (Projective59.chart_ok i).1) γ = Quotient.mk _ δ ↔
      (ent ((frame i).mat⁻¹ * γ.1) 1 0 = ent ((frame i).mat⁻¹ * δ.1) 1 0 ∧
       ent ((frame i).mat⁻¹ * γ.1) 1 1 = ent ((frame i).mat⁻¹ * δ.1) 1 1) ∨
      (ent ((frame i).mat⁻¹ * γ.1) 1 0 = -ent ((frame i).mat⁻¹ * δ.1) 1 0 ∧
       ent ((frame i).mat⁻¹ * γ.1) 1 1 = -ent ((frame i).mat⁻¹ * δ.1) 1 1) :=
  class_iff_of_frame (chart_ok i).1 (Projective59.integral (frame i)) (chart_ok i).2 γ δ

/-- The quantified nonzero-row test in `ZeroRow60.nonzero_sum` needs one representative. -/
theorem nonzero_mk_iff (i : Review189.IndexB q) (γ : GammaAt q) :
    Quotient.mk (parabolicRel (chart_ok i).1) γ ∈ ZeroRow60.nonzero i ↔
      ent ((frame i).mat⁻¹ * γ.1) 1 0 ≠ 0 := by
  constructor
  · exact fun h ↦ h γ rfl
  · intro h δ hδ
    rcases (class_iff i δ γ).mp hδ with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]; exact h
    · rw [he]; exact neg_ne_zero.mpr h

/-- On the negative first-entry section the sign ambiguity disappears. -/
theorem class_iff_of_neg (i : Review189.IndexB q) (γ δ : GammaAt q)
    (hγ : ent ((frame i).mat⁻¹ * γ.1) 1 0 < 0)
    (hδ : ent ((frame i).mat⁻¹ * δ.1) 1 0 < 0) :
    Quotient.mk (parabolicRel (chart_ok i).1) γ = Quotient.mk _ δ ↔
      ent ((frame i).mat⁻¹ * γ.1) 1 0 = ent ((frame i).mat⁻¹ * δ.1) 1 0 ∧
      ent ((frame i).mat⁻¹ * γ.1) 1 1 = ent ((frame i).mat⁻¹ * δ.1) 1 1 := by
  rw [class_iff]
  exact or_iff_left (fun h ↦ (ne_of_lt (hγ.trans (neg_pos.mpr hδ))) h.1)

#print axioms rows_iff
#print axioms class_iff_of_frame
#print axioms class_iff
#print axioms nonzero_mk_iff
#print axioms class_iff_of_neg
end GoldbachBelowTwo.Hydra051.RawClass60
