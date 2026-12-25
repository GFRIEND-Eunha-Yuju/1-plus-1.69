import InvQpv59
/-! Uniform on the *actual* line needed by the Eisenstein coefficient.
    We use the proved qpv argument, not the Goldbach statement of the source. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open DirichletCharacter AuxInv59.GoldbachQuasiRh
namespace GoldbachBelowTwo.Hydra051.InvLine59

theorem line (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ E : ℝ, 0 < E ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖qph χ (2 * ((1:ℂ)/2 + t * Complex.I))‖ ≤ E * ((q:ℝ)*(1+|t|))^(η/4) := by
  have hz : q7f (1/2) := by
    intro q _ χ z _ h₀ h₁ h
    exact (grh q χ z h₀ h₁ h).le
  obtain ⟨C,hC,h⟩ := qpv (by norm_num) (by norm_num) hz (show 0 < η / 4 by positivity)
  refine ⟨C * 2^(η/4), by positivity, ?_⟩
  intro q _ χ t
  have H := h q χ 1 (2*t) (by norm_num [q0a]) (by norm_num)
  rw [show 2 * ((1:ℂ)/2 + t * Complex.I) = ((1:ℝ):ℂ) + ((2*t:ℝ):ℂ) * Complex.I by push_cast; ring]
  refine H.trans_eq ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    show (q:ℝ)*(2+2*|t|) = 2*((q:ℝ)*(1+|t|)) by ring,
    Real.mul_rpow (by norm_num) (by positivity), mul_assoc]

theorem inverse (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ E : ℝ, 0 < E ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ), t ≠ 0 →
      ‖(LFunction χ (2 * ((1:ℂ)/2 + t * Complex.I)))⁻¹‖ ≤ E * ((q:ℝ)*(1+|t|))^(η/4) := by
  obtain ⟨E,hE,h⟩ := line grh hη
  refine ⟨E,hE,?_⟩
  intro q _ χ t ht
  have hne : 2 * ((1:ℂ)/2 + t * Complex.I) ≠ 1 := by
    intro hh
    have he := congrArg Complex.im hh
    norm_num [Complex.mul_im] at he
    exact ht (by linarith)
  rw [← q9i χ hne]
  exact h q χ t

#print axioms line
#print axioms inverse
end GoldbachBelowTwo.Hydra051.InvLine59
