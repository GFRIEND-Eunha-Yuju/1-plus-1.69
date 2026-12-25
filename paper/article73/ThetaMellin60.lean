import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Weight-one theta Mellin transforms. Clear both poles in the entire part
before multiplying by the reciprocal Gamma function. In particular at 1 the
value is not, in general, the product of the pointwise values with `1 - 1`. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace GoldbachBelowTwo.Hydra051.ThetaMellin60

variable (P : WeakFEPair ℂ)

/-- Weight-one numerator. The two residues of Λ are `-f₀` and `ε * g₀`. -/
def cleared (s : ℂ) : ℂ :=
  s * (s - 1) * P.Λ₀ s - (s - 1) * P.f₀ + s * (P.ε * P.g₀)

/-- Entire continuation of `s(s-1) Λ(s) π^s / Γ(s)` for weight one. -/
def U (s : ℂ) : ℂ := cleared P s * (Real.pi : ℂ) ^ s / Complex.Gamma s

theorem entire_cleared : Differentiable ℂ (cleared P) := by
  have h := P.differentiable_Λ₀
  unfold cleared
  fun_prop

private theorem entire_pi : Differentiable ℂ (fun s : ℂ ↦ (Real.pi : ℂ) ^ s) :=
  differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

theorem entire_U : Differentiable ℂ (U P) := by
  unfold U
  simp only [div_eq_mul_inv]
  exact ((entire_cleared P).mul entire_pi).mul Complex.differentiable_one_div_Gamma

@[simp] theorem U_zero : U P 0 = 0 := by simp [U, Complex.Gamma_zero]

@[simp] theorem U_one : U P 1 = P.ε * P.g₀ * (Real.pi : ℂ) := by
  simp [U, cleared, Complex.Gamma_one]

theorem cleared_eq (hk : P.k = 1) {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    cleared P s = s * (s - 1) * P.Λ s := by
  have h : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr h₁.symm
  simp only [cleared, WeakFEPair.Λ, hk, Complex.ofReal_one, smul_eq_mul]
  field_simp
  ring

theorem U_eq_Λ (hk : P.k = 1) {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    U P s = s * (s - 1) * P.Λ s * (Real.pi : ℂ) ^ s / Complex.Gamma s := by
  rw [U, cleared_eq P hk h₀ h₁]

/-- The ordinary Mellin transform removes only the constant term at infinity. -/
theorem U_eq_mellin (hk : P.k = 1) {s : ℂ} (hs : 1 < s.re) :
    U P s = s * (s - 1) * mellin (fun t ↦ P.f t - P.f₀) s *
      (Real.pi : ℂ) ^ s / Complex.Gamma s := by
  have h₀ : s ≠ 0 := fun e ↦ (lt_trans zero_lt_one hs).ne' (by rw [e, Complex.zero_re])
  have h₁ : s ≠ 1 := fun e ↦ hs.ne' (by rw [e, Complex.one_re])
  rw [(P.hasMellin (s := s) (hk ▸ hs)).2, U_eq_Λ P hk h₀ h₁]

/-- One entire function for the whole half-plane, with convergence of the
unmodified integral of `f - f₀` (not just a value of the total integral). -/
theorem exists_U (hk : P.k = 1) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ ∀ s : ℂ, 1 < s.re →
      MellinConvergent (fun t ↦ P.f t - P.f₀) s ∧
      u s = s * (s - 1) * (∫ t : ℝ in Set.Ioi 0,
        (t : ℂ) ^ (s - 1) * (P.f t - P.f₀)) * (Real.pi : ℂ) ^ s / Complex.Gamma s := by
  refine ⟨U P, entire_U P, fun s hs ↦ ⟨(P.hasMellin (s := s) (hk ▸ hs)).1, ?_⟩⟩
  simpa only [mellin, smul_eq_mul] using U_eq_mellin P hk hs

/-- Direct interface to the normalization `s * (s - 1) * Z` in `Packet60.eval`. -/
theorem eval (hk : P.k = 1) {s Z : ℂ} (hs : 1 < s.re)
    (hm : mellin (fun t ↦ P.f t - P.f₀) s =
      (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * Z) :
    U P s = s * (s - 1) * Z := by
  have hg := Complex.Gamma_ne_zero_of_re_pos (lt_trans zero_lt_one hs)
  have hp : (Real.pi : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [U_eq_mellin P hk hs, hm, Complex.cpow_neg]
  field_simp

/-- For a varying chart, only the two residue functions and the modified
Mellin integral need to be continuous. No continuity of the raw Λ is used. -/
theorem continuous_U {X : Type*} [TopologicalSpace X] (Q : X → WeakFEPair ℂ)
    (hΛ : Continuous (fun p : X × ℂ ↦ (Q p.1).Λ₀ p.2))
    (hf : Continuous (fun x ↦ (Q x).f₀))
    (hg : Continuous (fun x ↦ (Q x).ε * (Q x).g₀)) :
    Continuous (fun p : X × ℂ ↦ U (Q p.1) p.2) := by
  have h : Continuous (fun p : X × ℂ ↦ p.2 - 1) := continuous_snd.sub continuous_const
  have hc : Continuous (fun p : X × ℂ ↦ cleared (Q p.1) p.2) :=
    (((continuous_snd.mul h).mul hΛ).sub (h.mul (hf.comp continuous_fst))).add
      (continuous_snd.mul (hg.comp continuous_fst))
  simp only [U, div_eq_mul_inv]
  exact (hc.mul (entire_pi.continuous.comp continuous_snd)).mul
    (Complex.differentiable_one_div_Gamma.continuous.comp continuous_snd)

#print axioms entire_U
#print axioms U_zero
#print axioms U_one
#print axioms U_eq_Λ
#print axioms U_eq_mellin
#print axioms exists_U
#print axioms eval
#print axioms continuous_U
end GoldbachBelowTwo.Hydra051.ThetaMellin60
