import Quotient60
/-! One entire denominator for every residue class and every cusp of level q.
    The factor s is intentional: both poles of the completed Mellin transform
    can be removed before multiplication by 1/Gamma. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
open scoped Classical
open DirichletCharacter
namespace GoldbachBelowTwo.Hydra051.Packet60
variable {q : ℕ} [NeZero q]

abbrev CharQ (q : ℕ) := DirichletCharacter ℂ q

def B (χ : CharQ q) (s : ℂ) :=
  if χ = 1 then LFunctionTrivChar₁ q (2*s) else LFunction χ (2*s)

def a (χ : CharQ q) (s : ℂ) : ℂ := if χ = 1 then 2*s-1 else 1

def D (q : ℕ) [NeZero q] (s : ℂ) := s*(s-1) * ∏ χ : CharQ q, B χ s

def adj (χ : CharQ q) (s : ℂ) := a χ s * ∏ ψ ∈ Finset.univ.erase χ, B ψ s

theorem entire_B (χ : CharQ q) : Differentiable ℂ (B χ) := by
  have T : Differentiable ℂ (fun s : ℂ => 2*s) := by fun_prop
  by_cases h : χ = 1
  · unfold B; simp only [ite_eq_left h]
    exact (differentiable_LFunctionTrivChar₁ q).comp T
  · unfold B; simp only [ite_eq_right h]
    exact (differentiable_LFunction h).comp T

theorem entire_prod (u : Finset (CharQ q)) : Differentiable ℂ (fun s => ∏ χ ∈ u, B χ s) := by
  induction u using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const _
  | @insert χ u h ih => simp only [Finset.prod_insert h]; exact (entire_B χ).mul ih

theorem entire_D (q : ℕ) [NeZero q] : Differentiable ℂ (D q) := by
  exact (show Differentiable ℂ (fun s : ℂ => s*(s-1)) by fun_prop).mul (entire_prod Finset.univ)

theorem entire_adj (χ : CharQ q) : Differentiable ℂ (adj χ) := by
  have he : Differentiable ℂ (a χ) := by
    unfold a; by_cases h : χ = 1 <;> simp only [h, ite_true, ite_false] <;> fun_prop
  exact he.mul (entire_prod (Finset.univ.erase χ))

variable {s : ℂ}
theorem half_ne (hs : 1 < s.re) : s ≠ 0 ∧ s - 1 ≠ 0 ∧ 2*s ≠ 1 ∧ 1 < (2*s).re := by
  refine ⟨?_,sub_ne_zero.mpr ?_,?_,?_⟩
  all_goals first | (intro e; have h := congrArg Complex.re e; norm_num at h; linarith) | (norm_num; linarith)

theorem B_eq (χ : CharQ q) (hs : 1 < s.re) : B χ s = a χ s * LFunction χ (2*s) := by
  unfold B a; split
  · next e => rw [e, LFunctionTrivChar₁, Function.update_of_ne (half_ne hs).2.2.1]
  · simp

theorem L_ne (χ : CharQ q) (hs : 1 < s.re) : LFunction χ (2*s) ≠ 0 :=
  LFunction_ne_zero_of_one_le_re χ (.inr (half_ne hs).2.2.1) (half_ne hs).2.2.2.le

theorem B_ne (χ : CharQ q) (hs : 1 < s.re) : B χ s ≠ 0 := by
  rw [B_eq χ hs]; refine mul_ne_zero ?_ (L_ne χ hs)
  unfold a; split
  · exact sub_ne_zero.mpr (half_ne hs).2.2.1
  · exact one_ne_zero

theorem D_ne (q : ℕ) [NeZero q] (hs : 1 < s.re) : D q s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (half_ne hs).1 (half_ne hs).2.1)
    (Finset.prod_ne_zero_iff.mpr (fun χ _ => B_ne χ hs))

theorem cancel (χ : CharQ q) (hs : 1 < s.re) (b z : ℂ) :
    b * (s*(s-1)*z) * adj χ s / D q s = b*z/LFunction χ (2*s) := by
  apply (div_eq_div_iff (D_ne q hs) (L_ne χ hs)).mpr
  unfold adj D
  rw [← Finset.prod_erase_mul Finset.univ (fun ψ : CharQ q => B ψ s) (Finset.mem_univ χ), B_eq χ hs]
  ring

#print axioms entire_D
#print axioms entire_adj
#print axioms D_ne
#print axioms cancel
end GoldbachBelowTwo.Hydra051.Packet60
