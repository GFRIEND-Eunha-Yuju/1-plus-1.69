import GoldbachBelowTwo.External.V7Port.Spectral.Automorphic

/-! Global boundedness for the normalized Hecke operator. Only the `bounded`
field is used; no assertion about the other Maaß fields is needed here. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
open scoped UpperHalfPlane
open GoldbachBelowTwo.V7Port.Spectral

namespace GoldbachBelowTwo.Hydra051.MaaBound48

/-- A bound independent of the evaluation point, with both normalization factors
exactly as in `heckeOp`. The level, weight and index are unrestricted. -/
theorem norm_heckeOp_le (k : ℤ) (M n : ℕ) {f : ℍ → ℂ} {B : ℝ}
    (hf : ∀ w : ℍ, ‖f w‖ ≤ B) (z : ℍ) :
    ‖heckeOp k M n f z‖ ≤
      ‖(((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)‖ *
        ∑ a ∈ n.divisors.filter (fun a => Nat.Coprime a M),
          ∑ _b ∈ Finset.range (n / a),
            ‖((((n / a : ℕ) : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ)‖ * B := by
  rw [heckeOp, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf (affineMap a b (n / a) z)) (norm_nonneg _)

/-- The input need only be globally bounded, independently of any level. -/
theorem heckeOp_bounded (k : ℤ) (M n : ℕ) {f : ℍ → ℂ}
    (hf : ∃ B : ℝ, ∀ z : ℍ, ‖f z‖ ≤ B) :
    ∃ C : ℝ, ∀ z : ℍ, ‖heckeOp k M n f z‖ ≤ C := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨_, norm_heckeOp_le k M n hB⟩

/-- For the weight-zero Maaß operator use `bounded hf 0 n`. -/
theorem bounded {M : ℕ} {κ : ℂ} {f : ℍ → ℂ}
    (hf : IsMaassCuspForm M κ f) (k : ℤ) (n : ℕ) :
    ∃ C : ℝ, ∀ z : ℍ, ‖heckeOp k M n f z‖ ≤ C :=
  heckeOp_bounded k M n hf.bounded

#check norm_heckeOp_le
#check heckeOp_bounded
#check bounded
#print axioms norm_heckeOp_le
#print axioms heckeOp_bounded
#print axioms bounded
end GoldbachBelowTwo.Hydra051.MaaBound48
