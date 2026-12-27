import Tail81
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Finset Real LeanLab.PNTPort.DirichletZF
open scoped Classical
namespace Article169.Gap81

variable {b : ℕ} {χ : DirichletCharacter ℂ b}

/-! An effective estimate uniform in the modulus, using only the Dirichlet
series on Re s > 1, continuity at one, and finite divisor convolution. -/
lemma lower_aux [NeZero b] (hc : χ ≠ 1) (hq : χ^2 = 1)
    {K X : ℕ} (hX : 1 ≤ X) (h : 4*K^2 ≤ X) :
    (K:ℝ) - b * (3 + log X) ≤ X * (DirichletCharacter.LFunction χ 1).re := by
  have hx : 0 < (X:ℝ) := by positivity
  have a := mul_le_mul_of_nonneg_left (tail_one hc hX) hx.le
  rw [mul_sub,mul_div_cancel₀ _ hx.ne'] at a
  linarith [finite_lower hc hq hX h]

theorem lower [NeZero b] (hc : χ ≠ 1) (hq : χ ^ 2 = 1) :
    1 / (210 * b * (1 + log b)) ≤ (DirichletCharacter.LFunction χ 1).re := by
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b from NeZero.one_le)
  have h0 : 0 < (b:ℝ) := by linarith
  have l := log_nonneg hb
  let B : ℝ := b * (1 + log b)
  have hB : 1 ≤ B := by unfold B; nlinarith
  have hpos : 0 < B := by linarith
  let K := ⌈24 * B⌉₊
  let X := 4*K^2
  have k₁ : 24 * B ≤ K := Nat.le_ceil _
  have k₂ : (K:ℝ) ≤ 25 * B := by
    have t : (K:ℝ) < 24 * B + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have k₃ : 1 ≤ K := by exact_mod_cast (show (1:ℝ) ≤ K by linarith)
  have x₀ : 1 ≤ X := by unfold X; nlinarith
  have x₁ : (X:ℝ) ≤ 2500 * B^2 := by
    unfold X
    push_cast
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg K) k₂ 2]
  have x₂ : (X:ℝ) ≤ 2^12 * (b:ℝ)^4 := by
    have a : B ≤ (b:ℝ)^2 := by
      unfold B
      nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h0) h0.le]
    nlinarith [pow_le_pow_left₀ hpos.le a 2, sq_nonneg ((b:ℝ)^2)]
  have lx : 3 + log X ≤ 12 * (1 + log b) := by
    have t := log_le_log (by positivity) x₂
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at t
    push_cast at t
    linarith [log_two_lt_d9]
  have a := lower_aux hc hq (K:=K) x₀ (le_refl X)
  have c : 12*B ≤ X * (DirichletCharacter.LFunction χ 1).re := by
    have e : (b:ℝ) * (3 + log X) ≤ 12 * B := by
      unfold B
      linarith [mul_le_mul_of_nonneg_left lx h0.le]
    linarith
  rw [mul_assoc]
  change 1 / (210*B) ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < (X:ℝ) by positivity)
  apply le_trans _ c
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg B]

