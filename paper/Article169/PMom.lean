import Article169.M50

/-! Normalize the weighted prime moments by the logarithm of the cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open scoped Classical
namespace Article169.PMom
open Finset Real M50
variable {N : ℕ}

def B (N j : ℕ) :=
  ∑ p ∈ (Level.cap N).primesLE, log p / (p:ℝ) * (log p)^j

theorem scale (N j : ℕ) (ht : 0 < T N) :
    W N (j+1) * (T N)^(j+1) = 2 * B N j := by
  rw [W,B,sum_mul,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [t,ite_eq_left (Nat.mem_primesLE.mp hp).1,mul_assoc, ← mul_pow, div_mul_cancel₀ _ ht.ne',pow_succ]
  ring

theorem scalar (j : ℕ) {f b z : ℝ} (hz : (10:ℝ)^30 < z)
    (hf : z - 10 ≤ f ∧ f ≤ z + 10)
    (h : |z^j * f - b - ((j:ℝ)/(j+1))*z^(j+1)| ≤ 10 * z^j) :
    |2 * b - 2 / ((j:ℝ)+1) * z^(j+1)| ≤ 0.0001 * z^(j+1) := by
  have hp : 0 < z := by linarith
  have hj : 0 ≤ z^j := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hf.1 hj
  have h₂ := mul_le_mul_of_nonneg_left hf.2 hj
  have h₃ := mul_le_mul_of_nonneg_left hz.le hj
  have h₄ : ((j:ℝ)/(j+1))*z^(j+1) + 1 / ((j:ℝ)+1) * z^(j+1) = z^j * z := by
    rw [← add_mul, ← add_div,div_self (by positivity),one_mul,pow_succ]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [abs_le]
  rw [pow_succ] at hl hu h₄ ⊢
  rw [show (2:ℝ) / ((j:ℝ)+1) = 2 * (1/((j:ℝ)+1)) by ring]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hl,hu,hj]

theorem normalize (j : ℕ) (ht : (10:ℝ)^30 < T N)
    (hf : T N - 10 ≤ F (T N) ∧ F (T N) ≤ T N + 10)
    (h : |(T N)^j * F (T N) - B N j - ((j:ℝ)/(j+1))*(T N)^(j+1)| ≤ 10 * (T N)^j) :
    |W N (j+1) - 2 / ((j:ℝ)+1)| ≤ 0.0001 := by
  have hp : 0 < T N := by linarith only [ht]
  apply le_of_mul_le_mul_right _ (show 0 < (T N)^(j+1) by positivity)
  rw [← abs_of_pos (show 0 < (T N)^(j+1) by positivity)]
  rw [← abs_mul,sub_mul,scale N j hp,abs_of_pos (show 0 < (T N)^(j+1) by positivity)]
  exact scalar j ht hf h

end Article169.PMom
