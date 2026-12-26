import Article169.M51
import Article169.M52
import Article169.M53
import Article169.M54

/-! Exact centered moments of the independent subset weights, with
a one-sided estimate for the fourth cumulant. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.Centered
open Finset M50 Y05 Y15 M51 M52 M53
variable {N p : ℕ} {s : Finset ℕ}

def b4 (N p : ℕ) :=
  t N p ^ 4 * a N p * (1 - a N p) * (1 - 3 * a N p * (1 - a N p))

theorem step1 (hp : p ∉ s) (ha : 0 < a N p ∧ a N p < 1) :
    M N (insert p s) 1 = (1 - a N p)⁻¹ *
      (M N s 1) := by
  rw [M_insert N 1 hp]
  unfold M
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [raw_one ha]
  ring

theorem step2 (hp : p ∉ s) (ha : 0 < a N p ∧ a N p < 1) :
    M N (insert p s) 2 = (1 - a N p)⁻¹ *
      (M N s 2 + v N p * M N s 0) := by
  rw [M_insert N 2 hp]
  unfold M
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [raw_two ha]
  ring

theorem step3 (hp : p ∉ s) (ha : 0 < a N p ∧ a N p < 1) :
    M N (insert p s) 3 = (1 - a N p)⁻¹ *
      (M N s 3 + 3 * v N p * M N s 1 + c N p * M N s 0) := by
  rw [M_insert N 3 hp]
  unfold M
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [raw_three ha]
  ring

theorem step4 (hp : p ∉ s) (ha : 0 < a N p ∧ a N p < 1) :
    M N (insert p s) 4 = (1 - a N p)⁻¹ *
      (M N s 4 + 6 * v N p * M N s 2 + 4 * c N p * M N s 1 + b4 N p * M N s 0) := by
  rw [M_insert N 4 hp]
  unfold M
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [raw_four ha]
  unfold b4
  ring

theorem moments (he : Even N) (hs : ∀ p ∈ s, p.Prime) :
    M N s 1 = 0 ∧ M N s 2 = M50.A N s * V N s ∧
    M N s 3 = M50.A N s * C N s ∧
    M N s 4 ≤ M50.A N s * (3 * (V N s)^2 + K N s) := by
  induction s using Finset.induction_on with
  | empty => simp [M,y,mu,V,C,K]
  | @insert p s hp ih =>
    have hs' : ∀ q ∈ s, q.Prime := fun q h => hs q (mem_insert_of_mem h)
    have ha : 0 < a N p ∧ a N p < 1 := a_mem_Ioo he (hs p (mem_insert_self p s))
    obtain ⟨e1,e2,e3,e4⟩ := ih hs'
    rw [step1 hp ha,step2 hp ha,step3 hp ha,step4 hp ha,e1,e2,e3,M_zero hs' he,
      A_insert hp,V_insert hp,C_insert hp,K_insert hp]
    refine ⟨by ring, by ring, by ring, ?_⟩
    have h4 : b4 N p ≤ k N p + 3 * (v N p)^2 := by
      have h : b4 N p ≤ k N p - 3 * (v N p)^2 := fourth_le ha
      linarith only [h,sq_nonneg (v N p)]
    rw [mul_assoc (1-a N p)⁻¹ (M50.A N s)]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (sub_pos.mpr ha.2)).le
    linarith only [e4,mul_le_mul_of_nonneg_right h4 (A_pos hs' he).le]

end Article169.Centered
