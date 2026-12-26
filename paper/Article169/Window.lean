import Article169.Z03

/-! Uniform finite Mertens comparison from two bounds on the same
prime sum. An elementary discrete product argument avoids an
asymptotic threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
namespace Article169.Window
open Finset Real

def B (n : ℕ) := ∑ p ∈ n.primesLE, log p / ((p:ℝ) - 1)
def V (q n : ℕ) := Q11.density (n.primesLE \ q.primesLE)

theorem bracket {n : ℕ} (hn : 2 ≤ n) :
    log n - 1 ≤ B n ∧ B n ≤ log n + 4.78 := by
  refine ⟨Z03.pred_lower (by omega), ?_⟩
  have h := Moment.first (show 1 ≤ n by omega) _ (Subset.refl _)
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  unfold B
  linarith only [h,h4,Z03.kernel_gap hn,log_two_lt_d9]

theorem V_nonneg (q n : ℕ) : 0 ≤ V q n :=
  Q11.density_nonneg _ fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1

theorem weighted {q n : ℕ} (hq : 2 ≤ q) (hn : q ≤ n) :
    B q - 4.78 ≤ V q n * (B n - 4.78) ∧
    V q n * (B n + 1) ≤ B q + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp [V,Q11.density]
  | succ m hm ih =>
    by_cases hp : (m+1).Prime
    · have he : (m+1).primesLE = insert (m+1) m.primesLE := by
        ext p
        simp only [Nat.mem_primesLE,mem_insert]
        rcases eq_or_ne p (m+1) with h|h
        · simp [h,hp]
        · grind
      have h₁ : m+1 ∉ m.primesLE := fun h => by
        have := Nat.le_of_mem_primesLE h
        omega
      have h₂ : m+1 ∉ q.primesLE := fun h => by
        have := Nat.le_of_mem_primesLE h
        omega
      have e : (m+1).primesLE \ q.primesLE = insert (m+1) (m.primesLE \ q.primesLE) := by
        ext k
        rw [he,mem_sdiff,mem_insert,mem_insert,mem_sdiff]
        grind
      have eB : B (m+1) = log ((m+1:ℕ):ℝ) / (((m+1:ℕ):ℝ)-1) + B m := by
        unfold B
        rw [he,sum_insert h₁]
      have eV : V q (m+1) = (1 - 1/(((m+1:ℕ):ℝ)-1)) * V q m := by
        unfold V Q11.density
        rw [e,prod_insert (fun h => h₁ (mem_sdiff.mp h).1)]
      have hpos : 0 < ((m+1:ℕ):ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
      have h := bracket (show 2 ≤ m+1 by omega)
      have lo : B m - 4.78 ≤
          (1 - 1/(((m+1:ℕ):ℝ)-1)) * (B (m+1)-4.78) := by
        rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
        linarith only [eB,div_le_div_of_nonneg_right
          (show B (m+1) - 4.78 ≤ log ((m+1:ℕ):ℝ) by linarith only [h.2]) hpos.le]
      have hi : (1 - 1/(((m+1:ℕ):ℝ)-1)) * (B (m+1)+1) ≤ B m + 1 := by
        rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
        linarith only [eB,div_le_div_of_nonneg_right
          (show log ((m+1:ℕ):ℝ) ≤ B (m+1) + 1 by linarith only [h.1]) hpos.le]
      rw [eV, mul_comm _ (V q m),mul_assoc,mul_assoc]
      exact ⟨ih.1.trans (mul_le_mul_of_nonneg_left lo (V_nonneg _ _)),
        (mul_le_mul_of_nonneg_left hi (V_nonneg _ _)).trans ih.2⟩
    · have he : (m+1).primesLE = m.primesLE := by
        ext p
        simp only [Nat.mem_primesLE]
        grind
      simp only [B,V,he] at ih ⊢
      exact ih

theorem comparison {q n : ℕ} (hq : 2 ≤ q) (hn : q ≤ n) :
    log q - 5.78 ≤ V q n * log n ∧ V q n * log n ≤ log q + 5.78 := by
  obtain ⟨l,u⟩ := weighted hq hn
  obtain ⟨l₁,u₁⟩ := bracket hq
  obtain ⟨l₂,u₂⟩ := bracket (hq.trans hn)
  constructor
  · linarith only [l,l₁,mul_le_mul_of_nonneg_left u₂ (V_nonneg q n)]
  · linarith only [u,u₁,mul_le_mul_of_nonneg_left l₂ (V_nonneg q n)]

end Article169.Window
