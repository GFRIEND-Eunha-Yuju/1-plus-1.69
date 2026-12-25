import Article169.Truncation
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.Q06

def diagonal (N : ℕ) : Finset ℕ :=
  (primes N).filter fun p => ∃ r : ℕ, r.Prime ∧ N - p = r * r

theorem card_le_sqrt (N : ℕ) : (diagonal N).card ≤ Nat.sqrt N := by
  let roots := Finset.Ioc 0 (Nat.sqrt N)
  have sub : diagonal N ⊆ roots.image (fun r => N - r * r) := by
    intro p hp
    obtain ⟨hmem, r, hr, he⟩ := Finset.mem_filter.mp hp
    have hpN := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    have hrN : r * r ≤ N := he ▸ Nat.sub_le N p
    refine Finset.mem_image.mpr ⟨r, Finset.mem_Ioc.mpr ⟨hr.pos, Nat.le_sqrt.mpr hrN⟩, ?_⟩
    rw [← he, Nat.sub_sub_self hpN.le]
  simpa [roots] using (Finset.card_le_card sub).trans Finset.card_image_le

theorem exp_half_bound {x : ℝ} (hx : 10^16 ≤ x) :
    x^2 * 10^100 ≤ 65 / 100 * Real.exp (x / 2) := by
  have hx0 : 0 < x := by linarith
  have h8 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^16) hx 8
  have h10 : (x / 20)^10 ≤ Real.exp (x / 2) := by
    calc
      _ ≤ Real.exp (x / 20)^10 := pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.add_one_le_exp (x / 20)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num; ring_nf
  calc
    _ ≤ 65 / 100 * ((10^16 : ℝ)^8 / 20^10) * x^2 := by
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg x))
    _ ≤ 65 / 100 * (x^8 / 20^10) * x^2 := by gcongr
    _ = 65 / 100 * (x / 20)^10 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h10 (by norm_num)

theorem bound {N : ℕ} (hn : threshold ≤ N) :
    ((diagonal N).card : ℝ) ≤ H N / 10^100 := by
  have hl := Sector.at_tower hn
  have hlog : 0 < Real.log N := by linarith
  have hN : (0 : ℝ) < N := (Real.log_pos_iff (Nat.cast_nonneg N)).mp hlog |>.trans' zero_lt_one
  let y := Real.exp (Real.log N / 2)
  have hy : 0 < y := Real.exp_pos _
  have hy2 : y * y = N := by
    unfold y
    rw [← Real.exp_add, add_halves, Real.exp_log hN]
  have hc : ((diagonal N).card : ℝ) ≤ y := by
    have hs : (Nat.sqrt N : ℝ) * Nat.sqrt N ≤ (N : ℝ) := by
      exact_mod_cast Nat.sqrt_le N
    have hc' : ((diagonal N).card : ℝ) ≤ Nat.sqrt N := by exact_mod_cast card_le_sqrt N
    refine hc'.trans ((sq_le_sq₀ (Nat.cast_nonneg _) hy.le).mp ?_)
    simpa only [sq] using hs.trans_eq hy2.symm
  unfold H
  rw [div_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ y * (65 / 100 * y) := mul_le_mul hc (exp_half_bound hl) (by positivity) hy.le
    _ = 65 / 100 * (N : ℝ) := by rw [← hy2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Sector.cn N).le hN.le

end Article169.Q06
