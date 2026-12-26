import Article169.M50

/-! A lower bound for the Selberg price from a uniform upper bound on its mass. -/

set_option autoImplicit false
open scoped Classical

namespace Article169.M58
open Article169.M50 Finset Real Y05 Y15 Selberg

variable {N D : ℕ}

/-- On the strip, the length factor 9/10 pays for fifteen times the relaxed mass 3/50. -/
theorem row_lower (he : Even N) (hn : threshold ≤ N) (hd : 1 ≤ D)
    {r : ℕ} (hr : r ∈ Width.strip N)
    (hg : CN N * G N r D ≤ 0.059 * (log N)^2) :
    15 * H N * (1 / (r : ℝ)) ≤ ((N / r - r : ℕ) : ℝ) / G N r D := by
  have hpr := Nat.prime_of_mem_primesLE (mem_sdiff.mp hr).1
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hpr.pos
  have hL : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from above hn))
  have hlen := (Z14.length_lower hn (mem_filter.mp (mem_filter.mp (Width.support hn hr)).1).1
    (Z15.prime_interval N r hr).2).2
  have hmass : CN N * G N r D ≤ 3 / 50 * (log N)^2 :=
    hg.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  rw [le_div_iff₀ (G_pos he hd r)]
  refine le_trans ?_ hlen
  have eq : 15 * H N * (1 / (r : ℝ)) * G N r D =
      (CN N * G N r D) * (15 * N / ((r : ℝ) * (log N)^2)) := by
    unfold H
    ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_right hmass
    (by positivity : 0 ≤ 15 * (N : ℝ) / ((r : ℝ) * (log N)^2))).trans_eq ?_
  field_simp
  ring

/-- The strip contributes at least 15 times its reciprocal mass in units of H. -/
theorem price_lower (he : Even N) (hn : threshold ≤ N) (hd : 1 ≤ D)
    (hg : ∀ r, CN N * G N r D ≤ 0.059 * (log N)^2) :
    2.385 * H N ≤ price N D := by
  have hH := P13.hpos (above hn)
  calc
    _ = 15 * H N * (159 / 1000) := by ring
    _ ≤ 15 * H N * ∑ r ∈ Width.strip N, 1 / (r : ℝ) :=
      mul_le_mul_of_nonneg_left (Barrier.reciprocal hn) (by positivity)
    _ = ∑ r ∈ Width.strip N, 15 * H N * (1 / (r : ℝ)) := mul_sum _ _ _
    _ ≤ ∑ r ∈ Width.strip N, ((N / r - r : ℕ) : ℝ) / G N r D :=
      sum_le_sum fun r hr => row_lower he hn hd hr (hg r)
    _ ≤ price N D := sum_le_sum_of_subset_of_nonneg (Width.support hn)
      (fun r _ _ => div_nonneg (by positivity) (G_pos he hd r).le)

end Article169.M58
