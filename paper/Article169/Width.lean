import Article169.Z09
import Article169.Z14
import Article169.Z15

/-! Lower bounds for the *upper sieve price*, not for the number of
excluded pairs. Work on a fixed subinterval of the strict sector. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open scoped Classical
namespace Article169.Width
open Finset Real Selberg Z15
variable {N D : ℕ}

def strip (N : ℕ) := (top N).primesLE \ (bot N).primesLE

theorem support (hn : threshold ≤ N) : strip N ⊆ U15.rows N := by
  intro p hp
  have hpr := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  obtain ⟨hl,hu⟩ := prime_interval N p hp
  rw [show (1647:ℝ)/4000 = 0.41175 by norm_num] at hl
  exact Z14.mem_rows hn hpr hl hu

theorem strip_mass (hn : threshold ≤ N)
    (h : log (top N) - 10^9 ≤ ∑ p ∈ (top N).primesLE, log p / ((p:ℝ)+1)) :
    (159:ℝ)/1000 ≤ ∑ r ∈ strip N, 1/(r:ℝ) := by
  have ht := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [ht]
  have hb := Moment.first (show 1 ≤ bot N by have := two_le_bot hn; omega)
    _ (Subset.refl _)
  have hsum : ∑ p ∈ strip N, log p / ((p:ℝ)+1) ≤
      49/100 * log N * ∑ p ∈ strip N, 1/(p:ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpr := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have hlog : log p ≤ (49:ℝ)/100 * log N :=
      (log_le_log hp0 (by exact_mod_cast Nat.le_of_mem_primesLE (mem_sdiff.mp hp).1)).trans
        (log_top_upper hn)
    rw [← mul_div_assoc,mul_one]
    exact (div_le_div_of_nonneg_right hlog (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hp0 (by linarith))
  rw [strip, sum_sdiff_eq_sub (Nat.primesLE_mono (bot_le_top hn))] at hsum
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  apply le_of_mul_le_mul_left _ (show 0 < (49:ℝ)/100 * log N by positivity)
  unfold strip
  linarith only [ht,h4,hb,hsum,h,log_top_lower hn,log_bot_upper hn]

theorem row_lower (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    {r : ℕ} (hr : r ∈ strip N)
    (hg : CN N * G N r D ≤ 3/100 * (log N)^2) :
    30 * H N * (1/(r:ℝ)) ≤ ((N/r-r:ℕ):ℝ) / G N r D := by
  have hpr := Nat.prime_of_mem_primesLE (mem_sdiff.mp hr).1
  have h₁ := (Z14.length_lower hn (mem_filter.mp (mem_filter.mp (support hn hr)).1).1
    (prime_interval N r hr).2).2
  have hL : 0 < log N := by linarith only [Sector.at_tower hn]
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hpr.pos
  rw [le_div_iff₀ (G_pos he hd r)]
  refine le_trans ?_ h₁
  have eq : 30 * H N * (1/(r:ℝ)) * G N r D =
      (CN N * G N r D) * (30*N/((r:ℝ)*(log N)^2)) := by unfold H; ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 30*(N:ℝ)/((r:ℝ)*(log N)^2))).trans_eq ?_
  field_simp
  ring

theorem price_lower (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hg : ∀ r, CN N * G N r D ≤ 3/100 * (log N)^2)
    (hm : (159:ℝ)/1000 ≤ ∑ r ∈ strip N, 1/(r:ℝ)) :
    (477:ℝ)/100 * H N ≤ price N D := by
  have hp := P13.hpos (above hn)
  calc
    _ = 30 * H N * (159/1000) := by ring
    _ ≤ 30 * H N * ∑ r ∈ strip N, 1/(r:ℝ) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ∑ r ∈ strip N, 30 * H N * (1/(r:ℝ)) := mul_sum _ _ _
    _ ≤ ∑ r ∈ strip N, ((N/r-r:ℕ):ℝ) / G N r D :=
      sum_le_sum fun r hr => row_lower hn he hd hr (hg r)
    _ ≤ price N D := sum_le_sum_of_subset_of_nonneg (support hn)
      (fun r _ _ => div_nonneg (by positivity) (G_pos he hd _).le)

theorem benchmark {e : ℝ} (he : e ≤ 1/25000) :
    Pricing.adjusted * log (500000/349999) + e < 237/100 := by
  have h : log (500000/349999) < (357:ℝ)/1000 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have ha := Pricing.rounding.2
  generalize Pricing.adjusted = x at ha ⊢
  have hp : 0 ≤ x := by linarith only [ha.1]
  linarith only [he,ha.2,mul_le_mul_of_nonneg_left h.le hp]

end Article169.Width
