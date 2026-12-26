import Article169.K04
import Article169.K05
import Article169.K06
import Article169.K07
import Article169.K08
import Article169.K09
import Article169.K13
import Article169.K14
import Article169.K15

/-! A uniform two-form upper bound on the actual pool before the last
ordinary sieve steps. No progression discrepancy hypothesis is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.Early
open Finset Real Sift Selberg
variable {N : ℕ}

def cutoff (N : ℕ) := K14.z N
def level (N : ℕ) := K14.D N
def total (N : ℕ) :=
  sumAP N ((small N ordinary).filter (· < cutoff N)) (fun _ => 1)

theorem mass (hn : threshold ≤ N) (he : Even N) :
    (log N)^2 ≤ 64000 * CN N * G N (cutoff N) (level N) := by
  have hz : 3 ≤ cutoff N := K14.three_le_z hn
  have hd : 2 ≤ level N := K14.two_le_D hn
  have hL := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [hL]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hu : 0.11 * log N ≤ log (level N) := K14.log_D_lower hn
  have hp : 0 < log (level N) := by linarith only [hu,hl]
  have hzlog : 0.01 * log N ≤ log (cutoff N) ∧ log (cutoff N) ≤ 0.01 * log N + 1 :=
    K14.log_z hn
  have h₁ : K13.L N (cutoff N) ≤ 4 * (log (cutoff N) + 2) :=
    K08.first N (by omega)
  have h₂ : (5:ℝ)/8 ≤ 1 - K13.L N (cutoff N) / log (level N) := by
    rw [le_sub_comm,div_le_iff₀ hp]
    linarith only [h₁,hzlog.2,hu,hL]
  have h₃ : (log (cutoff N))^2 ≤ 4 * CN N * K13.A N (cutoff N) :=
    K09.product_lower (lt_of_lt_of_le (by decide) (above hn)) he hz
  have h₄ : 0 ≤ K13.A N (cutoff N) :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h₃) (by positivity)
  have h₅ := (mul_le_mul_of_nonneg_left h₂ h₄).trans (K13.G_lower he hd (cutoff N))
  linarith only [pow_le_pow_left₀ (by positivity) hzlog.1 2,h₃,
    mul_le_mul_of_nonneg_left h₅ hc.le]

theorem main_term (hn : threshold ≤ N) (he : Even N) :
    (N:ℝ)/G N (cutoff N) (level N) ≤ 64000 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hd : 1 ≤ level N := le_trans (by decide) (K14.two_le_D hn)
  rw [H,← mul_div_assoc,div_le_div_iff₀ (G_pos he hd _) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (mass hn he) (Nat.cast_nonneg N)]

theorem total_eq (hn : threshold ≤ N) :
    total N = ((K05.base N (cutoff N)).card : ℝ) := by
  rw [total,K08.prefix_eq hn (z:=cutoff N) rfl,K05.sumAP_eq_base]

theorem total_upper (hn : threshold ≤ N) (he : Even N) :
    total N ≤ 64001 * H N := by
  have hd : 1 ≤ level N := le_trans (by decide) (K14.two_le_D hn)
  have h₁ := K05.base_le N (cutoff N) (plan he hd (cutoff N))
  rw [total_eq hn]
  refine h₁.trans ((add_le_add le_rfl (K06.test_le he hd (cutoff N))).trans ?_)
  have h₂ : |Selberg.norm N (level N) (cutoff N)| ≤ (N:ℝ)^(1/8:ℝ) :=
    norm_bound hn he hd (K14.D_le N) _
  have heq : ((N:ℝ) ^ (1/8:ℝ))^2 = (N:ℝ) ^ (1/4:ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs,heq] at h₃
  have h₄ : (cutoff N:ℝ) ≤ H N/10^100 := K14.z_le hn
  linarith only [h₃,h₄,K14.quarter_le hn,main_term hn he,P13.hpos (above hn)]

def late (N : ℕ) := (small N ordinary).filter (cutoff N ≤ ·)
def delta (N q : ℕ) := V02.localError N (small N ordinary) (fun _ => 1) q

theorem variation (hn : threshold ≤ N) (he : Even N) :
    ∑ q ∈ late N, |delta N q| ≤ 2000000 * H N := by
  have hz : 3 ≤ cutoff N := K14.three_le_z hn
  have hlog : (1:ℝ)/100 * log N ≤ log (cutoff N) := by
    rw [show (1:ℝ)/100 = 0.01 by norm_num]
    exact (K14.log_z hn).1
  have h₁ := K07.late_sum hn (show 2 ≤ cutoff N by omega) hlog
  have h₂ : 0 ≤ total N := by rw [total_eq hn]; positivity
  refine (K04.late_error N _ (cutoff N) (is_prime N ordinary)).trans ?_
  change (1 + _) * total N ≤ _
  linarith only [mul_le_mul_of_nonneg_right h₁ h₂,total_upper hn he,P13.hpos (above hn)]

end Article169.Early
