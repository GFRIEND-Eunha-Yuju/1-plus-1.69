import Response86
import A86N05
import A86N16

/-! An unconditional upper bound for the off-diagonal term. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000
open scoped Classical
namespace Article169.Product86
open Real Finset Product85 A86N09
open A86N20 (coefficient retained)
variable {N : ℕ}

theorem cutoff_small (hn : threshold ≤ N) : (z N:ℝ) + 1 ≤ 2 * (H N / 10^100) := by
  have hN : 1 ≤ N := le_trans (by norm_num) (above hn)
  have hr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.le_sqrt.mpr (by simpa using hN)
  have hq : (N:ℝ)^(1/4:ℝ) ≤ H N / 10^100 :=
    (le_mul_of_one_le_left (by positivity) hs).trans (X06.sqrt_mul_quarter hn)
  have hz : (z N:ℝ) ≤ (N:ℝ)^(1/4:ℝ) :=
    (Nat.floor_le (show 0 ≤ (N:ℝ)^(0.166633:ℝ) by positivity)).trans
      (rpow_le_rpow_of_exponent_le hr (by norm_num))
  linarith only [hz,hq,one_le_rpow hr (show (0:ℝ) ≤ 1/4 by norm_num)]

theorem response_price (hn : threshold ≤ N) (he : Even N) :
    retained N (exceptionSet N) (weight N) ≤
      ((8.001617521 * (1/10^40)) * CN N / log N) * (region N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases residual hn (weight N) with h | ⟨p,_,_,hh,h⟩
  · rw [h]; positivity
  rw [h]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (exceptional_mass hn he hh) (A86N16.proj_le N p)
    (abs_nonneg _) (by positivity)

theorem cost (hn : threshold ≤ N) (he : Even N) :
    price N (z N) (weight N) ≤ 2.854462295816931 * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h := A86N20.page_price hn he (upper hn).unit
    (fun p hp h => character hn hp (fun t => h (mem_filter.mp t).2)) (z N)
  have hm : coefficient N (weight N) 1 = mass N := by simp [coefficient,mass]
  rw [hm,show A86N20.exceptional N = exceptionSet N from rfl] at h
  have hr : (8.001617521 * CN N / log N + (8.001617521 * (1/10^40)) * CN N / log N) *
      (region N).card ≤ (8.001617521 + (8.001617521 * (1/10^40))) *
      0.713471317099444319910899332010271343575 * H N := by
    refine (mul_le_mul_of_nonneg_left (A86N05.region_card hn) (by positivity)).trans_eq ?_
    unfold H
    ring
  linarith only [h,mul_le_mul_of_nonneg_right (mass_bound hn he)
    (Nat.cast_nonneg (α:=ℝ) (region N).card),response_price hn he,cutoff_small hn,hr,
    P13.hpos (above hn)]

theorem off_diagonal (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 2.854462295816931 * H N :=
  (Product85.sieve hn he (upper hn)).trans (cost hn he)

#print axioms cost
#print axioms off_diagonal
end Article169.Product86
