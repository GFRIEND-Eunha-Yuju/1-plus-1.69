import Article169.Early
import Article169.K03
import Article169.Transfer

/-! Start from the pool surviving the small primes. Keep the signs of
the later losses, replacing all their Euler products at once. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.Late
open Finset Real Sift Early Transfer J02
variable {N : ℕ}

theorem product_split (s : Finset ℕ) (z : ℕ) :
    Q11.density s = Q11.density (s.filter (· < z)) * Q11.density (s.filter (z ≤ ·)) := by
  unfold Q11.density
  simpa only [not_lt] using
    (prod_filter_mul_prod_filter_not s (· < z) (fun p : ℕ => 1 - 1/((p:ℝ)-1))).symm

theorem start (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (z N : ℕ) (w : ℕ → ℝ) :
    sumAP N s w =
      sumAP N (s.filter (· < z)) w * Q11.density (s.filter (z ≤ ·)) -
      ∑ q ∈ s with z ≤ q, V02.localError N s w q * Q11.density (s.filter (q < ·)) := by
  let f q := V02.localError N s w q * Q11.density (s.filter (q < ·))
  have hd : ∑ q ∈ s, f q =
      (∑ q ∈ s with q < z, f q) + ∑ q ∈ s with z ≤ q, f q := by
    simpa only [not_lt] using (sum_filter_add_sum_filter_not s (· < z) f).symm
  have hi : (∑ q ∈ s with q < z, f q) =
      (∑ q ∈ s with q < z, V02.localError N (s.filter (· < z)) w q *
        Q11.density ((s.filter (· < z)).filter (q < ·))) * Q11.density (s.filter (z ≤ ·)) := by
    rw [sum_mul]
    refine sum_congr rfl fun q hq => ?_
    have h := (mem_filter.mp hq).2
    have h₁ : (s.filter (· < z)).filter (· < q) = s.filter (· < q) := by
      ext p; simp only [mem_filter]; grind
    have h₂ : (s.filter (q < ·)).filter (· < z) = (s.filter (· < z)).filter (q < ·) := by
      ext p; simp only [mem_filter]; tauto
    have h₃ : (s.filter (q < ·)).filter (z ≤ ·) = s.filter (z ≤ ·) := by
      ext p; simp only [mem_filter]; grind
    unfold f V02.localError U07.firstLoss
    rw [h₁,product_split (s.filter (q < ·)) z,h₂,h₃,mul_assoc]
  rw [V02.sumAP_eq N s w hs,V02.sumAP_eq N _ w
    (fun p hp => hs p (mem_filter.mp hp).1),product_split s z,hd,hi]
  dsimp only [f]
  ring

def prev (N : ℕ) := cutoff N - 1

theorem prev_range (hn : threshold ≤ N) : 2 ≤ prev N ∧ prev N ≤ bound N := by
  have hz : 3 ≤ cutoff N := K14.three_le_z hn
  refine ⟨by unfold prev; omega,(le_bound_iff hn).mpr ?_⟩
  have h := Nat.ceil_lt_add_one (show 0 ≤ (N:ℝ) ^ (1/100:ℝ) by positivity)
  have hx : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [prev, Nat.cast_sub (by omega),Nat.cast_one]
  apply lt_of_lt_of_le _ (Real.rpow_le_rpow_of_exponent_le hx.le
    (show (1:ℝ)/100 ≤ ordinary by norm_num [ordinary]))
  unfold cutoff K14.z
  linarith only [h]

theorem survivors (hn : threshold ≤ N) :
    sumAP N (small N ordinary) (fun _ => 1) =
      total N * tail N (prev N) - ∑ q ∈ late N, delta N q * tail N q := by
  have hz : 3 ≤ cutoff N := K14.three_le_z hn
  have e : (small N ordinary).filter (prev N < ·) =
      (small N ordinary).filter (cutoff N ≤ ·) := by
    ext p; simp only [prev,mem_filter]; grind
  rw [start _ (is_prime N ordinary) (cutoff N),tail,e]
  rfl

def estimate (N : ℕ) :=
  total N * model N (prev N) - ∑ q ∈ late N, delta N q * model N q

theorem variation_cost (hn : threshold ≤ N) :
    2100000 * (120 * CN N / log N) ≤ (1:ℝ)/10^108 := by
  have hL := K15.huge hn
  have hl : 0 < log N := by linarith only [hL]
  have hs : (10:ℝ)^120 ≤ √(log N) := le_sqrt_of_sq_le (by linarith only [hL])
  rw [← mul_div_assoc, div_le_iff₀ hl]
  have ht := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (log N))
  rw [mul_self_sqrt hl.le] at ht
  linarith only [K03.cn_sqrt hn,ht,sqrt_nonneg (log N)]

theorem approximation (hn : threshold ≤ N) (he : Even N) :
    |sumAP N (small N ordinary) (fun _ => 1) - estimate N| ≤ H N / 10^108 := by
  let E := 120 * CN N / log N
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hL : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : 0 ≤ total N := by rw [total_eq hn]; positivity
  have he₁ : |total N * (tail N (prev N) - model N (prev N))| ≤ total N * E := by
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (error hn (prev_range hn).1 (prev_range hn).2) hp
  have he₂ : |∑ q ∈ late N, delta N q * (tail N q - model N q)| ≤
      (∑ q ∈ late N, |delta N q|) * E := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
    have h := (mem_filter.mp hq).1
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (error hn (is_prime N ordinary q h).two_le (small_le_bound hn h)) (abs_nonneg _)
  have hcost : (total N + ∑ q ∈ late N, |delta N q|) * E ≤ H N / 10^108 := by
    have hH := P13.hpos (above hn)
    have hr : total N + ∑ q ∈ late N, |delta N q| ≤ 2100000 * H N := by
      linarith only [total_upper hn he,variation hn he,hH]
    refine (mul_le_mul_of_nonneg_right hr (by unfold E; positivity)).trans ?_
    rw [mul_comm (2100000:ℝ),mul_assoc]
    simpa only [E,← mul_div_assoc,mul_one] using
      mul_le_mul_of_nonneg_left (variation_cost hn) hH.le
  rw [survivors hn,estimate,sub_sub_sub_comm,← mul_sub,← sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [add_mul] at hcost
  exact (abs_sub _ _).trans ((add_le_add he₁ he₂).trans hcost)

end Article169.Late
