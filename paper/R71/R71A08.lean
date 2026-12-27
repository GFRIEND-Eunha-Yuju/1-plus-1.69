import R70A08

/-! A tightened actual-first-pair anchor.  The diagonal quadrature and its
fixed discrepancy charge are inherited from R70A08.  This file replays the
public mass summation with a smaller endpoint loss, so the retained delayed
term is increased from 0.99999999999 to 0.999999999999. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.R71A08
open Finset Sift Real Duo55 Charge55 GoldbachBelowTwo.Sieve
variable {N : ℕ}

private def potential (i : ℕ) : ℝ := (i+2 : ℝ) * log (i+2 : ℝ)

private theorem kernel_credit (L : ℝ) (i : ℕ) :
    2*L + 1 - (potential (i+1) - potential i) ≤ L^2 * T09.kernel i := by
  let x := (i:ℝ)+2
  let y := log (max 2 (i+1) : ℕ)
  have hx : 0 < x := by unfold x; positivity
  have hp : 0 < (max 2 (i+1) : ℕ) := by omega
  have hy : 0 < y := log_pos (by exact_mod_cast (show 1 < max 2 (i+1) by omega))
  have hl : y ≤ log x := by
    refine log_le_log (by exact_mod_cast hp) ?_
    unfold x
    exact_mod_cast (show max 2 (i+1) ≤ i+2 by omega)
  have h := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [log_div hx.ne' (by positivity)] at h
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ x+1 by positivity)
  rw [mul_sub (x+1) (x/(x+1)), mul_div_cancel₀ _ (by positivity : x+1 ≠ 0)] at ht
  have hd : 1 + y ≤ potential (i+1) - potential i := by
    unfold potential
    rw [Nat.cast_succ, show (i:ℝ)+1+2=x+1 by unfold x; ring]
    change 1+y ≤ (x+1)*log (x+1)-x*log x
    linarith only [ht, hl]
  refine le_trans (show 2*L + 1 - (potential (i+1) - potential i) ≤ 2*L-y by
    linarith only [hd]) ?_
  change 2*L-y ≤ L^2 * y⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hy]
  linarith only [sq_nonneg (L-y)]

/-- The endpoint loss in the actual mass estimate is reduced by one order. -/
theorem mass_tight (hn : threshold ≤ N) :
    (N:ℝ)/log N + 0.999999999999 * N / (log N)^2 ≤ T09.X N := by
  have hN := above hn
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hb := sum_le_exp_of_nonneg hl.le 3
  rw [exp_log hp] at hb
  norm_num [sum_range_succ, Nat.factorial] at hb
  have hbig : 4*log N + 2 ≤ 0.000000000001 * N := by
    linarith only [hb, K15.huge hn,
      mul_nonneg (sub_nonneg.mpr (K15.huge hn)) hl.le]
  have h := sum_le_sum (s := range (N-2)) fun i _ ↦ kernel_credit (log N) i
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_range_sub, ← mul_sum,
    potential, Nat.cast_sub (show 2 ≤ N by omega), Nat.cast_ofNat, sub_add_cancel,
    potential, Nat.cast_zero, zero_add] at h
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hl), mul_add, mul_div_cancel₀ _ (by positivity),
    show log N ^ 2 * ((N:ℝ)/log N) = N * log N by field_simp]
  unfold T09.X
  linarith only [h, hbig, Real.log_two_gt_d9]

/-- The same density lower bound, with the tightened delayed mass. -/
theorem base_tight (hn : threshold ≤ N) (he : Even N) :
    12.9023389317 * (H N + 0.999999999999 * (H N/log N)) ≤
      T09.X N * Q11.density (small N ordinary) := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := mul_le_mul (mass_tight hn) (BE03.density hn he) (by positivity) (BL01.mass_nonneg N)
  have h₁ : ((N:ℝ)/log N + 0.999999999999 * N / (log N)^2) *
      (12.9023389317 * CN N / log N) =
      12.9023389317 * (H N + 0.999999999999 * (H N/log N)) := by
    unfold H
    ring
  rw [h₁] at h
  exact h

/-- Improved first-pair anchor with the original fixed error charge. -/
theorem anchor_full_tight (hn : threshold ≤ N) (he : Even N) :
    0.213078564641308302 * (H N + 0.999999999999 * (H N / Real.log N)) - 3 * totalErr N ≤
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  have hp := P13.hpos (above hn)
  change _ ≤ BQ16.diag N 0
  linarith only [hp, div_pos hp hl, R70A08.price00 hn he, base_tight hn he]

#print axioms mass_tight
#print axioms base_tight
#print axioms anchor_full_tight
end Article169.R71A08
