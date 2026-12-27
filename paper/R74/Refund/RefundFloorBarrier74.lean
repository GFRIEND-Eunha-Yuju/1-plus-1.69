import RefundFloorProbe73

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.RefundFloorBarrier74
open Finset Filter Real Sift Charge55 GoldbachBelowTwo.Sieve RefundFloorProbe73
attribute [local irreducible] Mertens52.eps
variable {N : ℕ} {t : Finset ℕ}

/-- Exact missing arithmetic input in the language of restricted AP counts. -/
theorem refund_iff_restricted :
    HasFloor Third58.refund ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
        c * H n ≤ ∑ u ∈ (J12a.band n 0).powersetCard 4,
          V04.restricted n ordinary (fun _ => 1) (modulus u) := by
  rw [positive_refund_iff_fourth]
  simp only [HasFloor, Quartic70.fourth, Quartic70.anchor_eq]

/-- The direct lower linear sieve is below its positive range even at level 1/2.
This says nothing about an upper bound on the actual fourth moment. -/
theorem direct_factor_nonpos (hn : threshold ≤ N) (ht : t ∈ Quartic70.window N)
    {D : ℝ} (hsup : (modulus t : ℝ) * D ≤ (N : ℝ) ^ (0.5 : ℝ)) :
    Kernel53.factor false N ordinary D ≤ 0 := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  have hu : (0.5 : ℝ) ≤ 6 * ordinary := by norm_num [ordinary]
  have hd : Kernel53.level N ordinary D ≤ (N : ℝ) ^ (2 * ordinary) := by
    apply max_le
    · exact rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary])
    · rw [Quartic70.power hn ht] at hsup
      have hprod : (N : ℝ) ^ (0.5 : ℝ) ≤
          (N : ℝ) ^ (4 * ordinary + Quartic70.excess N t) * (N : ℝ) ^ (2 * ordinary) := by
        rw [← rpow_add h0]
        exact rpow_le_rpow_of_exponent_le hN.le (by linarith only [hu, (Quartic70.size_sum ht).1])
      exact le_of_mul_le_mul_left (hsup.trans hprod) (rpow_pos_of_pos h0 _)
  have hs : log (Kernel53.level N ordinary D) / log (Core53.z N ordinary) ≤ 2 := by
    rw [div_le_iff₀ (log_pos hz)]
    refine le_trans (log_le_log ((zero_lt_one.trans hz).trans_le (le_max_left _ _)) hd) ?_
    rw [Core53.z, log_rpow h0, log_rpow h0, mul_assoc]
  have hs0 := div_nonneg (log_nonneg (hz.le.trans (le_max_left _ D))) (log_pos hz).le
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false]
  refine le_trans (sub_le_self _ (mul_nonneg (by norm_num) Mertens52.eps_nonneg)) ?_
  refine (buchstabf_monotoneOn_zero cBuchstab_pos (Set.mem_Ici.mpr hs0)
    (Set.mem_Ici.mpr (hs0.trans hs)) hs).trans ?_
  rw [buchstabf_eq_on_2_4 _ le_rfl (by norm_num)]
  norm_num

/-- A ceiling for the old certificate when only its refund is improved. -/
theorem old_refund_only_cap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.55007878819338957544 * H N + 232.26573920932482 * (H N / log N) +
        5.3207547 * Third58.refund N < (R - 18 * 1.699998) * H N := by
  have hp := P13.hpos (above hn)
  have hLog : (10 : ℝ)^12 ≤ log N := by linarith only [K15.huge hn]
  have h := div_le_div_of_nonneg_left hp.le (by norm_num : (0 : ℝ) < 10^12) hLog
  unfold R
  linarith only [h, hp, refund_cap hn he hb]

#print axioms refund_iff_restricted
#print axioms direct_factor_nonpos
#print axioms old_refund_only_cap
end Article169.RefundFloorBarrier74

