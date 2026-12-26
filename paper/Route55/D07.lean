import Route55.Duo55
import Route55.L07
import Route55.L19

/-! Ordinary upper sieve factors for the early pairs and two single-mark levels. -/
noncomputable section
set_option autoImplicit false
namespace Article169.BD07
open Real Sift GoldbachBelowTwo.Sieve

variable {N : ℕ} {D a s : ℝ}

/-- Retain the precision of the harmonic estimate before rounding the exponential. -/
theorem constant_upper : cBuchstab ≤ 3.562588 := by
  have h := (exp_le_exp.mpr BL19.gamma_upper.le).trans
    (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 8))
  unfold cBuchstab
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem initial (ha : 0 < a) (hu : a ≤ 3) (hs : a ≤ s) :
    buchstabF cBuchstab s ≤ 3.562588 / a := by
  refine (buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr ha)
    (Set.mem_Ioi.mpr (ha.trans_le hs)) hs).trans ?_
  rw [buchstabF_on_zero_three _ ha hu]
  exact div_le_div_of_nonneg_right constant_upper ha.le

theorem F_pair (hs : 2.6529261 ≤ s) : buchstabF cBuchstab s ≤ 1.342891 :=
  (initial (by norm_num) (by norm_num) hs).trans (by norm_num)

theorem F_20539 (hs : 2.3599311 ≤ s) : buchstabF cBuchstab s ≤ 1.509616 :=
  (initial (by norm_num) (by norm_num) hs).trans (by norm_num)

/-- The short delay interval just above three is bounded by its right endpoint. -/
theorem F_262 (hs : 3.01038 ≤ s) : buchstabF cBuchstab s ≤ 1.183499 := by
  have hp : (0:ℝ) < 3.01038 := by norm_num
  refine (buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr hp)
    (Set.mem_Ioi.mpr (hp.trans_le hs)) hs).trans ?_
  have h := (buchstabF_sandwich cBuchstab_pos (by norm_num : (2:ℝ) ≤ 3)
    (by norm_num : (3:ℝ) ≤ 3.01038)).2
  rw [buchstabF_on_zero_three _ (by norm_num) le_rfl,
    buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num)] at h
  have hl := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3.01038 - 1 - 1)) cBuchstab_pos.le
  norm_num at h hl
  linarith only [h,hl,constant_upper]

/-- All the bounds allow larger sieve levels than their stated thresholds. -/
theorem pair_factor_le (hn : threshold ≤ N) (hD : Duo55.radius N ≤ D) :
    Kernel53.factor true N ordinary D ≤ 1.342892 := by
  unfold Duo55.radius at hD
  exact (BL07.ordinary_le hn hD (by norm_num) (by norm_num [ordinary])
    (F_pair le_rfl)).trans (by norm_num)

theorem factor_262_le (hn : threshold ≤ N) (hD : (N:ℝ)^(0.262:ℝ) ≤ D) :
    Kernel53.factor true N ordinary D ≤ 1.1835 :=
  (BL07.ordinary_le hn hD (by norm_num) (by norm_num [ordinary])
    (F_262 le_rfl)).trans (by norm_num)

theorem factor_20539_le (hn : threshold ≤ N) (hD : (N:ℝ)^(0.20539:ℝ) ≤ D) :
    Kernel53.factor true N ordinary D ≤ 1.509617 :=
  (BL07.ordinary_le hn hD (by norm_num) (by norm_num [ordinary])
    (F_20539 le_rfl)).trans (by norm_num)

theorem pair_factor (hn : threshold ≤ N) :
    Kernel53.factor true N Sift.ordinary (Duo55.radius N) ≤ 1.345 :=
  (pair_factor_le hn le_rfl).trans (by norm_num)

theorem factor_262 (hn : threshold ≤ N) :
    Kernel53.factor true N ordinary ((N:ℝ)^(0.262:ℝ)) ≤ 1.185 :=
  (factor_262_le hn le_rfl).trans (by norm_num)

theorem factor_20539 (hn : threshold ≤ N) :
    Kernel53.factor true N ordinary ((N:ℝ)^(0.20539:ℝ)) ≤ 1.5105 :=
  (factor_20539_le hn le_rfl).trans (by norm_num)

end Article169.BD07
