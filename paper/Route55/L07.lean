import Route53.Kernel53
import Route53.S12

/-! Upper bounds for the ordinary sieve factor at four levels. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Article169.BL07
open Real Sift GoldbachBelowTwo.Sieve MeasureTheory intervalIntegral
variable {N : ℕ} {a b s y : ℝ}

/-- The 1024th harmonic number gives an upper bound for Euler's constant. -/
theorem constant_upper : cBuchstab ≤ 3.564 := by
  have hh : harmonic 1024 ≤ (7509176 / 1000000 : ℚ) := by decide +kernel
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hh'
  have hg := eulerMascheroniConstant_lt_eulerMascheroniSeq' 1024
  rw [eulerMascheroniSeq', ite_eq_right (by decide : (1024 : ℕ) ≠ 0),
    show (↑(1024:ℕ) : ℝ) = 2^10 by norm_num, log_pow, Nat.cast_ofNat] at hg
  have h : eulerMascheroniConstant ≤ 0.57771 := by linarith only [hg,hh',log_two_gt_d9]
  have he := (exp_le_exp.mpr h).trans
    (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 8))
  unfold cBuchstab
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]

private def J (x : ℝ) := ∫ t in (2:ℝ)..x, log (t - 1) / t

private theorem integrable (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => log (t - 1) / t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  refine ((continuousOn_id.sub continuousOn_const).log ?_).div continuousOn_id ?_
  · intro t ht
    show t - 1 ≠ 0
    linarith only [ha,ht.1]
  · intro t ht
    show t ≠ 0
    linarith only [ha,ht.1]

/-- A tangent bound for the logarithm gives an affine majorant after division by t. -/
private theorem line {m t : ℝ} (hm : 1 < m) (ht : 1 < t)
    (hl : log (m - 1) ≤ y) (hy : y ≤ 1) :
    log (t - 1) / t ≤ y/m + (((m-1)⁻¹ - y/m)/m) * (t-m) := by
  have hm' : 0 < m := by linarith
  have h1 : 0 < m - 1 := by linarith
  have h2 : 0 < t - 1 := by linarith
  have h := log_le_sub_one_of_pos (div_pos h2 h1)
  rw [log_div h2.ne' h1.ne', show (t-1)/(m-1)-1 = (m-1)⁻¹*(t-m) by field_simp; ring] at h
  have hk : 0 ≤ ((m-1)⁻¹ - y/m)/m := by
    apply div_nonneg _ hm'.le
    rw [sub_nonneg, ← one_div]
    exact (div_le_div_of_nonneg_right hy hm'.le).trans
      (one_div_le_one_div_of_le h1 (by linarith))
  rw [div_le_iff₀ (by linarith : 0 < t)]
  calc
    _ ≤ y + (m-1)⁻¹*(t-m) := by linarith only [hl,h]
    _ ≤ _ + (((m-1)⁻¹ - y/m)/m)*(t-m)^2 :=
      le_add_of_nonneg_right (mul_nonneg hk (sq_nonneg _))
    _ = _ := by field_simp; ring

private theorem panel (ha : 2 ≤ a) (hab : a ≤ b)
    (hl : log ((a+b)/2 - 1) ≤ y) (hy : y ≤ 1) :
    J b ≤ J a + (b-a)*(y/((a+b)/2)) := by
  let m := (a+b)/2
  let k := ((m-1)⁻¹ - y/m)/m
  have hi : IntervalIntegrable (fun t : ℝ => k*(t-m)) volume a b :=
    (intervalIntegrable_id.sub intervalIntegrable_const).const_mul k
  have h := integral_mono_on hab (integrable ha hab)
    ((intervalIntegrable_const (c := y/m)).add hi)
    (fun t ht => line (by unfold m; linarith : 1 < m) (by linarith [ht.1]) hl hy)
  unfold J
  rw [← integral_add_adjacent_intervals (integrable le_rfl ha) (integrable ha hab)]
  refine add_le_add le_rfl (h.trans_eq ?_)
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_id
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  unfold m
  ring

private theorem log_upper {x : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (ht : x ≤ ∑ i ∈ Finset.range 8, y^i / (i.factorial:ℝ)) : log x ≤ y :=
  (log_le_iff_le_exp hx).mpr (ht.trans (sum_le_exp_of_nonneg hy 8))

private theorem J_short : J 2.9 ≤ 0.1261 := by
  have h₀ : J 2 = 0 := by simp [J]
  have h₁ := panel (a:=2) (b:=2.3) (y:=0.1398) le_rfl (by norm_num)
    (by apply log_upper <;> norm_num [Finset.sum_range_succ,Nat.factorial]) (by norm_num)
  have h₂ := panel (a:=2.3) (b:=2.6) (y:=0.3716) (by norm_num) (by norm_num)
    (by apply log_upper <;> norm_num [Finset.sum_range_succ,Nat.factorial]) (by norm_num)
  have h₃ := panel (a:=2.6) (b:=2.9) (y:=0.5597) (by norm_num) (by norm_num)
    (by apply log_upper <;> norm_num [Finset.sum_range_succ,Nat.factorial]) (by norm_num)
  norm_num at h₀ h₁ h₂ h₃ ⊢
  linarith only [h₀,h₁,h₂,h₃]

private theorem J_long : J 3.48 ≤ 0.268 := by
  have h₃ := J_short
  have h₄ := panel (a:=2.9) (b:=3.2) (y:=0.7179) (by norm_num) (by norm_num)
    (by apply log_upper <;> norm_num [Finset.sum_range_succ,Nat.factorial]) (by norm_num)
  have h₅ := panel (a:=3.2) (b:=3.48) (y:=0.8502) (by norm_num) (by norm_num)
    (by apply log_upper <;> norm_num [Finset.sum_range_succ,Nat.factorial]) (by norm_num)
  norm_num at h₃ h₄ h₅ ⊢
  linarith only [h₃,h₄,h₅]

private theorem F_initial (hs : 0 < s) (hu : s ≤ 3) :
    buchstabF cBuchstab s ≤ 3.564/s := by
  rw [buchstabF_on_zero_three _ hs hu]
  exact div_le_div_of_nonneg_right constant_upper hs.le

private theorem F_integral (hs : 3 ≤ s) (hu : s ≤ 5) (hy : 0 ≤ y)
    (h : J (s-1) ≤ y) : buchstabF cBuchstab s ≤ 3.564/s * (1+y) := by
  have hp : 0 < s := by linarith
  rw [buchstabF_eq_on_3_5 _ hs hu]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h)
    (div_nonneg cBuchstab_pos.le hp.le)) ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right constant_upper hp.le)
    (by positivity)

theorem F_23599 : buchstabF cBuchstab 2.3599 ≤ 1.5103 :=
  (F_initial (by norm_num) (by norm_num)).trans (by norm_num)

theorem F_three : buchstabF cBuchstab 3 ≤ 1.188 :=
  (F_initial (by norm_num) le_rfl).trans (by norm_num)

theorem F_39 : buchstabF cBuchstab 3.9 ≤ 1.0291 := by
  have h : J (3.9 - 1) ≤ 0.1261 := by rw [show (3.9:ℝ)-1 = 2.9 by norm_num]; exact J_short
  exact (F_integral (by norm_num) (by norm_num) (by norm_num) h).trans (by norm_num)

theorem F_448 : buchstabF cBuchstab 4.48 ≤ 1.00874 := by
  have h : J (4.48 - 1) ≤ 0.268 := by rw [show (4.48:ℝ)-1 = 3.48 by norm_num]; exact J_long
  exact (F_integral (by norm_num) (by norm_num) (by norm_num) h).trans (by norm_num)

attribute [local irreducible] Mertens52.eps

/-- A certified value of the upper function applies to every larger level. -/
theorem ordinary_le {D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^a ≤ D)
    (hs : 0 < s) (hsa : s * ordinary ≤ a) (hF : buchstabF cBuchstab s ≤ y) :
    Kernel53.factor true N ordinary D ≤ y + 1/10^6 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz : 0 < log (Core53.z N ordinary) := by
    rw [Core53.z, log_rpow hp]
    exact mul_pos (by norm_num [ordinary]) (log_pos hN)
  have hl : s ≤ log (Kernel53.level N ordinary D) / log (Core53.z N ordinary) := by
    rw [le_div_iff₀ hz]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp a) (hD.trans (le_max_right _ _)))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsa (log_pos hN).le
  have h := buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (hs.trans_le hl)) hl
  have he : 25000 * Mertens52.eps ≤ 1 / 10^6 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 6 ≤ 9995))
  exact add_le_add (h.trans hF) he

theorem factor_20539_le {D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^(0.20539:ℝ) ≤ D) :
    Kernel53.factor true N ordinary D ≤ 1.510301 :=
  (ordinary_le hn hD (by norm_num) (by norm_num [ordinary]) F_23599).trans (by norm_num)

theorem factor_262_le {D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^(0.262:ℝ) ≤ D) :
    Kernel53.factor true N ordinary D ≤ 1.188001 :=
  (ordinary_le hn hD (by norm_num) (by norm_num [ordinary]) F_three).trans (by norm_num)

theorem factor_34_le {D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^(0.34:ℝ) ≤ D) :
    Kernel53.factor true N ordinary D ≤ 1.029101 :=
  (ordinary_le hn hD (by norm_num) (by norm_num [ordinary]) F_39).trans (by norm_num)

theorem factor_39_le {D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^(0.39:ℝ) ≤ D) :
    Kernel53.factor true N ordinary D ≤ 1.008741 :=
  (ordinary_le hn hD (by norm_num) (by norm_num [ordinary]) F_448).trans (by norm_num)

theorem factor (hn : threshold ≤ N) :
    Kernel53.factor true N ordinary ((N:ℝ)^(0.20539:ℝ)) ≤ 1.52 :=
  (factor_20539_le hn le_rfl).trans (by norm_num)

theorem factor_262 (hn : threshold ≤ N) :
    Kernel53.factor true N ordinary ((N:ℝ)^(0.262:ℝ)) ≤ 1.19 :=
  (factor_262_le hn le_rfl).trans (by norm_num)

theorem factor_34 (hn : threshold ≤ N) :
    Kernel53.factor true N ordinary ((N:ℝ)^(0.34:ℝ)) ≤ 1.05 :=
  (factor_34_le hn le_rfl).trans (by norm_num)

theorem factor_39 (hn : threshold ≤ N) :
    Kernel53.factor true N ordinary ((N:ℝ)^(0.39:ℝ)) ≤ 1.01 :=
  (factor_39_le hn le_rfl).trans (by norm_num)

end Article169.BL07
