import Route55.L11
import Route55.D10
import Route54.Four54

/-! A shifted density estimate and a polynomial lower bound for the first
nonzero integral correction in the lower linear sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 5000000

namespace Article169.BE04
open Real Sift Book52 GoldbachBelowTwo.Sieve MeasureTheory intervalIntegral
attribute [local irreducible] Mertens52.eps
variable {N : ℕ}

/-- Transfer the ordinary density through the interval between the two cutoffs. -/
theorem density (hn : threshold ≤ N) (he : Even N) :
    10.68423888 * CN N / log N ≤ Q11.density (small N Sift.shifted) := by
  have h := BL11.density hn he
  have hc : Q11.density (small N ordinary) * (100 / 1149) ≤
      (1 + Mertens52.eps) * (Q11.density (small N Sift.shifted) * (21 / 200)) :=
    S17.density_compare hn (a := ordinary) (c := Sift.shifted)
      (by norm_num [ordinary]) (by norm_num [ordinary, Sift.shifted])
  have hs := (positive_density he Sift.shifted).le
  have hl := mul_le_mul_of_nonneg_right Positive54.eps_small hs
  rw [mul_div_assoc] at h ⊢
  linarith only [h, hc, hs, hl]

/-- A quadratic minorant for the integrand in the upper Buchstab function. -/
private theorem integrand {t : ℝ} (ht : 2 ≤ t) :
    (162 * (t-2) - 108 * (t-2)^2) / 343 ≤ log (t-1) / t := by
  have hp : 0 < t := by linarith
  have hx : (t-2)/t < 1 := (div_lt_one hp).mpr (by linarith)
  have hl := sum_range_le_log_div (div_nonneg (sub_nonneg.mpr ht) hp.le) hx 1
  rw [show (1 + (t-2)/t) / (1 - (t-2)/t) = t-1 by
    rw [div_eq_iff (sub_pos.mpr hx).ne']
    field_simp
    ring] at hl
  norm_num [Finset.sum_range_succ] at hl
  rw [le_div_iff₀ hp]
  refine le_trans ?_ (show 2*((t-2)/t) ≤ log (t-1) by linarith only [hl])
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr ht)
    (mul_nonneg (sq_nonneg (3*(t-2)-1)) (by linarith : 0 ≤ 12*(t-2)+38))]

private theorem inner {b : ℝ} (hb : 2 ≤ b) :
    (81 * (b-2)^2 - 36 * (b-2)^3) / 343 ≤ ∫ t in (2:ℝ)..b, log (t-1) / t := by
  let f := fun t : ℝ => (162 * (t-2) - 108 * (t-2)^2) / 343
  let F := fun t : ℝ => (81 * (t-2)^2 - 36 * (t-2)^3) / 343
  have hi : IntervalIntegrable f volume 2 b := (by unfold f; fun_prop : Continuous f).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t : ℝ => log (t-1) / t) volume 2 b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    refine ((continuousOn_id.sub continuousOn_const).log ?_).div continuousOn_id ?_
    · intro t ht
      show t - 1 ≠ 0
      linarith [ht.1]
    · intro t ht
      show t ≠ 0
      linarith [ht.1]
  have hd : ∀ t ∈ Set.uIcc (2:ℝ) b, HasDerivAt F (f t) t := by
    intro t _
    have h := (hasDerivAt_id' t).sub_const 2
    unfold F f
    convert (((h.pow 2).const_mul 81).sub ((h.pow 3).const_mul 36) |>.div_const 343) using 1
    ring
  have h := integral_mono_on hb hi hj (fun _ ht => integrand ht.1)
  rw [integral_eq_sub_of_hasDerivAt hd hi, show F 2 = 0 by norm_num [F], sub_zero] at h
  exact h

/-- The second tangent retains a positive contribution throughout the last panel. -/
private theorem upper_integrand {t : ℝ} (ht : 4 ≤ t) (hu : t ≤ 14/3) :
    cBuchstab * ((t-1)⁻¹ + (180 * (t-4)^2 - 108 * (t-4)^3) / 2401) ≤
      buchstabF cBuchstab (t-1) := by
  rw [buchstabF_eq_on_3_5 _ (by linarith) (by linarith), div_mul_eq_mul_div]
  have hp : 0 < t-1 := by linarith
  rw [le_div_iff₀ hp, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ cBuchstab_pos.le
  rw [add_mul, inv_mul_cancel₀ hp.ne']
  refine add_le_add le_rfl (le_trans ?_ (inner (by linarith : 2 ≤ t-1-1)))
  linarith only [sq_nonneg ((t-4)*(2*(t-4)-1))]

private theorem recursion :
    cBuchstab * (log (14/3 - 1) + (60 * (14/3-4)^3 - 27 * (14/3-4)^4) / 2401) ≤
      (14/3) * buchstabf cBuchstab (14/3) := by
  let f := fun t : ℝ => (t-1)⁻¹ + (180 * (t-4)^2 - 108 * (t-4)^3) / 2401
  let F := fun t : ℝ => log (t-1) + (60 * (t-4)^3 - 27 * (t-4)^4) / 2401
  have hab : (4:ℝ) ≤ 14/3 := by norm_num
  have hi : IntervalIntegrable f volume 4 (14/3) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    unfold f
    have hpol : Continuous (fun t : ℝ => (180 * (t-4)^2 - 108 * (t-4)^3) / 2401) := by
      fun_prop
    refine ContinuousOn.add ((continuousOn_id.sub continuousOn_const).inv₀ ?_) hpol.continuousOn
    intro t ht
    show t-1 ≠ 0
    linarith only [ht.1]
  have hd : ∀ t ∈ Set.uIcc (4:ℝ) (14/3), HasDerivAt F (f t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have h := (hasDerivAt_id' t).sub_const 4
    have hl := ((hasDerivAt_id' t).sub_const 1).log (by
      show t-1 ≠ 0
      linarith only [ht.1])
    unfold F f
    convert hl.add ((((h.pow 3).const_mul 60).sub ((h.pow 4).const_mul 27)).div_const 2401) using 1
    ring
  have h := integral_mono_on hab (hi.const_mul cBuchstab)
    (buchstab_intervalIntegrable_shift (buchstabF_continuousOn _) (by norm_num) (by norm_num))
    (fun t ht => upper_integrand ht.1 ht.2)
  rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt hd hi,
    ← buchstabf_integral_eq _ (by norm_num) hab,
    buchstabf_eq_on_2_4 _ (by norm_num : (2:ℝ) ≤ 4) le_rfl] at h
  unfold F at h
  linarith only [h]

/-- The first correction above parameter four improves the reciprocal bound. -/
theorem buchstab_lower : 0.9957207 ≤ buchstabf cBuchstab (14/3) := by
  have hc : 3.5621447 ≤ cBuchstab := by
    have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57721564) 10).trans
      (exp_le_exp.mpr BD10.gamma_lower)
    unfold cBuchstab
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hl : 1.29928298 ≤ log (14/3-1) := by
    have h := sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/10)
      (by norm_num : (1:ℝ)/10 < 1) 5
    rw [show (1+(1:ℝ)/10)/(1-1/10) = (14/3-1)/3 by norm_num,
      log_div (by norm_num) (by norm_num)] at h
    norm_num [Finset.sum_range_succ] at h
    linarith only [h, log_three_gt_d9]
  have h := mul_le_mul hc
    (add_le_add_left hl ((60 * (14/3-4)^3 - 27 * (14/3-4)^4) / 2401))
    (by norm_num) cBuchstab_pos.le
  linarith only [h, recursion]

/-- Finite shifted root estimate under the uniform progression bound. -/
theorem shifted (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    10.638507 * H N < Book52.sift N Sift.shifted := by
  have h := Pair54.numeric hn he hb (by norm_num [ordinary, Sift.shifted]) le_rfl
    (density hn he) (Four54.at_parameter hn (v := 0.9957197) (s := 14/3)
      (by norm_num [Sift.shifted]) (by norm_num) (by norm_num [Sift.shifted])
      (by linarith only [buchstab_lower])) (by norm_num) (by norm_num)
  linarith only [h, P13.hpos (above hn)]

end Article169.BE04
