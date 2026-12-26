import Route55.D15
import Route55.D10
import Route55.D11
import Route55.L11

/-! The switch deletes a complement only once. Its excess multiplicity
is the first band count less the loss between the two root sieves. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.BE11
open Finset Real Sift Tables Book52 Filter
open Kernel53 Ideal53 Prime55 Charge55 GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps
variable {N : ℕ}

/-- The zero label survives the restriction to low marks. -/
theorem hits_eq (N : ℕ) :
    (∑ p ∈ V20.survivors N, ((V20.low N (N-p)).count 0 : ℝ)) =
      J12a.bandCount N 0 := by
  rw [Band55.count_band, ← T13.first_eq,T13.firstMoment]
  simp [V20.low,T13.hits,List.count_filter]

theorem switch_eq (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, if 0 ∈ V20.low N (N-p) then (1:ℝ) else 0) =
      ((V20.survivors N).card : ℝ) - sift N shifted := by
  rw [← J11a.rough_eq hn,sift,J13a.loss_card,← sum_boole]
  simp [V20.low]

/-- Every hit after the first is a correction to the switch. -/
theorem correction (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, (((V20.low N (N-p)).count 0:ℝ) -
      (if 0 ∈ V20.low N (N-p) then (1:ℝ) else 0))) =
      J12a.bandCount N 0 - Book52.sift N Sift.ordinary + Book52.sift N Sift.shifted := by
  rw [sum_sub_distrib, hits_eq, switch_eq hn, sift, sift, J11a.rough_eq hn]
  ring

/-- Use the same unrounded main term in all three estimates. -/
def base (N : ℕ) := T09.X N * Q11.density (small N ordinary)

theorem base_lower (hn : threshold ≤ N) (he : Even N) :
    12.8898 * H N ≤ base N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := mul_le_mul (BL01.mass_lower hn) (BL11.density hn he) (by positivity) (BL01.mass_nonneg N)
  refine le_trans ?_ h
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num :
    (12.8898:ℝ) ≤ 0.99999*12.89) (P13.hpos (above hn)).le) ?_
  unfold H
  exact le_of_eq (by ring)

private theorem shifted_ratio (hn : threshold ≤ N) (he : Even N) :
    0.82887811 * Q11.density (small N ordinary) ≤ Q11.density (small N shifted) := by
  have h := S17.density_compare hn (a:=ordinary) (c:=shifted)
    (by norm_num [ordinary]) (by norm_num [ordinary,shifted])
  have hs := (positive_density he shifted).le
  have hl := mul_le_mul_of_nonneg_right Positive54.eps_small hs
  unfold ordinary shifted at *
  linarith only [h, hs, hl]

theorem shifted_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.82210285 * base N - 3 * (H N / 10^139) ≤ sift N shifted := by
  have h := Pair54.base hn he hb (by norm_num [ordinary,shifted]) (le_refl shifted)
  have h4 : 4 ≤ N := by
    have hh : (4:ℝ) ≤ N := by
      linarith only [K15.huge hn,log_le_sub_one_of_pos (by exact_mod_cast
        (show 0 < N from lt_trans (by decide) (show 1 < N from above hn)) : (0:ℝ) < N)]
    exact_mod_cast hh
  rw [Sharp54.mass_eq h4,price,Nat.totient_one,Nat.cast_one,div_one] at h
  have hf := Four54.at_parameter hn (v:=0.991826) (s:=14/3) (by norm_num [shifted] : 0 < shifted)
    (by norm_num) (by norm_num [shifted]) (by linarith only [Ux07.shift_bound])
  have ht := mul_le_mul (shifted_ratio hn he) hf (by norm_num) (positive_density he shifted).le
  have hh := mul_le_mul_of_nonneg_left ht (BL01.mass_nonneg N)
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  unfold base
  linarith only [hh,h,hp]

private theorem beta (hn : threshold ≤ N) (he : Even N) (D : ℝ) :
    |T04.beta false N ordinary D| ≤ 2 :=
  (Ux04.beta_small hn he le_rfl D).trans
    (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

private theorem band_error (hn : threshold ≤ N) (he : Even N)
    (D : ℕ → ℝ) (hu : admissible N D) :
    (∑ d ∈ G19.late N, |test false N d ordinary (D d) (realAP N) -
      price false N d ordinary (D d) (T09.X N)|) ≤ 3 * totalErr N := by
  have h := tails hn hu false
  have hs : (∑ d ∈ G19.late N, |Ux17.E N d|) ≤ totalErr N :=
    sum_le_sum_of_subset_of_nonneg (inside hn) fun _ _ _ => abs_nonneg _
  refine le_trans ?_ (show _ ≤ 3*totalErr N from
    (add_le_add h (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))).trans (by linarith))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  refine (abs_sub_le _ (Ux17.center false N d ordinary (D d)) _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (beta hn he _) (abs_nonneg _)

private theorem parameter (hn : threshold ≤ N) :
    log (Kernel53.level N ordinary ((N:ℝ)^BD15.power 0)) / log (Core53.z N ordinary) =
      4.53738951 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have he : BD15.power 0 = 0.394899 := by
    norm_num [BD15.power,Range52.edge,edges,List.getD]
  rw [he,Kernel53.level,Core53.z,max_eq_right
    (rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary] : ordinary ≤ 0.394899)),
    log_rpow hp,log_rpow hp,div_eq_iff (mul_pos (by norm_num [ordinary]) (log_pos hN)).ne']
  unfold ordinary
  ring

open MeasureTheory intervalIntegral in
private theorem lower_log {s : ℝ} (hs : 2 ≤ s) :
    cBuchstab * log (s-1) ≤ s * buchstabf cBuchstab s := by
  have hi : IntervalIntegrable (fun t : ℝ => (t-1)⁻¹) volume 2 s := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun t ht => ?_
    rw [Set.uIcc_of_le hs] at ht
    show t - 1 ≠ 0
    linarith [ht.1]
  have hd : ∀ t ∈ Set.uIcc (2:ℝ) s, HasDerivAt (fun x : ℝ => log (x-1)) (t-1)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have h : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1:ℝ)
    simpa using h.log (by linarith [ht.1])
  have hl : (∫ t in (2:ℝ)..s, (t-1)⁻¹) = log (s-1) := by
    rw [integral_eq_sub_of_hasDerivAt hd hi]
    norm_num
  have h := buchstabf_integral_eq_from_two cBuchstab hs
  rw [buchstabf_le_two _ le_rfl,mul_zero,sub_zero] at h
  rw [h,← hl,← intervalIntegral.integral_const_mul]
  refine integral_mono_on hs (hi.const_mul _) (buchstab_intervalIntegrable_shift
    (buchstabF_continuousOn _) (by norm_num) (by linarith)) fun t ht => ?_
  have hp : 0 < t-1 := by linarith [ht.1]
  rw [← div_eq_mul_inv]
  have hF := (buchstabF_sandwich cBuchstab_pos (le_refl 2) (s:=t-1))
  by_cases hu : t-1 ≤ 3
  · exact (buchstabF_on_zero_three _ hp hu).ge
  have hh := (hF (by linarith)).1
  rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num),buchstabf_le_two _ (by norm_num)] at hh
  rw [div_le_iff₀ hp,mul_comm]
  linarith only [hh]

theorem level0_factor (hn : threshold ≤ N) :
    0.99183 ≤ Kernel53.factor false N ordinary ((N:ℝ)^BD15.power 0) := by
  have hc : 3.56214 ≤ cBuchstab := by
    unfold cBuchstab
    have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57721564) 10).trans
      (exp_le_exp.mpr BD10.gamma_lower)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    norm_num [sum_range_succ,Nat.factorial]
  have hl : 1.26338 ≤ log (4.53738951 - 1) := by
    rw [le_log_iff_exp_le (by norm_num),show (1.26338:ℝ) = (2:ℕ)*0.63169 by norm_num,exp_nat_mul]
    refine (pow_le_pow_left₀ (exp_pos _).le
      (Real.exp_bound' (by norm_num) (by norm_num) (n:=10) (by norm_num)) _).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  have hh := (mul_le_mul hc hl (by norm_num) cBuchstab_pos.le).trans (lower_log (by norm_num))
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,parameter hn]
  linarith only [hh,Positive54.eps_small]

/-- The lower sieve at the right edge of the first band, with the total
progression discrepancy charged only once. -/
theorem level0_lower (hn : threshold ≤ N) (he : Even N) :
    0.99183 * 0.187682162 * base N - 3 * totalErr N ≤ J12a.bandCount N 0 := by
  let D := fun d => if d ∈ J12a.band N 0 then (N:ℝ)^BD15.power 0 else (N:ℝ)^(0.20539:ℝ)
  have ha : admissible N D := by
    intro d hd
    unfold D
    split
    · exact BD15.support hn (by decide) (by assumption)
    · exact admissible_fixed hn d hd
  let err := fun d => |test false N d ordinary (D d) (realAP N) -
      price false N d ordinary (D d) (T09.X N)|
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f:=err) hs
    (fun _ _ _ => abs_nonneg _)).trans (band_error hn he D ha)
  have hp := (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hx : 0.99183 * 0.187682162 * base N ≤
      (base N * Kernel53.factor false N ordinary ((N:ℝ)^BD15.power 0)) *
        (∑ d ∈ J12a.band N 0, 1/((d:ℝ)-1)) := by
    rw [mul_comm _ (base N),← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (level0_factor hn) hp) (BD11.band0 hn)
      (by norm_num) (mul_nonneg hp (le_trans (by norm_num) (level0_factor hn)))
  rw [Band55.count_band]
  refine (sub_le_sub hx herr).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [Prime55.count_eq]
  refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) d (D d)).1
  have pr := (facts hn (hs hd)).1
  have heq : price false N d ordinary (D d) (T09.X N) =
      base N * Kernel53.factor false N ordinary ((N:ℝ)^BD15.power 0) * (1/((d:ℝ)-1)) := by
    rw [price, Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,base,
      show D d = (N:ℝ)^BD15.power 0 from ite_eq_left hd]
    ring
  rw [← heq]
  unfold err
  linarith only [neg_le_abs (test false N d ordinary (D d) (realAP N) -
    price false N d ordinary (D d) (T09.X N))]

private theorem upper_start (hn : threshold ≤ N) :
    buchstabF cBuchstab 4.53738951 ≤ 1.006051 := by
  have h := BD15.factor hn (by decide : 0 < 16) le_rfl
  have e : (BD15.cap 0:ℝ) = 1.006051 := by norm_num [BD15.cap,List.getD]
  simp only [Kernel53.factor,ite_true,parameter hn,e] at h
  have h0 : 0 ≤ 25000 * Mertens52.eps := by rw [S12.preGen_error]; positivity
  linarith only [h,h0]

private theorem f_upper {s x y : ℝ} (hs : 2 ≤ s) (hu : s ≤ 4) (hx : 0 ≤ x)
    (h : s - 1 ≤ ∑ k ∈ range 11, x^k / (k.factorial:ℝ))
    (hy : 3.562588 * x ≤ y * s) : buchstabf cBuchstab s ≤ y := by
  have hl := (log_le_iff_le_exp (by linarith : 0 < s-1)).mpr
    (h.trans (sum_le_exp_of_nonneg hx 11))
  rw [buchstabf_eq_on_2_4 _ hs hu]
  have h1 := mul_le_mul BD07.constant_upper hl (log_nonneg (by linarith)) (by norm_num)
  have hpos : 0 < s := by linarith
  field_simp
  linarith only [h1,hy]

/-- Advance the upper estimate by integrating the lower function on
five short intervals, then using its global upper bound of one. -/
theorem root_factor (hn : threshold ≤ N) :
    Kernel53.factor true N ordinary ((N:ℝ)^(0.499899:ℝ)) ≤ 1.00201 := by
  refine (BL07.ordinary_le hn le_rfl (s:=5.74) (by norm_num)
    (by norm_num [ordinary]) (y:=1.002009) ?_).trans (by norm_num)
  have f1 : buchstabf cBuchstab (4.65-1) ≤ 0.95123 :=
    f_upper (x:=0.97456) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ,Nat.factorial]) (by norm_num)
  have f2 : buchstabf cBuchstab (4.75-1) ≤ 0.96106 :=
    f_upper (x:=1.01161) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ,Nat.factorial]) (by norm_num)
  have f3 : buchstabf cBuchstab (4.85-1) ≤ 0.96914 :=
    f_upper (x:=1.04732) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ,Nat.factorial]) (by norm_num)
  have f4 : buchstabf cBuchstab (4.95-1) ≤ 0.97571 :=
    f_upper (x:=1.08181) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ,Nat.factorial]) (by norm_num)
  have f5 : buchstabf cBuchstab (5-1) ≤ 0.97849 :=
    f_upper (x:=1.09862) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ,Nat.factorial]) (by norm_num)
  have f6 : buchstabf cBuchstab (5.74-1) ≤ 1 := by
    simpa using External.buchstabSeriesPremise_proved.buchstabf_le_one_sub_sum
      (by norm_num : (2:ℝ) ≤ 5.74-1) 0
  have step {a s : ℝ} (ha : 2 ≤ a) (hs : a ≤ s) :=
    (buchstabF_sandwich cBuchstab_pos ha hs).2
  linarith only [upper_start hn,f1,f2,f3,f4,f5,f6,
    step (by norm_num) (by norm_num : (4.53738951:ℝ) ≤ 4.65),
    step (by norm_num) (by norm_num : (4.65:ℝ) ≤ 4.75),
    step (by norm_num) (by norm_num : (4.75:ℝ) ≤ 4.85),
    step (by norm_num) (by norm_num : (4.85:ℝ) ≤ 4.95),
    step (by norm_num) (by norm_num : (4.95:ℝ) ≤ 5),
    step (by norm_num) (by norm_num : (5:ℝ) ≤ 5.74)]

/-- Upper bound for the ordinary root on the same progression scale
as the first band and the shifted root. -/
theorem ordinary_upper (hn : threshold ≤ N) (he : Even N) :
    sift N ordinary ≤ 1.00201 * base N + 3 * totalErr N := by
  let D := (N:ℝ)^(0.499899:ℝ)
  have hc : 0 < ordinary := by norm_num [ordinary]
  have hm : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 < N from above hn).le
  have hs : (↑(1:ℕ):ℝ) * Kernel53.level N ordinary D ≤ (N:ℝ)^(0.499899:ℝ) := by
    rw [Nat.cast_one,one_mul]
    exact max_le (rpow_le_rpow_of_exponent_le hm (by norm_num [ordinary])) le_rfl
  have ht : |test true N 1 ordinary D (realAP N) - price true N 1 ordinary D (T09.X N) -
      T04.beta true N ordinary D * Ux17.E N 1| ≤ totalErr N :=
    T04.test_bound hn he hc (d:=1) (by decide) (Nat.coprime_one_left _)
      (fun _ _ => Nat.coprime_one_left _) (Ux17.width_le hn hs) true (realAP N) (T09.X N)
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact Real.one_le_rpow hm (by norm_num)
  have hj : |Ux17.E N 1| ≤ totalErr N := single_le_sum (f:=fun q => |Ux17.E N q|)
    (fun _ _ => abs_nonneg _) hi
  have hk := mul_le_mul (BL04.beta hn he D) hj (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hk
  have hr : sift N ordinary ≤ test true N 1 ordinary D (realAP N) := by
    refine le_trans (le_of_eq ?_) (Test53.tests hn he hc 1 D).2
    rw [← V04.sift_mark]
    exact congrArg (sumAP N (small N ordinary))
      (show (fun _ : ℕ => (1:ℝ)) = V04.mark N 1 (fun _ => 1) by funext p; simp [V04.mark])
  have hp : 0 ≤ base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hv : price true N 1 ordinary D (T09.X N) ≤ 1.00201 * base N := by
    rw [price,Nat.totient_one,Nat.cast_one,div_one,← mul_assoc,mul_comm 1.00201]
    exact mul_le_mul_of_nonneg_left (root_factor hn) hp
  linarith only [hr,hv,(abs_le.mp ht).2,(abs_le.mp hk).2]

theorem level0_numeric (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    2.39942 * H N < J12a.bandCount N 0 := by
  linarith only [level0_lower hn he,base_lower hn he,Band55.small_error hn hb,
    P13.hpos (above hn)]

/-- The repeated hits contribute a strictly positive amount on the original pool. -/
theorem correction_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.08045 * H N < ∑ p ∈ V20.survivors N, (((V20.low N (N-p)).count 0:ℝ) -
      (if 0 ∈ V20.low N (N-p) then (1:ℝ) else 0)) := by
  rw [correction hn]
  linarith only [level0_lower hn he,ordinary_upper hn he,shifted_lower hn he hb,
    base_lower hn he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- No distribution hypothesis remains for sufficiently large even targets. -/
theorem correction_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    0.08045 * H N < ∑ p ∈ V20.survivors N, (((V20.low N (N-p)).count 0:ℝ) -
      (if 0 ∈ V20.low N (N-p) then (1:ℝ) else 0)) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact correction_lower hn he hb

end Article169.BE11
