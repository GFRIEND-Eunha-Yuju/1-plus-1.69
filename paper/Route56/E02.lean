import Route55.D10
import Route55.D15

/-! Upper sieve at the high cutoff with the first Buchstab integral retained. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
open scoped Classical

namespace Article169.BE02
open Finset Real Sift Kernel53 GoldbachBelowTwo.Sieve MeasureTheory intervalIntegral

attribute [local irreducible] Mertens52.eps
variable {N : ℕ}

/-- The bound on the logarithm cancels the denominator in the first recursion. -/
private theorem integrand {t : ℝ} (ht : 2 ≤ t) :
    log (t - 1) / t ≤ (1 - (t - 1)⁻¹) / 2 := by
  have ht0 : 0 < t := by linarith
  have hx : 0 < t - 1 := by linarith
  have h := self_le_sinh_iff.mpr (log_nonneg (show 1 ≤ t - 1 by linarith))
  rw [sinh_log hx] at h
  refine (div_le_div_of_nonneg_right h ht0.le).trans_eq ?_
  field_simp
  ring

private theorem first_integral :
    (∫ t in (2:ℝ)..(3.124 - 1), log (t - 1) / t) ≤ 0.0035533 := by
  have hab : (2:ℝ) ≤ 3.124 - 1 := by norm_num
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc (2:ℝ) (3.124 - 1)) : 0 < t - 1 := by
    rw [Set.uIcc_of_le hab] at ht
    linarith only [ht.1]
  have hi : IntervalIntegrable (fun t : ℝ => log (t - 1) / t) volume 2 (3.124 - 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((continuousOn_id.sub continuousOn_const).log fun t ht => (hpos t ht).ne').div
      continuousOn_id (fun t ht => by change t ≠ 0; linarith only [hpos t ht])
  have hj : IntervalIntegrable (fun t : ℝ => (1 - (t - 1)⁻¹) / 2) volume 2 (3.124 - 1) := by
    exact (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).inv₀
      (fun t ht => (hpos t ht).ne'))).div_const 2 |>.intervalIntegrable
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (2:ℝ) (3.124 - 1)) :
      HasDerivAt (fun x : ℝ => (x - log (x - 1)) / 2) ((1 - (t - 1)⁻¹) / 2) t := by
    rw [← one_div]
    exact ((hasDerivAt_id' t).sub
      (((hasDerivAt_id' t).sub_const 1).log (hpos t ht).ne')).div_const 2
  refine (integral_mono_on hab hi hj (fun _ ht => integrand ht.1)).trans ?_
  rw [integral_eq_sub_of_hasDerivAt hd hj]
  have hl := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 31/531)
    (by norm_num) 2
  rw [show ((1:ℝ)+31/531)/(1-31/531) = 3.124-1-1 by norm_num] at hl
  rw [show (2:ℝ)-1 = 1 by norm_num, log_one]
  norm_num [Finset.sum_range_succ] at hl ⊢
  linarith only [hl]

/-- The upper sieve function at the ratio of the two exponents. -/
theorem F_3124 : buchstabF cBuchstab 3.124 ≤ 1.144446 := by
  rw [buchstabF_eq_on_3_5 _ (by norm_num) (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl first_integral)
    (div_nonneg cBuchstab_pos.le (by norm_num))).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right BD07.constant_upper (by norm_num : (0:ℝ) ≤ 3.124))
    (by norm_num)).trans (by norm_num)

private abbrev levelD (N : ℕ) := (N:ℝ)^(0.49984:ℝ)

theorem factor_upper (hn : threshold ≤ N) :
    Kernel53.factor true N 0.16 ((N:ℝ)^(0.49984:ℝ)) ≤ 1.144447 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from zero_lt_one.trans (above hn))
  have hz := log_pos ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.16))
  have h : 3.124 ≤ log (Kernel53.level N 0.16 (levelD N)) / log (Core53.z N 0.16) := by
    rw [le_div_iff₀ hz]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp (0.49984:ℝ)) (le_max_right _ _))
    rw [Core53.z, log_rpow hp, log_rpow hp]
    exact le_of_eq (by ring)
  have he : 25000 * Mertens52.eps ≤ 1 / 10^6 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 6 ≤ 9995))
  have hs : (1:ℝ) ≤ 3.124 := by norm_num
  have hf := (buchstabF_antitoneOn_one cBuchstab_pos (Set.mem_Ici.mpr hs)
    (Set.mem_Ici.mpr (hs.trans h)) h).trans F_3124
  exact (add_le_add hf he).trans (by norm_num)

private theorem price_upper (hn : threshold ≤ N) (he : Even N) :
    Ideal53.price true N 1 0.16 (levelD N) (T09.X N) ≤ 8.03202 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.16) (by norm_num))
  have hf := (mul_le_mul_of_nonneg_left (factor_upper hn) (positive_density he 0.16).le).trans
    (mul_le_mul_of_nonneg_right hd (by norm_num))
  rw [Ideal53.price, Nat.totient_one, Nat.cast_one, div_one]
  refine (mul_le_mul_of_nonneg_left hf (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity :
    0 ≤ 1.12291902 / 0.16 * CN N / log N * 1.144447)).trans ?_
  calc
    _ = (1.000001 * (1.12291902 / 0.16) * 1.144447) * H N := by unfold H; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

/-- Every prime tested by the sieve lies strictly below the rounded high cutoff. -/
private theorem base_le (hn : threshold ≤ N) :
    ((K05.base N (Cut.high N)).card : ℝ) ≤ V04.restricted N 0.16 (fun _ => 1) 1 := by
  rw [K05.base, ← sum_boole, ← V04.sift_mark, expand _ _ _ (is_prime _ _)]
  refine sum_le_sum fun p _ => ?_
  simp only [V04.mark, one_dvd, ite_true, mul_one, indicator]
  split
  · rename_i ha
    rw [ite_eq_left]
    intro q hq
    exact ha q (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (S10.small_lt_z hn hq)),
      is_prime _ _ _ hq⟩)
  · split <;> norm_num

/-- At level exponent 0.49984 the base correction costs at most one millionth
of the total discrepancy. -/
theorem high_upper_sharp (hn : threshold ≤ N) (he : Even N) :
    ((K05.base N (Cut.high N)).card : ℝ) ≤
      8.03202 * H N + 1.000001 * Charge55.totalErr N := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 < N from above hn).le
  have hc : (0:ℝ) < 0.16 := by norm_num
  have hw : (↑(1:ℕ):ℝ) * Kernel53.level N 0.16 (levelD N) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rw [Nat.cast_one,one_mul]
    exact max_le (rpow_le_rpow_of_exponent_le hN (by norm_num : (0.16:ℝ) ≤ 0.499899))
      (rpow_le_rpow_of_exponent_le hN (by norm_num : (0.49984:ℝ) ≤ 0.499899))
  have hs : Ideal53.separated N 1 0.16 := fun _ _ => Nat.coprime_one_left _
  have ht := (abs_le.mp (T04.test_bound hn he hc (by decide : 0 < (1:ℕ))
    (Nat.coprime_one_left _) hs (Ux17.width_le hn hw) true (realAP N) (T09.X N))).2
  have ho : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hE : |T04.err (realAP N) (T09.X N) 1| ≤ Charge55.totalErr N :=
    single_le_sum (f := fun m => |Ux17.E N m|) (fun _ _ => abs_nonneg _) ho
  have hb : |T04.beta true N 0.16 (levelD N)| ≤ 1 / 10^6 := by
    refine (BL04.beta_small hn he (by norm_num [ordinary]) _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^7)
      (pow_le_pow_right₀ (by norm_num) (by decide : 7 ≤ 10001))).trans (by norm_num)
  have hbE := mul_le_mul hb hE (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hbE
  change _ ≤ Charge55.totalErr N at ht
  refine (base_le hn).trans ((Test53.tests hn he hc 1 (levelD N)).2.trans ?_)
  linarith only [ht, (abs_le.mp hbE).2, price_upper hn he]

/-- High-sector count with the common signed error allowance. -/
theorem high_upper (hn : threshold ≤ N) (he : Even N) :
    ((K05.base N (Cut.high N)).card : ℝ) ≤ 8.1 * H N + 4 * Charge55.totalErr N :=
  (high_upper_sharp hn he).trans (add_le_add
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)
    (mul_le_mul_of_nonneg_right (by norm_num) (Band55.total_nonneg N)))

end Article169.BE02
