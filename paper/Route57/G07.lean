import Route57.Base57

/-! Isolated hits in the first three bands. The root at the fourth edge
counts the zero-hit survivors, and one unordered pair suffices for each
survivor with multiple hits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.BG07
open Finset Real Sift Duo55 Kernel53 GoldbachBelowTwo.Sieve
open private Article169.BE15.J Article169.BE15.point Article169.BE15.area
  Article169.BE15.integral_cap Article169.BE15.panel from Route56.E15

attribute [local irreducible] Mertens52.eps
variable {N : ℕ}

private theorem level_three {q : ℕ} :
    3 ≤ Tables.level N q ↔ 0.1345 ≤ log q / log N := by
  rw [V18.le_level_iff (by decide) (by decide)]
  norm_num [Tables.edges, List.getD]

/-- Raising the cutoff to the fourth edge removes precisely the positive hits. -/
theorem zero_eq (N : ℕ) :
    (((V20.survivors N).filter fun p => hits (V20.low N (N-p)) = 0).card : ℝ) =
      Book52.sift N 0.1345 := by
  rw [V20.survivors, filter_filter, ← sum_boole, Book52.sift, expand _ _ _ (is_prime _ _)]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_one, indicator]
  refine if_congr (Iff.trans ?_ (root_iff hp _)) rfl rfl
  rw [hits, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨hr.1, fun q hq => level_three.mp (le_of_not_gt fun hl => ?_)⟩
    apply h (Tables.level N q) _ (decide_eq_true hl)
    refine List.mem_filter.mpr ⟨?_, decide_eq_true (by omega)⟩
    rw [Tables.marks, List.mem_insertionSort]
    exact List.mem_map.mpr ⟨q, List.mem_dedup.mpr
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq), rfl⟩
  · rintro ⟨hm, h⟩
    refine ⟨⟨hm, fun q hq => le_trans (by norm_num) (h q hq)⟩, ?_⟩
    intro i hi hl
    have ht := (List.mem_filter.mp hi).1
    rw [Tables.marks, List.mem_insertionSort] at ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact (level_three.mpr (h q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
      (List.mem_dedup.mp hq)))).not_gt (of_decide_eq_true hl)

/-- The excess in the pair charge is supported only on three or more hits. -/
theorem isolate (N : ℕ) :
    ((V20.survivors N).card : ℝ) ≤ Book52.sift N 0.1345 +
      ((Base57.one N 3).card : ℝ) + moments N := by
  have hu : ((V20.survivors N).card : ℝ) = ∑ _ ∈ V20.survivors N, (1:ℝ) := by simp
  rw [hu, ← zero_eq, Base57.one, ← sum_boole, ← sum_boole, moments,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  unfold hits
  generalize ((V20.low N (N-p)).filter (· < 3)).length = k
  by_cases hk : k = 0
  · simp [hk]
  by_cases hj : k = 1
  · simp [hj]
  rw [ite_eq_right hk, ite_eq_right hj, zero_add, zero_add]
  exact_mod_cast (show 1 ≤ k.choose 2 from Nat.choose_pos (by omega))

/-- Extend the certified midpoint mesh by one panel to the required ratio. -/
theorem F_upper : buchstabF cBuchstab 3.71672 ≤ 1.040948 := by
  have hi := Article169.BE15.integral_cap 38 (by decide)
  rw [show Article169.BE15.point 38 = 271255201/100000000 by decide +kernel,
    show Article169.BE15.area 38 = 85154315/1000000000 by decide +kernel] at hi
  push_cast at hi
  have hl : log (((271255201/100000000:ℝ) + (3.71672-1))/2-1) ≤ 0.54 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    exact le_trans (by norm_num [sum_range_succ, Nat.factorial])
      (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.54) 6)
  have hp := Article169.BE15.panel (by norm_num) (by norm_num) hl (by norm_num)
  have hJ : Article169.BE15.J (3.71672 - 1) ≤ 0.0859836 := by linarith only [hi, hp]
  rw [buchstabF_eq_on_3_5 _ (by norm_num) (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ)
    (div_nonneg cBuchstab_pos.le (by norm_num))).trans ?_
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right BD07.constant_upper
    (by norm_num : (0:ℝ) ≤ 3.71672)) (by norm_num)).trans (by norm_num)

private abbrev radius (N : ℕ) := (N:ℝ)^(0.499899:ℝ)

theorem factor (hn : threshold ≤ N) :
    Kernel53.factor true N 0.1345 ((N:ℝ)^(0.499899:ℝ)) ≤ 1.040949 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz := log_pos ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.1345))
  have h : 3.71672 ≤ log (Kernel53.level N 0.1345 (radius N)) / log (Core53.z N 0.1345) := by
    rw [le_div_iff₀ hz]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp (0.499899:ℝ)) (le_max_right _ _))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (log_pos hN).le
  have hs : (1:ℝ) ≤ 3.71672 := by norm_num
  have hf := (buchstabF_antitoneOn_one cBuchstab_pos (Set.mem_Ici.mpr hs)
    (Set.mem_Ici.mpr (hs.trans h)) h).trans F_upper
  have he : 25000 * Mertens52.eps ≤ 1 / 10^6 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 6 ≤ 9995))
  exact (add_le_add hf he).trans (by norm_num)

private theorem price_upper (hn : threshold ≤ N) (he : Even N) :
    Ideal53.price true N 1 0.1345 (radius N) (T09.X N) ≤ 8.690726 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num))
  have hf := (mul_le_mul_of_nonneg_left (factor hn) (positive_density he 0.1345).le).trans
    (mul_le_mul_of_nonneg_right hd (by norm_num))
  rw [Ideal53.price, Nat.totient_one, Nat.cast_one, div_one]
  refine (mul_le_mul_of_nonneg_left hf (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity :
    0 ≤ 1.12291902 / 0.1345 * CN N / log N * 1.040949)).trans ?_
  calc
    _ = (1.000001 * (1.12291902 / 0.1345) * 1.040949) * H N := by unfold H; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

/-- The zero-hit root retains the common distribution error explicitly. -/
theorem zero_upper (hn : threshold ≤ N) (he : Even N) :
    Book52.sift N 0.1345 ≤ 8.690726 * H N + 3.9 * Charge55.totalErr N := by
  have hc : (0:ℝ) < 0.1345 := by norm_num
  have hm : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 < N from above hn).le
  have hs : (↑(1:ℕ):ℝ) * Kernel53.level N 0.1345 (radius N) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rw [Nat.cast_one, one_mul]
    exact max_le (rpow_le_rpow_of_exponent_le hm (by norm_num)) le_rfl
  have ht : |test true N 1 0.1345 (radius N) (realAP N) -
      Ideal53.price true N 1 0.1345 (radius N) (T09.X N) -
      T04.beta true N 0.1345 (radius N) * Ux17.E N 1| ≤ Charge55.totalErr N :=
    T04.test_bound hn he hc (d:=1) (by decide) (Nat.coprime_one_left _)
      (fun _ _ => Nat.coprime_one_left _) (Ux17.width_le hn hs) true (realAP N) (T09.X N)
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hm (by norm_num)
  have hj : |Ux17.E N 1| ≤ Charge55.totalErr N :=
    single_le_sum (f:=fun q => |Ux17.E N q|) (fun _ _ => abs_nonneg _) hi
  have hk := mul_le_mul (Ux06.beta_abs hn hc true (radius N)) hj (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hk
  have hr : Book52.sift N 0.1345 ≤ test true N 1 0.1345 (radius N) (realAP N) := by
    refine le_trans (le_of_eq ?_) (Test53.tests hn he hc 1 (radius N)).2
    rw [← V04.sift_mark]
    exact congrArg (sumAP N (small N 0.1345))
      (show (fun _ : ℕ => (1:ℝ)) = V04.mark N 1 (fun _ => 1) by funext p; simp [V04.mark])
  linarith only [hr, price_upper hn he, (abs_le.mp ht).2, (abs_le.mp hk).2]

theorem one_strong (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    2.761058 * H N < ((Base57.one N 3).card : ℝ) := by
  linarith only [Integrated56.ordinary_count hn he hb, isolate N, zero_upper hn he,
    BE07.explicit_error hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem one (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.5 * H N < ((Base57.one N 3).card : ℝ) := by
  linarith only [one_strong hn he hb, P13.hpos (above hn)]

end Article169.BG07
