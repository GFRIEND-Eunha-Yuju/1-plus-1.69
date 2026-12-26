import Route54.T10
import Route54.T04
import Route53.S12

/-! Lower sieve transfer at the shifted cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Ux08
open Finset Real Sift Kernel53 Ideal53 Wider51
open GoldbachBelowTwo GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire
  GoldbachBelowTwo.Lower170.Bridge

variable {N : ℕ} {c D : ℝ}

/-- The omitted even boundary terms have nonnegative mass. -/
private theorem density_upper {Q R P : Finset ℕ} (h : PrimeSplit Q R)
    (hu : Q ∪ R = P) (hp : ∀ p ∈ P, p.Prime ∧ 0 ≤ gShift p ∧ gShift p < 1) (D : ℝ) :
    wDensity P gShift (riLam Q R (DMinus D)) ≤ eulerProd gShift P := by
  have hP := fun p h => (hp p h).1
  have hx : ∀ S ⊆ Q, ∀ T ⊆ R, DMinus D T → ∏ p ∈ S ∪ T, p < ∏ p ∈ P, p + 1 :=
    fun _ hs _ ht _ => Nat.lt_succ_of_le (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (prodP_ne_zero hP)) (prod_union_dvd hu hs ht))
  have hr (p) (hr : p ∈ R) := hp p (hu ▸ mem_union_right Q hr)
  have hq (p) (hq : p ∈ Q) := hp p (hu ▸ mem_union_left R hq)
  have ht (n : ℕ) : 0 ≤ T_sum gShift n D R := by
    unfold T_sum
    refine sum_nonneg fun s hs => ?_
    split
    · exact mul_nonneg (prod_nonneg fun p h =>
        (hr p ((mem_powersetCard.mp (mem_filter.mp hs).1).1 h)).2.1)
        (sieveV_nonneg fun p h => (hr p (mem_filter.mp h).1).2.2.le)
    · exact le_rfl
  change _ ≤ sieveV gShift P
  rw [wDensity_riLam_split hP hu, riLam_weighted_sum_mul h _ gShift hx (gMul_prod gShift),
    ri_main_term_lower_eq _ _ _ (fun p hp => (h.primeP p hp).one_le), ← hu, sieveV_union h]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sum_nonneg fun _ _ => ht _))
    (sieveV_nonneg fun p h => (hq p h).2.2.le)

attribute [local irreducible] Mertens52.start Mertens52.eps

theorem density_bounds (hn : threshold ≤ N) (he : Even N) (hc : 0 < c)
    (hs : Core53.z N c ^ 2 ≤ Kernel53.level N c D) :
    Q11.density (small N c) * Kernel53.factor false N c D ≤
      wDensity (small N c) gShift (Kernel53.coeff false N c D) ∧
    wDensity (small N c) gShift (Kernel53.coeff false N c D) ≤ Q11.density (small N c) := by
  obtain ⟨hz,hp,hpz⟩ := S10.facts hn he hc
  have h := primeSplit_filter (Sift.is_prime N c) Mertens52.start
  have hu := filter_union_split (P := small N c) Mertens52.start
  obtain ⟨he0,he1⟩ := Mertens52.eps_bounds
  simp only [Kernel53.coeff, Bool.false_eq_true, ite_false, lamPreLowerGen, ite_eq_left hs]
  exact ⟨wDensity_lower_split h hu gShift hz hs he0 he1
    (fun p e => hpz p (mem_filter.mp e).1)
    (fun p e => ⟨(hp p e).2.1, (hp p e).2.2.le⟩) (PreGen52.condition (is_prime N c)),
    density_upper h hu hp _⟩

abbrev radius (N : ℕ) := (N : ℝ) ^ (0.49 : ℝ)

private theorem level_ge (hn : threshold ≤ N) :
    Core53.z N shifted ^ 4 ≤ Kernel53.level N shifted (radius N) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  refine le_trans ?_ (le_max_right _ _)
  unfold Core53.z radius
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [shifted])

theorem factor_lower (hn : threshold ≤ N) :
    0.82 ≤ Kernel53.factor false N shifted (radius N) := by
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [shifted] : 0 < shifted)
  have hs : 4 ≤ log (Kernel53.level N shifted (radius N)) / log (Core53.z N shifted) := by
    rw [le_div_iff₀ (log_pos hz)]
    have h := log_le_log (pow_pos (zero_lt_one.trans hz) _) (level_ge hn)
    rw [log_pow, Nat.cast_ofNat] at h
    exact h
  have hf := buchstabf_monotoneOn cBuchstab_pos (show (4:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show _ ∈ Set.Ioi (0:ℝ) from lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) hs) hs
  rw [buchstabf_eq_on_2_4 _ (by norm_num) le_rfl, show (4:ℝ)-1=3 by norm_num] at hf
  have h3 : 3 * log 3 ≤ cBuchstab * log 3 :=
    mul_le_mul_of_nonneg_right three_lt_cBuchstab.le (log_nonneg (by norm_num))
  have he : 25000 * Mertens52.eps ≤ 1/10^4 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by norm_num)
      (pow_le_pow_right₀ (by norm_num) (by decide : 4 ≤ 9995))
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false]
  linarith only [he,hf,h3,log_three_gt_d9]

theorem beta_bound (hn : threshold ≤ N) (he : Even N) :
    |T04.beta false N shifted ((N:ℝ)^(0.49:ℝ))| ≤ 0.18 := by
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [shifted] : 0 < shifted)
  have hs := (pow_le_pow_right₀ hz.le (by decide : 2 ≤ 4)).trans (level_ge hn)
  obtain ⟨hl,hu⟩ := density_bounds hn he (by norm_num [shifted]) hs
  have hv : Q11.density (small N shifted) ≤ 1 := by
    change eulerProd gShift (small N shifted) ≤ 1
    unfold eulerProd
    simpa only [prod_const_one] using prod_le_prod₀ (s := small N shifted)
      (fun _ h => sub_nonneg.mpr (S10.small_gShift he h).2.2.le)
      (fun _ h => sub_le_self (1:ℝ) (S10.small_gShift he h).2.1)
  rw [T04.beta, abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith only [hu,hv,mul_le_mul_of_nonneg_left (factor_lower hn) (positive_density he shifted).le]

/-- Centering at the actual mass makes the base discrepancy identically zero. -/
theorem centered (hn : threshold ≤ N) (he : Even N) (hc : 0 < c)
    (hw : (1:ℕ) * (T04.width N c D : ℝ) ≤ (N:ℝ)^(0.4999:ℝ)) (x : Data) :
    |test false N 1 c D x - price false N 1 c D (x 1)| ≤
      ∑ q ∈ slice N, |T04.err x (x 1) q| := by
  have h := T04.test_bound hn he hc (d := 1) (by decide) (Nat.coprime_one_left _)
    (fun _ _ => Nat.coprime_one_left _) hw false x (x 1)
  rwa [show T04.err x (x 1) 1 = 0 by simp [T04.err], mul_zero, sub_zero] at h

theorem logAP_le (N d : ℕ) : Weighted.logAP N d ≤ log N * realAP N d := by
  rw [Weighted.logAP, realAP, ap, ap, mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hr, hpr⟩ := mem_filter.mp (mem_filter.mp hp).1
  split
  · rw [mul_one]
    exact log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (mem_range.mp hr).le)
  · rw [mul_zero]

theorem shifted_lower (hn : threshold ≤ N) (he : Even N)
    (hw : (1:ℕ) * (T04.width N shifted (radius N) : ℝ) ≤ (N:ℝ)^(0.4999:ℝ)) :
    price false N 1 shifted (radius N) (Weighted.logAP N 1 / log N) -
      (∑ q ∈ slice N, |T04.err (realAP N) (realAP N 1) q|) ≤ Book52.sift N shifted := by
  have hc : 0 < shifted := by norm_num [shifted]
  have hl := log_pos (by exact_mod_cast (show 1 < N from above hn) : (1:ℝ) < N)
  have h := (abs_le.mp (centered hn he hc hw (realAP N))).1
  have hle : price false N 1 shifted (radius N) (Weighted.logAP N 1 / log N) ≤
      price false N 1 shifted (radius N) (realAP N 1) := by
    simp only [price, Nat.totient_one, Nat.cast_one, div_one]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hl).mpr (logAP_le N 1))
      (mul_nonneg (positive_density he _).le ((by norm_num : (0:ℝ) ≤ 0.82).trans (factor_lower hn)))
  exact (by linarith only [h, hle] :
    _ ≤ test false N 1 shifted (radius N) (realAP N)).trans (Test53.root hn he hc _)

theorem beta_tiny (hn : threshold ≤ N) (he : Even N) :
    |T04.beta false N shifted (radius N)| ≤ 0.18 * (1 / 10^10001) := by
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [shifted] : 0 < shifted)
  have hs := (pow_le_pow_right₀ hz.le (by decide : 2 ≤ 4)).trans (level_ge hn)
  obtain ⟨hl,hu⟩ := density_bounds hn he (by norm_num [shifted]) hs
  rw [T04.beta, abs_of_nonpos (sub_nonpos.mpr hl)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (T10.density_le hn he (by norm_num [ordinary, shifted] : ordinary ≤ shifted))
    (by norm_num : (0:ℝ) ≤ 0.18))
  linarith only [hu,mul_le_mul_of_nonneg_left (factor_lower hn) (positive_density he shifted).le]

open Filter in
theorem shifted_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    price false N 1 shifted (radius N) (T04.mass N) - 1.18 * (H N / 10^99) ≤
      Book52.sift N shifted := by
  filter_upwards [T04.root_estimate, eventually_ge_atTop threshold] with N ht hn he
  have h := ht he false shifted (radius N) (Or.inr rfl) le_rfl
  have bh := mul_le_mul_of_nonneg_right (beta_bound hn he)
    (div_nonneg (P13.hpos (above hn)).le (by positivity : (0:ℝ) ≤ 10^99))
  refine le_trans ?_ (Test53.root hn he (by norm_num [shifted] : 0 < shifted) (radius N))
  change |T04.beta false N shifted (radius N)| * _ ≤ _ at bh
  linarith only [(abs_le.mp h).1,bh]

/-- Transfer a lower bound for the logarithmic test with both progressions
centered at their own unit counts. Neither correction contains beta. -/
theorem log_transfer (hn : threshold ≤ N) (he : Even N)
    (hw : (1:ℕ) * (T04.width N shifted (radius N) : ℝ) ≤ (N:ℝ)^(0.4999:ℝ)) :
    (test false N 1 shifted (radius N) (Weighted.logAP N) -
      (∑ q ∈ slice N, |T04.err (Weighted.logAP N) (Weighted.logAP N 1) q|)) / log N -
      (∑ q ∈ slice N, |T04.err (realAP N) (realAP N 1) q|) ≤ Book52.sift N shifted := by
  refine le_trans (sub_le_sub ?_ le_rfl) (shifted_lower hn he hw)
  have h := (abs_le.mp (centered hn he (by norm_num [shifted] : 0 < shifted) hw
    (Weighted.logAP N))).2
  have hL := log_pos (by exact_mod_cast (show 1 < N from above hn) : (1:ℝ) < N)
  simp only [price, Nat.totient_one, Nat.cast_one, div_one] at h ⊢
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [h]) hL.le

end Article169.Ux08
