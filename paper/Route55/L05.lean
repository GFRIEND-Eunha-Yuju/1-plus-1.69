import Route54.U04
import Route54.U07

/-! Euler comparison for upper weights and signed base corrections. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
open scoped Classical
namespace Article169.BL05
open Finset Sift Core53 Mertens52 GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N : ℕ} {P : Finset ℕ} {c D : ℝ}

private theorem subsets (hp : ∀ p ∈ P, p.Prime) (f : ℕ → ℝ) :
    (∑ d ∈ (∏ p ∈ P, p).divisors, f d) = ∑ s ∈ P.powerset, f (modulus s) := by
  have hP : (modulus P).primeFactors = P := Nat.primeFactors_prod hp
  have hs := Nat.squarefree_prod_primeFactors (modulus P)
  rw [hP] at hs
  have hrec (d : ℕ) (hd : d ∈ (modulus P).divisors) : modulus d.primeFactors = d :=
    Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)
  refine sum_bij' (fun d _ => d.primeFactors) (fun s _ => modulus s) ?_ ?_ hrec ?_ ?_
  · intro d hd
    obtain ⟨hdv, hn⟩ := Nat.mem_divisors.mp hd
    apply mem_powerset.mpr
    rw [← hP]
    exact Nat.primeFactors_mono hdv hn
  · intro s h
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp h),
      GoldbachBelowTwo.Lower170.Bridge.prodP_ne_zero hp⟩
  · exact fun _ h => Nat.primeFactors_prod (fun p e => hp p (mem_powerset.mp h e))
  · exact fun d hd => congrArg f (hrec d hd).symm

private def signWeight (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card

private theorem sign_sum (hp : ∀ p ∈ P, p.Prime) (n : ℕ) :
    wSum P signWeight n = siftInd P n := by
  rw [wSum, sum_filter, subsets hp, siftInd, Q09.exact_sift]
  refine sum_congr rfl fun s hs => ?_
  have h : ∀ p ∈ s, p.Prime := fun p e => hp p (mem_powerset.mp hs e)
  simp only [signWeight, modulus, Nat.primeFactors_prod h, Q10.forall_dvd_iff_prod_dvd s n h,
    mul_ite, mul_one, mul_zero]

private theorem sign_density (hp : ∀ p ∈ P, p.Prime) (g : ℕ → ℝ) :
    wDensity P g signWeight = eulerProd g P := by
  rw [wDensity, subsets hp, eulerProd]
  simp only [sub_eq_add_neg]
  rw [prod_one_add]
  refine sum_congr rfl fun s hs => ?_
  have h : ∀ p ∈ s, p.Prime := fun p e => hp p (mem_powerset.mp hs e)
  rw [signWeight, gMul, modulus, Nat.primeFactors_prod h, prod_neg]

/-- Reflect upper weights about exact inclusion-exclusion, then apply the
independent Euler average for lower weights. -/
theorem density_ge {g w : ℕ → ℝ} (hp : ∀ p ∈ P, p.Prime)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) (hw : ∀ n, siftInd P n ≤ wSum P w n) :
    eulerProd g P ≤ wDensity P g w := by
  let v := fun d => 2 * signWeight d - w d
  have h (n : ℕ) : wSum P v n ≤ siftInd P n := by
    have hsum : wSum P v n = 2 * wSum P signWeight n - wSum P w n := by
      simp only [wSum, v, sum_sub_distrib, mul_sum]
    rw [hsum, sign_sum hp]
    linarith only [hw n]
  have he := Ux04.density_le hp hg h
  have hd : wDensity P g v = 2 * wDensity P g signWeight - wDensity P g w := by
    simp only [wDensity, v, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
  rw [hd, sign_density hp] at he
  linarith only [he]

/-- The upper density is between the Euler product and the upper main term. -/
theorem upper_density (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (D : ℝ) :
    Q11.density (small N c) ≤ wDensity (small N c) gShift (Kernel53.coeff true N c D) ∧
    wDensity (small N c) gShift (Kernel53.coeff true N c D) ≤
      Q11.density (small N c) * Kernel53.factor true N c D := by
  obtain ⟨hz,hp,hpz⟩ := S10.facts hn he hc
  have hpr := Sift.is_prime N c
  have hg : ∀ p ∈ small N c, 0 ≤ gShift p ∧ gShift p ≤ 1 :=
    fun p h => ⟨(hp p h).2.1, (hp p h).2.2.le⟩
  have hs := primeSplit_filter hpr start
  have hu := filter_union_split (P := small N c) start
  have hd : z N c ≤ Kernel53.level N c D := le_max_left _ _
  exact ⟨density_ge hpr hg (upperWeights_riLam_split hs hu (hz.trans_le hd)).upper,
    wDensity_upper_split hs hu gShift hz hd eps_bounds.1 eps_bounds.2
      (fun p h => hpz p (mem_filter.mp h).1) hg (PreGen52.condition hpr)⟩

/-- The upper correction is bounded by the excess of the upper factor over one. -/
theorem upper_factor (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (D : ℝ) :
    |T04.beta true N c D| ≤ (Kernel53.factor true N c D - 1) * Q11.density (small N c) := by
  obtain ⟨hl,hu⟩ := upper_density hn he hc D
  rw [T04.beta, abs_of_nonneg (sub_nonneg.mpr hu), sub_mul, one_mul,
    mul_comm (Kernel53.factor _ _ _ _)]
  exact sub_le_sub le_rfl hl

/-- The signed upper correction is nonnegative, uniformly in the requested level. -/
theorem upper_small (hn : threshold ≤ N) (he : Even N) (hc : ordinary ≤ c) (D : ℝ) :
    0 ≤ T04.beta true N c D ∧ |T04.beta true N c D| ≤ 1 / 10^10000 := by
  obtain ⟨hl,hu⟩ := upper_density hn he (lt_of_lt_of_le (by norm_num [ordinary]) hc) D
  have h := sub_nonneg.mpr hu
  refine ⟨h, ?_⟩
  rw [T04.beta, abs_of_nonneg h]
  exact (sub_le_self _ ((positive_density he c).le.trans hl)).trans
    ((le_abs_self _).trans (T10.density_factor hn he hc true D))

theorem mainUpper (hn : threshold ≤ N) (he : Even N) (D : ℝ) :
    |T04.beta true N ordinary D| ≤ 2 :=
  (upper_small hn he le_rfl D).2.trans
    ((div_le_self zero_le_one (one_le_pow₀ (by norm_num))).trans (by norm_num))

/-- The lower comparison includes the range where the lower weights vanish. -/
theorem lower_density (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (D : ℝ) :
    Q11.density (small N c) * Kernel53.factor false N c D ≤
      wDensity (small N c) gShift (Kernel53.coeff false N c D) ∧
    wDensity (small N c) gShift (Kernel53.coeff false N c D) ≤ Q11.density (small N c) := by
  obtain ⟨hz,hp,hpz⟩ := S10.facts hn he hc
  have hd : z N c ≤ Kernel53.level N c D := le_max_left _ _
  simp only [Kernel53.coeff, Bool.false_eq_true, ite_false, lamPreLowerGen]
  by_cases hsq : z N c ^ 2 ≤ Kernel53.level N c D
  · rw [ite_eq_left hsq]
    have hpr := Sift.is_prime N c
    have hg : ∀ p ∈ small N c, 0 ≤ gShift p ∧ gShift p ≤ 1 :=
      fun p h => ⟨(hp p h).2.1, (hp p h).2.2.le⟩
    have hs := primeSplit_filter hpr start
    have hu := filter_union_split (P := small N c) start
    have hw := lowerWeights_riLam_split hs hu (hz.trans_le hd)
      (fun p h => (hpz p (mem_filter.mp h).1).trans_le hd)
    exact ⟨wDensity_lower_split hs hu gShift hz hsq eps_bounds.1 eps_bounds.2
      (fun p h => hpz p (mem_filter.mp h).1) hg (PreGen52.condition hpr),
      Ux04.density_le hpr hg hw.lower⟩
  · have h₂ : Real.log (Kernel53.level N c D) / Real.log (z N c) ≤ 2 := by
      rw [div_le_iff₀ (Real.log_pos hz)]
      have h := Real.log_le_log (zero_lt_one.trans (hz.trans_le hd)) (le_of_not_ge hsq)
      rw [Real.log_pow, Nat.cast_ofNat] at h
      exact h
    have hf : Kernel53.factor false N c D ≤ 0 := by
      simp only [Kernel53.factor, Bool.false_eq_true, ite_false, buchstabf_le_two _ h₂]
      linarith only [eps_nonneg]
    rw [ite_eq_right hsq, show wDensity (small N c) gShift 0 = 0 by simp [wDensity]]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (positive_density he c).le hf,
      (positive_density he c).le⟩

/-- The direct lower correction costs at most the deficit of its own sieve factor. -/
theorem lower_factor (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (D : ℝ) :
    T04.beta false N c D ≤ 0 ∧
    |T04.beta false N c D| ≤ (1 - Kernel53.factor false N c D) * Q11.density (small N c) := by
  obtain ⟨hl, hu⟩ := lower_density hn he hc D
  have h := sub_nonpos.mpr hl
  refine ⟨h, ?_⟩
  rw [T04.beta, abs_of_nonpos h, neg_sub, sub_mul, one_mul, mul_comm (Kernel53.factor _ _ _ _)]
  exact sub_le_sub hu le_rfl

theorem direct_lower (hn : threshold ≤ N) (he : Even N) (hc : 0 < c)
    {v : ℝ} (hv : v ≤ Kernel53.factor false N c D) :
    |T04.beta false N c D| ≤ (1 - v) * Q11.density (small N c) :=
  (lower_factor hn he hc D).2.trans
    (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl hv) (positive_density he c).le)

/-- Even at the smallest levels the only extra loss is the presieve error. -/
theorem lower_uniform (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (D : ℝ) :
    |T04.beta false N c D| ≤ (1 + 1 / 10^9995) * Q11.density (small N c) := by
  have hf : -(1 / 10^9995 : ℝ) ≤ Kernel53.factor false N c D := by
    simp only [Kernel53.factor, Bool.false_eq_true, ite_false, S12.preGen_error]
    rw [← zero_sub (1 / 10^9995 : ℝ)]
    exact sub_le_sub (buchstabf_nonneg cBuchstab_pos.le _) le_rfl
  simpa only [sub_neg_eq_add] using direct_lower hn he hc hf

/-- A lower bound at one Buchstab parameter controls every larger level. -/
private theorem at_parameter (hn : threshold ≤ N) (hc : 0 < c)
    {s v : ℝ} (hs : 0 < s) (hsc : s * c ≤ 0.49) (hD : (N:ℝ)^(0.49:ℝ) ≤ D)
    (hv : v + 1 / 10^6 ≤ buchstabf cBuchstab s) : v ≤ Kernel53.factor false N c D := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz := (S10.z_gt_one_iff hn).mpr hc
  have ht : s ≤ Real.log (Kernel53.level N c D) / Real.log (z N c) := by
    rw [le_div_iff₀ (Real.log_pos hz)]
    refine le_trans ?_ (Real.log_le_log (Real.rpow_pos_of_pos hp (0.49:ℝ))
      (hD.trans (le_max_right _ _)))
    rw [z, Real.log_rpow hp, Real.log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsc (Real.log_pos hN).le
  have hm := buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (hs.trans_le ht)) ht
  have heps : 25000 * eps ≤ 1 / 10^6 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 6 ≤ 9995))
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false]
  linarith only [hv, hm, heps]

theorem lower_ordinary (hn : threshold ≤ N) (he : Even N) (hD : (N:ℝ)^(0.49:ℝ) ≤ D) :
    |T04.beta false N ordinary D| ≤ 0.006776 * Q11.density (small N ordinary) := by
  have hc : 0 < ordinary := by norm_num [ordinary]
  have h := at_parameter hn hc (s := 5.6301) (v := 0.993224) (by norm_num)
    (by norm_num [ordinary]) hD (by linarith only [Ux07.ordinary_bound])
  rw [show (0.006776:ℝ) = 1 - 0.993224 by norm_num]
  exact direct_lower hn he hc h

theorem lower_shifted (hn : threshold ≤ N) (he : Even N) (hD : (N:ℝ)^(0.49:ℝ) ≤ D) :
    |T04.beta false N shifted D| ≤ 0.008174 * Q11.density (small N shifted) := by
  have hc : 0 < shifted := by norm_num [shifted]
  have h := at_parameter hn hc (s := 14 / 3) (v := 0.991826) (by norm_num)
    (by norm_num [shifted]) hD (by linarith only [Ux07.shift_bound])
  rw [show (0.008174:ℝ) = 1 - 0.991826 by norm_num]
  exact direct_lower hn he hc h

end Article169.BL05
