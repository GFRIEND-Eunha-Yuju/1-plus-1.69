import Route54.T04
import Route54.T10

/-! The signed base coefficient and the unsigned divisor mass. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Ux06
open Finset Sift Kernel53 Core53 Mertens52 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Bridge GoldbachBelowTwo.Lower170.Decomp
  GoldbachBelowTwo.Lower170.Wire

attribute [local irreducible] Mertens52.start Mertens52.eps

variable {P Q R : Finset ℕ} {N : ℕ} {c D : ℝ}

private theorem local_bounds {p : ℕ} (hp : p.Prime) : 0 ≤ gShift p ∧ gShift p ≤ 1 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 1 ≤ (p : ℝ) - 1 := by linarith
  exact ⟨div_nonneg zero_le_one (zero_le_one.trans h1), div_le_self zero_le_one h1⟩

private theorem rests (h : ∀ p ∈ R, p.Prime) (n : ℕ) (L : ℝ) :
    0 ≤ T_sum gShift n L R := by
  unfold T_sum
  refine sum_nonneg fun S hS => ?_
  split
  · exact mul_nonneg (prod_nonneg fun p hp =>
      (local_bounds (h p ((mem_powersetCard.mp (mem_filter.mp hS).1).1 hp))).1)
      (sieveV_nonneg fun p hp => (local_bounds (h p (mem_filter.mp hp).1)).2)
  · exact le_rfl

/-- The two truncations straddle the exact density before the analytic estimates. -/
theorem density_between (h : PrimeSplit Q R) (hu : Q ∪ R = P)
    (hp : ∀ p ∈ P, p.Prime) (L : ℝ) :
    wDensity P gShift (riLam Q R (DMinus L)) ≤ Q11.density P ∧
    Q11.density P ≤ wDensity P gShift (riLam Q R (DPlus L)) := by
  have hx (S : Finset ℕ) (hs : S ⊆ Q) (T : Finset ℕ) (ht : T ⊆ R) :
      ∏ p ∈ S ∪ T, p < (∏ p ∈ P, p) + 1 :=
    Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (prodP_ne_zero hp))
      (prod_union_dvd hu hs ht))
  have hd : Q11.density P = sieveV gShift Q * sieveV gShift R := by
    rw [← sieveV_union h, hu]
    rfl
  have hq : 0 ≤ sieveV gShift Q :=
    sieveV_nonneg fun p ht => (local_bounds (h.primeQ p ht)).2
  have hr : ∀ p ∈ R, 1 ≤ p := fun p ht => (h.primeP p ht).one_le
  rw [hd, wDensity_riLam_split hp hu, wDensity_riLam_split hp hu,
    riLam_weighted_sum_mul h _ gShift (fun S hs T ht _ => hx S hs T ht) (gMul_prod _),
    riLam_weighted_sum_mul h _ gShift (fun S hs T ht _ => hx S hs T ht) (gMul_prod _),
    ri_main_term_lower_eq _ _ _ hr, ri_main_term_upper_eq _ _ _ hr]
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_self _ (sum_nonneg fun _ _ => rests h.primeP _ _)) hq,
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => rests h.primeP _ _)) hq⟩

theorem beta_density (hn : threshold ≤ N) (hc : 0 < c) (up : Bool) (D : ℝ) :
    |T04.beta up N c D| ≤ 2.9 * Q11.density (small N c) := by
  have hp := is_prime N c
  have hs := primeSplit_filter hp start
  have hu := filter_union_split (P := small N c) start
  have hz := (S10.z_gt_one_iff hn).mpr hc
  have hd : z N c ≤ level N c D := le_max_left _ _
  have hg := fun p h => local_bounds (hp p h)
  have hb := density_between hs hu hp (level N c D)
  have hm := PreGen52.condition hp
  have hv := Q11.density_nonneg _ hp
  obtain ⟨he, he'⟩ := eps_bounds
  unfold T04.beta
  cases up with
  | true =>
    have hf := mul_le_mul_of_nonneg_left (abs_le.mp (T10.factor_abs hn hc true D)).2 hv
    have hw : wDensity (small N c) gShift (coeff true N c D) ≤
        Q11.density (small N c) * Kernel53.factor true N c D :=
      wDensity_upper_split hs hu gShift hz hd he he'
        (fun _ h => S10.small_lt_z hn (mem_filter.mp h).1) hg hm
    rw [abs_of_nonneg (sub_nonneg.mpr hw)]
    have hb' : Q11.density (small N c) ≤ wDensity (small N c) gShift (coeff true N c D) := hb.2
    linarith only [hb', hf]
  | false =>
    have hf : -1 ≤ Kernel53.factor false N c D := by
      have heps : 25000 * eps ≤ 1 := by
        rw [S12.preGen_error]
        exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))
      simp only [Kernel53.factor, Bool.false_eq_true, ite_false]
      linarith only [heps, buchstabf_nonneg cBuchstab_pos.le
        (Real.log (level N c D) / Real.log (z N c))]
    have hl := mul_le_mul_of_nonneg_left hf hv
    simp only [coeff, Bool.false_eq_true, ite_false, lamPreLowerGen]
    split
    · rename_i hsq
      have hw : Q11.density (small N c) * Kernel53.factor false N c D ≤
          wDensity (small N c) gShift (riLam ((small N c).filter (· < start))
            ((small N c).filter fun p => ¬ p < start) (DMinus (level N c D))) :=
        wDensity_lower_split hs hu gShift hz hsq he he'
          (fun _ h => S10.small_lt_z hn (mem_filter.mp h).1) hg hm
      rw [abs_of_nonpos (sub_nonpos.mpr hw)]
      linarith only [hb.1, hl, hv]
    · have hlog := Real.log_pos hz
      have hsq : level N c D ≤ z N c ^ 2 := le_of_not_ge (by assumption)
      have h2 : Real.log (level N c D) / Real.log (z N c) ≤ 2 := by
        rw [div_le_iff₀ hlog]
        have h := Real.log_le_log (zero_lt_one.trans_le (hz.le.trans hd)) hsq
        rw [Real.log_pow, Nat.cast_ofNat] at h
        exact h
      have hf' : Kernel53.factor false N c D ≤ 0 := by
        simp only [Kernel53.factor, Bool.false_eq_true, ite_false, buchstabf_le_two _ h2]
        linarith only [eps_nonneg]
      simp only [wDensity, Pi.zero_apply, zero_mul, sum_const_zero, sub_zero]
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hv hf')]
      linarith only [hl, hv]

theorem beta_abs (hn : threshold ≤ N) (hc : 0 < c) (up : Bool) (D : ℝ) :
    |T04.beta up N c D| ≤ 2.9 := by
  refine (beta_density hn hc up D).trans (mul_le_of_le_one_right (by norm_num) ?_)
  exact prod_le_one₀ (fun p h => sub_nonneg.mpr (local_bounds (is_prime N c p h)).2)
    fun p h => sub_le_self _ (local_bounds (is_prime N c p h)).1

theorem beta_log (hn : threshold ≤ N) (hc : 0 < c) (up : Bool) (D : ℝ) :
    |T04.beta up N c D| ≤ 1 + (1 + Real.log N) ^ 1 := by
  rw [pow_one]
  linarith only [beta_abs hn hc up D, (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10)
    (n := 240)).trans (K15.huge hn)]

/-- The absolute local weights on all divisors are reciprocal totients. -/
theorem sum_abs_gMul_eq_phi (hp : ∀ p ∈ P, p.Prime) :
    ∑ q ∈ (modulus P).divisors, |gMul gShift q| =
      ∑ q ∈ (modulus P).divisors, 1 / (q.totient : ℝ) := by
  have hs := Nat.squarefree_prod_primeFactors (modulus P)
  rw [show (modulus P).primeFactors = P from Nat.primeFactors_prod hp] at hs
  refine sum_congr rfl fun q hq => ?_
  rw [S09.gMul_gShift (hs.squarefree_of_dvd (Nat.mem_divisors.mp hq).1),
    abs_of_nonneg (by positivity : 0 ≤ 1 / (q.totient : ℝ))]

/-- Expanding the Euler product enumerates each squarefree divisor once. -/
theorem sum_phi_eq_prod (hp : ∀ p ∈ P, p.Prime) :
    ∑ q ∈ (modulus P).divisors, 1 / (q.totient : ℝ) =
      ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) := by
  have hf : (modulus P).primeFactors = P := Nat.primeFactors_prod hp
  have hs := Nat.squarefree_prod_primeFactors (modulus P)
  rw [hf] at hs
  have he : (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) = ∏ p ∈ P, (1 + gShift p) := by
    refine prod_congr rfl fun p h => ?_
    have hn : (p : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast (hp p h).one_lt))
    rw [gShift]
    field_simp
    ring
  rw [he, prod_one_add]
  symm
  have hprime (s : Finset ℕ) (h : s ∈ P.powerset) : ∀ p ∈ s, p.Prime :=
    fun p hx => hp p (mem_powerset.mp h hx)
  have hd (s : Finset ℕ) (h : s ∈ P.powerset) : modulus s ∈ (modulus P).divisors :=
    Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp h), prodP_ne_zero hp⟩
  have hrec (s : Finset ℕ) (h : s ∈ P.powerset) : (modulus s).primeFactors = s :=
    Nat.primeFactors_prod (hprime s h)
  refine sum_bij (fun s _ => modulus s) hd ?_ ?_ ?_
  · intro s h t ht heq
    exact (hrec s h).symm.trans ((congrArg Nat.primeFactors heq).trans (hrec t ht))
  · intro q hq
    have h := (Nat.mem_divisors.mp hq).1
    refine ⟨q.primeFactors, mem_powerset.mpr ?_,
      Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd h)⟩
    intro p hped
    rw [← hf]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hped,
      dvd_trans (Nat.mem_primeFactors.mp hped).2.1 h, prodP_ne_zero hp⟩
  · intro s h
    exact (gMul_prod gShift s (hprime s h)).symm.trans
      (S09.gMul_gShift (hs.squarefree_of_dvd (Nat.mem_divisors.mp (hd s h)).1))

theorem sum_abs_gMul (hp : ∀ p ∈ P, p.Prime) :
    ∑ q ∈ (modulus P).divisors, |gMul gShift q| =
      ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) :=
  (sum_abs_gMul_eq_phi hp).trans (sum_phi_eq_prod hp)

end Article169.Ux06
