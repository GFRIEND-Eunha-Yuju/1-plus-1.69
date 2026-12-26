import Route54.T04
import Route54.T10

/-! A uniform bound for the correction at the base modulus of the lower sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Ux04
open Finset Sift Core53 Mertens52 GoldbachBelowTwo GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N : ℕ} {P : Finset ℕ}

/-- Average divisibility over subsets chosen with independent probabilities g. -/
private theorem divisibility (hp : ∀ p ∈ P, Nat.Prime p) (g : ℕ → ℝ)
    {d : ℕ} (hd : d ∈ (modulus P).divisors) :
    gMul g d = ∑ U ∈ P.powerset, if d ∣ modulus U then
      (∏ p ∈ U, g p) * (∏ p ∈ P \ U, (1 - g p)) else 0 := by
  obtain ⟨hdv,hne⟩ := Nat.mem_divisors.mp hd
  have he : (modulus P).primeFactors = P := Nat.primeFactors_prod hp
  have hs := Nat.primeFactors_mono hdv hne
  have hsq := Nat.squarefree_prod_primeFactors (modulus P)
  rw [he] at hs hsq
  have hprod := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdv)
  have hfil : P.filter (· ∈ d.primeFactors) = d.primeFactors := by
    ext p
    exact mem_filter.trans ⟨And.right, fun h => ⟨hs h,h⟩⟩
  have hx : gMul g d = ∏ p ∈ P, (g p + if p ∈ d.primeFactors then 0 else 1 - g p) := by
    unfold gMul
    conv_lhs => rw [← hfil, prod_filter]
    refine prod_congr rfl fun p _ => ?_
    split <;> ring
  rw [hx, prod_add]
  refine sum_congr rfl fun U hU => ?_
  have hu : ∀ p ∈ U, Nat.Prime p := fun p h => hp p (mem_powerset.mp hU h)
  split
  · rename_i h
    have hsub := Nat.primeFactors_mono h (Lower170.Bridge.prodP_ne_zero hu)
    rw [show (modulus U).primeFactors = U from Nat.primeFactors_prod hu] at hsub
    exact congrArg _ (prod_congr rfl fun p h =>
      ite_eq_right (fun hm => (mem_sdiff.mp h).2 (hsub hm)))
  · rename_i h
    have hn : ¬ d.primeFactors ⊆ U := by
      intro ht
      apply h
      exact hprod ▸ prod_dvd_prod_of_subset _ _ (fun p => p) ht
    obtain ⟨p,hp',hout⟩ := not_subset.mp hn
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_sdiff.mpr ⟨hs hp',hout⟩) (ite_eq_left hp')

/-- The pointwise lower sieve inequality bounds its density by the Euler product. -/
theorem density_le {g w : ℕ → ℝ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) (hw : ∀ n, wSum P w n ≤ siftInd P n) :
    wDensity P g w ≤ eulerProd g P := by
  let prob := fun U : Finset ℕ => (∏ p ∈ U, g p) * (∏ p ∈ P \ U, (1 - g p))
  have avg : wDensity P g w = ∑ U ∈ P.powerset, prob U * wSum P w (modulus U) := by
    simp only [wSum, sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [divisibility hp g hd, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases h : d ∣ modulus U <;> simp [prob, h, mul_comm]
  rw [avg]
  refine le_trans (b := ∑ U ∈ P.powerset, prob U * siftInd P (modulus U)) ?_ ?_
  · refine sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (hw _) ?_
    exact mul_nonneg (prod_nonneg fun p h => (hg p (mem_powerset.mp hU h)).1)
      (prod_nonneg fun p h => sub_nonneg.mpr (hg p (mem_sdiff.mp h).1).2)
  · rw [sum_eq_single ∅]
    · have h1 : siftInd P (modulus ∅) = 1 := by
        exact ite_eq_left (fun p h => by simpa [modulus] using (hp p h).not_dvd_one)
      simp [h1,prob,eulerProd]
    · intro U hU hne
      obtain ⟨p,hp'⟩ := nonempty_iff_ne_empty.mpr hne
      have h0 : siftInd P (modulus U) = 0 :=
        ite_eq_right fun h => h p (mem_powerset.mp hU hp') (dvd_prod_of_mem _ hp')
      rw [h0,mul_zero]
    · exact fun h => (h (empty_mem_powerset P)).elim

/-- The lower correction is tiny throughout the range from the ordinary cutoff onward. -/
theorem beta_small (hn : threshold ≤ N) (he : Even N) {c : ℝ} (hc : ordinary ≤ c)
    (D : ℝ) : |T04.beta false N c D| ≤ 2 / 10^10000 := by
  have hf := T10.density_factor hn he hc false D
  have hv : Q11.density (small N c) ≤ 1 / 10^10000 :=
    (T10.density_le hn he hc).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 10000 ≤ 10001)))
  obtain ⟨hz, hp, hpz⟩ := S10.facts hn he (lt_of_lt_of_le (by norm_num [ordinary]) hc)
  have hpr := Sift.is_prime N c
  have hg : ∀ p ∈ small N c, 0 ≤ gShift p ∧ gShift p ≤ 1 :=
    fun p h => ⟨(hp p h).2.1, (hp p h).2.2.le⟩
  rw [T04.beta]
  simp only [Kernel53.coeff, Bool.false_eq_true, ite_false, lamPreLowerGen]
  by_cases hsq : z N c ^ 2 ≤ Kernel53.level N c D
  · rw [ite_eq_left hsq]
    have hle : z N c ≤ Kernel53.level N c D := le_max_left _ _
    have hs := primeSplit_filter hpr start
    have hu := filter_union_split (P := small N c) start
    have hw := lowerWeights_riLam_split hs hu (hz.trans_le hle)
      (fun p h => (hpz p (mem_filter.mp h).1).trans_le hle)
    have hlow := wDensity_lower_split hs hu gShift hz hsq eps_bounds.1 eps_bounds.2
      (fun p h => hpz p (mem_filter.mp h).1) hg (PreGen52.condition hpr)
    have hhigh := density_le hpr hg hw.lower
    have hmain : Q11.density (small N c) * Kernel53.factor false N c D ≤
        wDensity (small N c) gShift (riLam ((small N c).filter (· < start))
          ((small N c).filter (fun p => ¬ p < start)) (DMinus (Kernel53.level N c D))) := hlow
    rw [abs_of_nonpos (sub_nonpos.mpr hmain), neg_sub, sub_eq_add_neg]
    have hupper : eulerProd gShift (small N c) ≤ 1 / 10^10000 := hv
    refine (add_le_add (hhigh.trans hupper) ((neg_le_abs _).trans hf)).trans_eq ?_
    rw [← add_div, one_add_one_eq_two]
  · rw [ite_eq_right hsq, show wDensity (small N c) gShift 0 = 0 by simp [wDensity], sub_zero]
    exact hf.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

/-- Uniform bound for the shifted lower test at exponent 0.49. -/
theorem beta (hn : threshold ≤ N) (he : Even N) :
    |T04.beta false N shifted ((N:ℝ)^(0.49:ℝ))| ≤ 2 := by
  refine (beta_small hn he (by norm_num [ordinary,shifted] : ordinary ≤ shifted) _).trans ?_
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

end Article169.Ux04
