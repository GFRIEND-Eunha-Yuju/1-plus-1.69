import A78N17

/-! A signed local model for the progression bias supported on multiples of
a squarefree conductor. Retain cancellation before taking absolute values. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Moment79
open Finset Sift Core53 Mertens52
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {P B U : Finset ℕ} {q N : ℕ} {c : ℝ}

def absent (g : ℕ → ℝ) (B : Finset ℕ) (p : ℕ) := if p ∈ B then -g p else 1-g p
def weight (P B : Finset ℕ) (g : ℕ → ℝ) (U : Finset ℕ) :=
  (∏ p ∈ U, g p) * (∏ p ∈ P \ U, absent g B p)
def response (P B : Finset ℕ) (g w : ℕ → ℝ) : ℝ :=
  ∑ q ∈ (modulus P).divisors, w q * (if B ⊆ q.primeFactors then gMul g q else 0)
def variation (P : Finset ℕ) (g w : ℕ → ℝ) : ℝ :=
  ∑ U ∈ P.powerset, weight P ∅ g U * |wSum P w (modulus U)|

theorem expand (hp : ∀ p ∈ P, Nat.Prime p) (hb : B ⊆ P)
    (h : q ∈ (modulus P).divisors) (g : ℕ → ℝ) :
    (if B ⊆ q.primeFactors then gMul g q else 0) =
    ∑ U ∈ P.powerset, if q ∣ modulus U then weight P B g U else 0 := by
  obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp h
  have hs := Nat.primeFactors_mono hd hne
  have hsq := Nat.squarefree_prod_primeFactors (modulus P)
  rw [show (modulus P).primeFactors = P from Nat.primeFactors_prod hp] at hs hsq
  have hprod := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hd)
  have hx : (if B ⊆ q.primeFactors then gMul g q else 0) =
      ∏ p ∈ P, (g p + if p ∈ q.primeFactors then 0 else absent g B p) := by
    split
    · rename_i hB
      have hfil : P.filter (· ∈ q.primeFactors) = q.primeFactors := by
        ext p
        exact mem_filter.trans ⟨And.right,fun h' ↦ ⟨hs h',h'⟩⟩
      unfold gMul
      conv_lhs => rw [← hfil, prod_filter]
      refine prod_congr rfl fun p _ ↦ ?_
      by_cases hh : p ∈ q.primeFactors
      · simp [hh]
      · have h' : p ∉ B := fun h' ↦ hh (hB h')
        simp [hh,absent,h']
    · rename_i hB
      obtain ⟨p,hp',hne'⟩ := not_subset.mp hB
      exact (prod_eq_zero (hb hp') (by simp [hne',absent,hp'])).symm
  rw [hx,prod_add]
  refine sum_congr rfl fun U hU ↦ ?_
  have hu : ∀ p ∈ U, Nat.Prime p := fun p hp' ↦ hp p (mem_powerset.mp hU hp')
  split
  · rename_i hq
    have hsub := Nat.primeFactors_mono hq (Bridge.prodP_ne_zero hu)
    rw [show (modulus U).primeFactors = U from Nat.primeFactors_prod hu] at hsub
    exact congrArg _ (prod_congr rfl fun p hh ↦
      ite_eq_right fun hm ↦ (mem_sdiff.mp hh).2 (hsub hm))
  · rename_i hq
    have hn : ¬ q.primeFactors ⊆ U := by
      intro ht
      apply hq
      exact hprod ▸ prod_dvd_prod_of_subset _ _ (fun p ↦ p) ht
    obtain ⟨p,hp',hout⟩ := not_subset.mp hn
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_sdiff.mpr ⟨hs hp',hout⟩) (ite_eq_left hp'))

theorem expectation (hp : ∀ p ∈ P, Nat.Prime p) (hb : B ⊆ P) (g w : ℕ → ℝ) :
    response P B g w = ∑ U ∈ P.powerset, weight P B g U * wSum P w (modulus U) := by
  simp only [response,wSum,sum_filter,mul_sum]
  rw [sum_comm (s:=P.powerset)]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [expand hp hb hq, mul_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  by_cases h : q ∣ modulus U <;> simp [h,mul_comm]

theorem regular (hp : ∀ p ∈ P, Nat.Prime p) (g w : ℕ → ℝ) :
    wDensity P g w = ∑ U ∈ P.powerset, weight P ∅ g U * wSum P w (modulus U) := by
  simpa [wDensity,response,modulus] using expectation hp (empty_subset P) g w

theorem free (hp : ∀ p ∈ P, Nat.Prime p) (g : ℕ → ℝ) :
    ∑ U ∈ P.powerset, weight P ∅ g U * siftInd P (modulus U) = eulerProd g P := by
  rw [sum_eq_single ∅]
  · have h1 : siftInd P (modulus ∅) = 1 :=
      ite_eq_left (fun p h ↦ by simpa [modulus] using (hp p h).not_dvd_one)
    simp [h1,weight,absent,eulerProd]
  · intro U hU hne
    obtain ⟨p,hp'⟩ := nonempty_iff_ne_empty.mpr hne
    have h0 : siftInd P (modulus U) = 0 :=
      ite_eq_right fun h ↦ h p (mem_powerset.mp hU hp') (dvd_prod_of_mem _ hp')
    rw [h0,mul_zero]
  · exact fun h ↦ (h (empty_mem_powerset P)).elim

theorem nonneg {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) (hu : U ⊆ P) :
    0 ≤ weight P ∅ g U :=
  mul_nonneg (prod_nonneg fun p h ↦ (hg p (hu h)).1)
    (prod_nonneg fun p h ↦ by simpa [absent] using sub_nonneg.mpr (hg p (mem_sdiff.mp h).1).2)

theorem bound (hp : ∀ p ∈ P, Nat.Prime p) (hb : B ⊆ P)
    {g k : ℕ → ℝ}
    (hit : ∀ p ∈ P, |gShift p| ≤ k p * g p)
    (miss : ∀ p ∈ P, |absent gShift B p| ≤ k p * (1 - g p)) (w : ℕ → ℝ) :
    |response P B gShift w| ≤ (∏ p ∈ P, k p) * variation P g w := by
  rw [expectation hp hb,variation,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U hU ↦ ?_)
  have hu := mem_powerset.mp hU
  rw [abs_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [weight,abs_mul,Finset.abs_prod,Finset.abs_prod]
  have hx := Finset.prod_le_prod₀ (s:=U) (fun _ _ ↦ abs_nonneg _) (fun p h ↦ hit p (hu h))
  have hy := Finset.prod_le_prod₀ (s:=P \ U) (fun _ _ ↦ abs_nonneg _)
    (fun p h ↦ miss p (mem_sdiff.mp h).1)
  refine (mul_le_mul hx hy (prod_nonneg fun _ _ ↦ abs_nonneg _)
    ((prod_nonneg fun _ _ ↦ abs_nonneg _).trans hx)).trans_eq ?_
  rw [prod_mul_distrib,prod_mul_distrib,← prod_sdiff hu (f:=k)]
  simp only [weight,absent,notMem_empty,ite_false]
  ring

theorem budget (hn : threshold ≤ N) (hc : 0 < c) {g : ℕ → ℝ}
    (hg : ∀ p ∈ small N c, 0 ≤ g p ∧ g p ≤ 1)
    (hm : AllLevelsMertensCond g ((small N c).filter fun p ↦ ¬p < start) (1 + 1 / 1000))
    (up : Bool) (D : ℝ) :
    variation (small N c) g (Kernel53.coeff up N c D) ≤ 29 * eulerProd g (small N c) := by
  have hp := Sift.is_prime N c
  have hs := primeSplit_filter hp start
  have hu := filter_union_split (P:=small N c) start
  have hz := (S10.z_gt_one_iff hn).mpr hc
  have hd : z N c ≤ Kernel53.level N c D := le_max_left _ _
  have hD := hz.trans_le hd
  have hv : 0 ≤ eulerProd g (small N c) :=
    prod_nonneg fun p h ↦ sub_nonneg.mpr (hg p h).2
  have hq : 1 ≤ Real.log (Kernel53.level N c D) / Real.log (z N c) :=
    (one_le_div (Real.log_pos hz)).mpr (Real.log_le_log (zero_lt_one.trans hz) hd)
  obtain ⟨hf,_,hF⟩ := T10.buchstab_bounds hq
  have hP : ∀ p ∈ (small N c).filter (fun p ↦ ¬ p < start), (p:ℝ) < z N c :=
    fun _ h ↦ S10.small_lt_z hn (mem_filter.mp h).1
  cases up
  · simp only [Kernel53.coeff,Bool.false_eq_true,ite_false,lamPreLowerGen]
    split
    · rename_i hsq
      let w := riLam ((small N c).filter (· < start))
        ((small N c).filter (fun p ↦ ¬ p < start)) (DMinus (Kernel53.level N c D))
      have hw := lowerWeights_riLam_split hs hu hD (fun p h ↦ (hP p h).trans_le hd)
      have hlow := wDensity_lower_split hs hu g hz hsq (by norm_num : (0:ℝ) < 1/1000)
        le_rfl hP hg hm
      have htot : variation (small N c) g w + wDensity (small N c) g w ≤
          2 * eulerProd g (small N c) := by
        rw [variation,regular hp,← sum_add_distrib,← free hp,mul_sum]
        refine sum_le_sum fun U hU ↦ ?_
        rw [← mul_add,mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (nonneg hg (mem_powerset.mp hU))
        have hw' : wSum (small N c) w (modulus U) ≤ siftInd (small N c) (modulus U) := hw.lower _
        have hsi : 0 ≤ siftInd (small N c) (modulus U) := by unfold siftInd;split <;> norm_num
        rcases le_total 0 (wSum (small N c) w (modulus U)) with hh|hh
        · rw [abs_of_nonneg hh];linarith only [hw']
        · rw [abs_of_nonpos hh];linarith only [hsi]
      unfold w at htot
      linarith only [htot,hlow,mul_nonneg hv hf,hv]
    · simp [variation,wSum]; linarith
  · simp only [Kernel53.coeff,ite_true,lamPreUpperGen]
    let w := riLam ((small N c).filter (· < start))
      ((small N c).filter (fun p ↦ ¬ p < start)) (DPlus (Kernel53.level N c D))
    have hw := upperWeights_riLam_split hs hu hD
    have hupp := wDensity_upper_split hs hu g hz hd (by norm_num : (0:ℝ) < 1/1000)
      le_rfl hP hg hm
    have htot : variation (small N c) g w = wDensity (small N c) g w := by
      rw [variation,regular hp]
      refine sum_congr rfl fun U _ ↦ ?_
      have hsi : 0 ≤ siftInd (small N c) (modulus U) := by unfold siftInd;split <;> norm_num
      rw [abs_of_nonneg (hsi.trans (show siftInd (small N c) (modulus U) ≤
        wSum (small N c) w (modulus U) from hw.upper _))]
    unfold w at htot
    rw [htot]
    linarith only [hupp,mul_le_mul_of_nonneg_left hF hv,hv]

#print axioms budget
end Article169.Moment79
