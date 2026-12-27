import A86N09

/-! Amplify one local probability at a prime of the conductor.  On that
coordinate the absolute signed measure is g on BOTH events, so the entire
signed average is dominated by a much smaller multiple of a positive Rosser
average. Only one Euler factor changes in the Mertens condition. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.B86N09
open Finset Real A86N09
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open Decomp (gShift)
open Sift (modulus)
open private Article169.Ux04.divisibility from Route54.U04
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N k p d : ℕ} {T U S : Finset ℕ}

def K : ℝ := 10^100
def amp (k p : ℕ) : ℝ := if k = p then K else 1
def raised (k p : ℕ) := amp k p * gShift p
def measure (N k : ℕ) (U : Finset ℕ) :=
  (∏ p ∈ U, raised k p) * ∏ p ∈ cutPrimes N \ U, (1 - raised k p)

private theorem start_large : 10^110 ≤ Mertens52.start := by
  unfold Mertens52.start
  have h (j : ℕ) (hj : 110 ≤ j) : 10^110 ≤ E 1 j := by
    rw [E_one]
    exact Nat.pow_le_pow_right (by decide) hj
  exact (h 10000 (by decide)).trans ((P20.steps 10000 (by decide)).monotone (by decide : 1 ≤ 2))

private theorem tiny (hk : Mertens52.start ≤ k) :
    K * gShift k ≤ 1 / 10^8 := by
  have h : (10:ℝ)^110 ≤ k := by exact_mod_cast start_large.trans hk
  rw [K,gShift,← mul_div_assoc,div_le_iff₀ (by linarith only [h] : 0 < (k:ℝ)-1)]
  linarith only [h]

private theorem local_half (he : Even N) (hp : p ∈ cutPrimes N) :
    0 ≤ gShift p ∧ gShift p ≤ 1/2 := by
  have hne : 2 ≠ p := fun h ↦ (mem_filter.mp hp).2.2 (h ▸ even_iff_two_dvd.mp he)
  have h3 : (3:ℝ) ≤ p := by
    exact_mod_cast (show 3 ≤ p from (Sift.is_prime N _ _ hp).two_le.lt_of_ne hne)
  exact ⟨(S10.small_gShift he hp).2.1,one_div_le_one_div_of_le (by norm_num)
    (by linarith only [h3])⟩

theorem raised_bounds (he : Even N) (hk : Mertens52.start ≤ k) (hp : p ∈ cutPrimes N) :
    0 ≤ gShift p ∧ gShift p ≤ raised k p ∧ raised k p ≤ 1/2 := by
  obtain ⟨h0,h1⟩ := local_half he hp
  refine ⟨h0,le_mul_of_one_le_left h0 ?_,?_⟩
  · unfold amp; split <;> norm_num [K]
  by_cases h : k = p
  · subst p
    rw [raised,amp,ite_eq_left rfl]
    exact (tiny hk).trans (by norm_num)
  simpa [raised,amp,h] using h1

theorem local_absent (he : Even N) (hk : Mertens52.start ≤ k) (ht : k ∈ T)
    (hp : p ∈ cutPrimes N) :
    amp k p * |absent T p| ≤ 1 - raised k p := by
  obtain ⟨h0,h1⟩ := local_half he hp
  by_cases h : k = p
  · subst p
    rw [absent,ite_eq_left ht,abs_neg,abs_of_nonneg h0,raised,amp,ite_eq_left rfl]
    linarith only [tiny hk]
  rw [raised,amp,ite_eq_right h,one_mul,one_mul,absent]
  split
  · rw [abs_neg,abs_of_nonneg h0]; linarith only [h1]
  · rw [abs_of_nonneg (by linarith only [h1] : 0 ≤ 1 - gShift p)]

theorem amplify (he : Even N) (hk : Mertens52.start ≤ k) (hP : k ∈ cutPrimes N)
    (ht : k ∈ T) (hU : U ∈ (cutPrimes N).powerset) :
    K * |prob N T U| ≤ measure N k U := by
  have hsub := mem_powerset.mp hU
  have hK : (∏ p ∈ U, amp k p) * (∏ p ∈ cutPrimes N \ U, amp k p) = K := by
    rw [mul_comm,prod_sdiff hsub]
    simp [amp,prod_ite_eq,hP]
  have hg : 0 ≤ ∏ p ∈ U, gShift p :=
    prod_nonneg fun p hp ↦ (local_half he (hsub hp)).1
  have hb : 0 ≤ ∏ p ∈ U, raised k p := prod_nonneg fun p hp ↦ by
    obtain ⟨h0,hle,_⟩ := raised_bounds he hk (hsub hp)
    exact h0.trans hle
  rw [prob,abs_mul,abs_of_nonneg hg,← hK,mul_mul_mul_comm,
    ← prod_mul_distrib,abs_prod,← prod_mul_distrib,measure]
  apply mul_le_mul_of_nonneg_left _ hb
  apply prod_le_prod₀
  · intro p hp
    apply mul_nonneg _ (abs_nonneg _)
    unfold amp; split <;> norm_num [K]
  exact fun p hp ↦ local_absent he hk ht (mem_sdiff.mp hp).1

theorem raised_avg (N k : ℕ) :
    wDensity (cutPrimes N) (raised k) (weight N) =
      ∑ U ∈ (cutPrimes N).powerset, measure N k U * payoff N U := by
  have hp : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
  simp only [payoff,wSum,sum_filter,mul_sum]
  rw [sum_comm,wDensity]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [Article169.Ux04.divisibility hp (raised k) hd,mul_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  by_cases h : d ∣ modulus U <;> simp [measure,h,mul_comm]

theorem amplified_response (hn : threshold ≤ N) (he : Even N)
    (hd : d ∈ factors N) (hp : k ∈ d.primeFactors) (hk : Mertens52.start ≤ k) :
    K * |response N d| ≤ wDensity (cutPrimes N) (raised k) (weight N) := by
  have hP : k ∈ cutPrimes N := by
    obtain ⟨hdv,hne⟩ := Nat.mem_divisors.mp hd
    have hsub := Nat.primeFactors_mono hdv hne
    rw [show (modulus (cutPrimes N)).primeFactors = cutPrimes N from
      Nat.primeFactors_prod (Sift.is_prime N _)] at hsub
    exact hsub hp
  rw [response_avg hn hd,raised_avg]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num [K] : 0 ≤ K)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun U hU ↦ ?_
  rw [abs_mul,abs_of_nonneg (payoff_nonneg hn U),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (amplify he hk hP hp hU) (payoff_nonneg hn U)

theorem euler_compare (he : Even N) (hk : Mertens52.start ≤ k)
    (hs : S ⊆ cutPrimes N) :
    0 ≤ sieveV (raised k) S ∧ sieveV (raised k) S ≤ sieveV gShift S ∧
      sieveV gShift S ≤ 1.0001 * sieveV (raised k) S := by
  have h0 : ∀ p ∈ S, 0 ≤ 1 - raised k p := by
    intro p hp
    linarith only [(raised_bounds he hk (hs hp)).2.2]
  have hpos : 0 ≤ sieveV (raised k) S := prod_nonneg h0
  refine ⟨hpos,prod_le_prod₀ h0 (fun p hp ↦
    sub_le_sub_left (raised_bounds he hk (hs hp)).2.1 _),?_⟩
  have heq : ∀ p ∈ S, p ≠ k → 1 - gShift p = 1 - raised k p := by
    intro p _ h
    simp [raised,amp,Ne.symm h]
  by_cases hm : k ∈ S
  · unfold sieveV
    rw [← mul_prod_erase _ _ hm,← mul_prod_erase S (fun p ↦ 1 - raised k p) hm,
      prod_congr (s₂ := S.erase k) (f := fun p ↦ 1 - gShift p) rfl
        (fun p hp ↦ heq p (mem_erase.mp hp).2 (mem_erase.mp hp).1),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun p hp ↦ h0 p (mem_erase.mp hp).2)
    rw [raised,amp,ite_eq_left rfl]
    linarith only [tiny hk,(local_half he (hs hm)).1]
  have eq : sieveV gShift S = sieveV (raised k) S :=
    prod_congr rfl fun p hp ↦ heq p hp (fun e ↦ hm (e ▸ hp))
  rw [eq]
  exact le_mul_of_one_le_left hpos (by norm_num)

private theorem eps_le : Mertens52.eps ≤ 0.0001 := by
  have hu : (10:ℝ)^5 ≤ 10^10000 := pow_le_pow_right₀ (by norm_num) (by decide)
  unfold Mertens52.eps
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu).trans (by norm_num)

theorem mertens (he : Even N) (hk : Mertens52.start ≤ k) :
    AllLevelsMertensCond (raised k)
      ((cutPrimes N).filter (fun p ↦ ¬p < Mertens52.start)) (1 + 1/1000) := by
  intro w y hw hy
  let P := (cutPrimes N).filter fun p ↦ ¬p < Mertens52.start
  let S := fun t : ℝ ↦ P.filter fun p : ℕ ↦ (p:ℝ) < t
  have hs (t : ℝ) : S t ⊆ cutPrimes N := (filter_subset _ _).trans (filter_subset _ _)
  have hP : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
  have h := PreGen52.condition hP hw hy
  have hl := div_nonneg (log_pos (hw.trans_le hy)).le (log_pos hw).le
  have hc := euler_compare he hk (hs y)
  refine (euler_compare he hk (hs w)).2.1.trans (h.trans ?_)
  refine (mul_le_mul_of_nonneg_left hc.2.2
    (mul_nonneg (add_nonneg zero_le_one Mertens52.eps_nonneg) hl)).trans ?_
  have ht := mul_le_mul_of_nonneg_right eps_le (mul_nonneg hl hc.1)
  change (1+Mertens52.eps) * (log y/log w) * (1.0001 * sieveV (raised k) (S y)) ≤
    (1+1/1000) * (log y/log w) * sieveV (raised k) (S y)
  linarith only [ht,mul_nonneg hl hc.1]

theorem raised_density (hn : threshold ≤ N) (he : Even N) (hk : Mertens52.start ≤ k) :
    wDensity (cutPrimes N) (raised k) (weight N) ≤ 177 * CN N / log N := by
  have hp : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hp
  have hP : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166633)
  have hd : Core53.z N 0.166633 ≤ Kernel53.level N 0.166633 (radius N) := le_max_left _ _
  have hg : ∀ p ∈ cutPrimes N, 0 ≤ raised k p ∧ raised k p ≤ 1 := by
    intro p h
    obtain ⟨h0,hh,hu⟩ := raised_bounds he hk h
    exact ⟨h0.trans hh,hu.trans (by norm_num)⟩
  refine (wDensity_upper_split (primeSplit_filter hP Mertens52.start)
    (filter_union_split Mertens52.start) (raised k) hz hd (by norm_num : (0:ℝ) < 1/1000)
    le_rfl (fun p h ↦ S10.small_lt_z hn (mem_filter.mp h).1) hg (mertens he hk)).trans ?_
  have hs : log (Kernel53.level N 0.166633 (radius N)) / log (Core53.z N 0.166633) = 3 := by
    rw [level_eq hn,radius,Core53.z,log_rpow (zero_lt_one.trans hp),
      log_rpow (zero_lt_one.trans hp),mul_div_mul_right _ _ hl.ne']
    norm_num
  rw [hs,buchstabF_on_zero_three _ (by norm_num) (by norm_num)]
  have hu : cBuchstab / 3 + 25000 * (1/1000) ≤ 26.19 := by linarith only [BP15.constant_upper]
  have hv := euler_compare he hk (Subset.refl (cutPrimes N))
  have hb := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.166633) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hu hv.1).trans ?_
  refine (mul_le_mul_of_nonneg_right (hv.2.1.trans hb) (by norm_num : (0:ℝ) ≤ 26.19)).trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith only [Sector.cn N]

private theorem scale_pos (hn : threshold ≤ N) : 0 < CN N / log N :=
  div_pos (lt_trans (by norm_num) (Sector.cn N))
    (log_pos (by exact_mod_cast (show 1 < N from above hn)))

/-- A single unpresieved factor suffices, independently of how many other
primes divide the conductor. -/
theorem response_nonpre (hn : threshold ≤ N) (he : Even N) (h : ¬pre d) :
    |response N d| ≤ (177 / 10^100) * (CN N / log N) := by
  by_cases hd : d ∈ factors N
  · unfold pre at h
    push Not at h
    obtain ⟨k,hp,hk⟩ := h
    have hb := (amplified_response hn he hd hp hk).trans (raised_density hn he hk)
    rw [K,mul_div_assoc] at hb
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_comm]
    exact hb
  rw [response_zero hd,abs_zero]
  exact mul_nonneg (by norm_num) (scale_pos hn).le

/-- On the presieved branch the exact Euler factor is retained; on the
other branch the amplification removes the former linear sieve excess. -/
theorem response_of_ratio (hn : threshold ≤ N) (he : Even N) {c : ℝ}
    (hc : 177 / 10^100 ≤ 8.001617521 * c)
    (hr : d ∈ factors N → |ratio d.primeFactors| ≤ c) :
    |response N d| ≤ 8.001617521 * c * (CN N / log N) := by
  have hu := mul_le_mul_of_nonneg_right hc (scale_pos hn).le
  by_cases hp : pre d
  · by_cases hd : d ∈ factors N
    · rw [response_exact hn he hd hp,abs_mul,abs_of_pos (mass_pos hn he)]
      have hm := mass_bound hn he
      rw [mul_div_assoc] at hm
      rw [mul_right_comm]
      exact mul_le_mul hm (hr hd) (abs_nonneg _) ((mass_pos hn he).le.trans hm)
    rw [response_zero hd,abs_zero]
    exact le_trans (mul_nonneg (by norm_num) (scale_pos hn).le) hu
  exact (response_nonpre hn he hp).trans hu

theorem response_bound (hn : threshold ≤ N) (he : Even N) (hd : 10^20 ≤ d) :
    |response N d| ≤ 0.000000001601 * CN N / log N := by
  have h := response_of_ratio hn he (c:=2 / 10^10) (by norm_num)
    (fun hf ↦ ratio_large he hf hd)
  rw [mul_div_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (scale_pos hn).le)

theorem exception_cost (hn : threshold ≤ N) (he : Even N) (x : A80N05.Pair)
    (hd : 10^20 ≤ x.1) :
    |response N x.1 * Product85.proj N x| ≤ 0.000000001231 * H N := by
  rw [abs_mul]
  have h := response_bound hn he hd
  refine (mul_le_mul h (projection_bound N x) (abs_nonneg _) ((abs_nonneg _).trans h)).trans ?_
  have hp := principal hn
  rw [mul_div_assoc] at hp ⊢
  linarith only [hp,P13.hpos (above hn)]

/-! A uniform small-conductor form, with only divisors of 15 or 21
excluded. Those conductors include the prime 3 where the absolute local
ratio is exactly one. -/
private theorem factor_info (hd : d ∈ factors N) :
    d.primeFactors ⊆ cutPrimes N ∧ modulus d.primeFactors = d := by
  obtain ⟨hdv,hne⟩ := Nat.mem_divisors.mp hd
  have hsub := Nat.primeFactors_mono hdv hne
  have hs := Nat.squarefree_prod_primeFactors (modulus (cutPrimes N))
  rw [show (modulus (cutPrimes N)).primeFactors = cutPrimes N from
      Nat.primeFactors_prod (Sift.is_prime N _)] at hsub hs
  exact ⟨hsub,Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hdv)⟩

theorem ratio_sub (he : Even N) (ht : T ⊆ cutPrimes N) (hs : S ⊆ T) :
    |ratio T| ≤ |ratio S| := by
  have heq : ratio (T \ S) * ratio S = ratio T := prod_sdiff hs
  rw [← heq,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (ratio_le he ((sdiff_subset : T \ S ⊆ T).trans ht))

private theorem divides_small (hd : d ∈ factors N) (hs : d.primeFactors ⊆ S) :
    d ∣ modulus S := by
  rw [← (factor_info hd).2]
  exact prod_dvd_prod_of_subset _ _ _ hs

theorem ratio_ninth (he : Even N) (hd : d ∈ factors N)
    (h15 : ¬d ∣ 15) (h21 : ¬d ∣ 21) : |ratio d.primeFactors| ≤ 1/9 := by
  have hs := (factor_info hd).1
  by_cases hbig : ∃ p ∈ d.primeFactors, 11 ≤ p
  · obtain ⟨p,hp,hbig⟩ := hbig
    refine (ratio_sub he hs (singleton_subset_iff.mpr hp)).trans ?_
    have hp' : (11:ℝ) ≤ p := by exact_mod_cast hbig
    rw [ratio,prod_singleton,abs_div,abs_neg,abs_one,abs_of_pos
      (by linarith only [hp'] : 0 < (p:ℝ)-2)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hp'])
  have ht (p : ℕ) (hp : p ∈ d.primeFactors) : p = 3 ∨ p = 5 ∨ p = 7 := by
    have hlt : p < 11 := lt_of_not_ge fun h ↦ hbig ⟨p,hp,h⟩
    have hpr := Sift.is_prime N _ p (hs hp)
    have h2 : p ≠ 2 := fun h ↦ (mem_filter.mp (hs hp)).2.2 (h ▸ even_iff_two_dvd.mp he)
    revert hpr h2
    interval_cases p <;> decide
  have h5 : 5 ∈ d.primeFactors := by
    by_contra h
    apply h21
    have e : (21:ℕ) = modulus {3,7} := by norm_num [modulus]
    rw [e]
    apply divides_small hd
    intro p hp
    have := ht p hp
    simp only [mem_insert,mem_singleton]
    exact this.imp_right fun h' ↦ h'.resolve_left fun e ↦ h (e ▸ hp)
  have h7 : 7 ∈ d.primeFactors := by
    by_contra h
    apply h15
    have e : (15:ℕ) = modulus {3,5} := by norm_num [modulus]
    rw [e]
    apply divides_small hd
    intro p hp
    have := ht p hp
    simp only [mem_insert,mem_singleton]
    exact this.imp_right fun h' ↦ h'.resolve_right fun e ↦ h (e ▸ hp)
  have h57 : ({5,7}:Finset ℕ) ⊆ d.primeFactors := insert_subset h5 (singleton_subset_iff.mpr h7)
  refine (ratio_sub he hs h57).trans ?_
  norm_num [ratio]

theorem response_ninth (hn : threshold ≤ N) (he : Even N)
    (h15 : ¬d ∣ 15) (h21 : ¬d ∣ 21) :
    |response N d| ≤ 0.889068614 * CN N / log N := by
  have h := response_of_ratio hn he (d:=d) (c:=1/9) (by norm_num)
    (fun hf ↦ ratio_ninth he hf h15 h21)
  rw [mul_div_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (scale_pos hn).le)

theorem response_22 (hn : threshold ≤ N) (he : Even N) (hd : 22 ≤ d) :
    |response N d| ≤ 0.889068614 * CN N / log N := by
  refine response_ninth hn he (fun h ↦ ?_) (fun h ↦ ?_)
  · have := Nat.le_of_dvd (by decide : 0 < 15) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 21) h
    omega

#print axioms raised_density
#print axioms response_bound
#print axioms response_ninth
#print axioms response_22
#print axioms exception_cost
end Article169.B86N09
