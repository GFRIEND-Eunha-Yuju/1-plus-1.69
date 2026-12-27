import Close85
import Article169.X06
import Route57.G13
import Route59.P15
import Route54.T05
import Route54.T06
import Route57.G06

/-! Rosser upper weights at s = 3 for the Product85 residue problem.
The presieve and the Rosser level together fit inside capN. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A86N09
open Finset Real Product85 Wider51
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N q : ℕ} {x : ℕ × ℕ}

def cutPrimes (N : ℕ) := Sift.small N 0.166633
def z (N : ℕ) := ⌊Core53.z N 0.166633⌋₊
def radius (N : ℕ) : ℝ := (N:ℝ) ^ (0.499899:ℝ)
def weight (N : ℕ) := Kernel53.coeff true N 0.166633 (radius N)
def factors (N : ℕ) := (Sift.modulus (cutPrimes N)).divisors

private theorem large (hn : threshold ≤ N) : (1:ℝ) < N := by
  exact_mod_cast (show 1 < N from above hn)

theorem level_eq (hn : threshold ≤ N) :
    Kernel53.level N 0.166633 (radius N) = radius N :=
  max_eq_right (rpow_le_rpow_of_exponent_le (large hn).le
    (by norm_num : (0.166633:ℝ) ≤ 0.499899))

theorem unit (N q : ℕ) : |weight N q| ≤ 1 := T05.coeff_abs _ _ _ _ _

theorem support (hn : threshold ≤ N) (hw : weight N q ≠ 0) :
    q ∈ moduli N ∧ Squarefree q ∧ q.primeFactors ⊆ cutPrimes N ∧
      (q:ℝ) < (N:ℝ)^(0.4999:ℝ) := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  obtain ⟨hm,hs,hq,hc⟩ := T05.coeff_support hw
  have hd := Nat.mem_divisors.mp hm
  have hsub : q.primeFactors ⊆ cutPrimes N := by
    have ht := Nat.primeFactors_mono hd.1 hd.2
    rw [show (Sift.modulus (Sift.small N 0.166633)).primeFactors = Sift.small N 0.166633 from
      Nat.primeFactors_prod (Sift.is_prime N 0.166633)] at ht
    exact ht
  have hlim : (q:ℝ) < (N:ℝ)^(0.4999:ℝ) := by
    have hw' := T05.coeff_level hn (by norm_num : (0:ℝ) < 0.166633) hw
    change (q:ℝ) < T17.pre N 0.166633 * Kernel53.level N 0.166633 (radius N) at hw'
    rw [level_eq hn,radius] at hw'
    refine hw'.trans_le ((mul_le_mul_of_nonneg_right
      (T17.pre_le hn 0.166633) (by positivity)).trans_eq ?_)
    rw [← rpow_add hp]
    norm_num
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,Nat.le_floor hlim.le⟩,hc⟩,?_⟩,
    hs,hsub,hlim⟩
  apply smooth_of_factors
  intro d hd hdq
  have hd' := hsub (Nat.mem_primeFactors.mpr ⟨hd,hdq,hq.ne'⟩)
  have h := (div_lt_iff₀ hl).mp (mem_filter.mp hd').2.1
  linarith only [h,hl]

theorem transfer (hn : threshold ≤ N) (f : ℕ → ℝ) (hz : ∀ q, weight N q = 0 → f q = 0) :
    ∑ q ∈ moduli N, f q = ∑ q ∈ factors N, f q := by
  let s := (factors N).filter fun q ↦ weight N q ≠ 0
  have hl : s ⊆ moduli N := fun q h ↦ (support hn (mem_filter.mp h).2).1
  have hr : s ⊆ factors N := filter_subset _ _
  have ht : ∀ q, q ∉ s → f q = 0 := fun q h ↦ hz q (by
    by_contra hw
    exact h (mem_filter.mpr ⟨(T05.coeff_support hw).1,hw⟩))
  exact (sum_subset hl (fun q _ ↦ ht q)).symm.trans (sum_subset hr (fun q _ ↦ ht q))

theorem payment_eq (hn : threshold ≤ N) (hx : x ∈ region N) :
    payment N (weight N) x = wSum (cutPrimes N) (weight N) (N - x.1*x.2) := by
  unfold payment
  rw [transfer hn _ (fun q h ↦ by simp [h]),wSum,sum_filter]
  refine sum_congr rfl fun q _ ↦ ?_
  have he : (N : ZMod q) = (↑(x.1*x.2:ℕ) : ZMod q) ↔ q ∣ N - x.1*x.2 := by
    rw [ZMod.natCast_eq_natCast_iff,Q10.dvd_sub_iff_modEq (mem_filter.mp hx).2]
    exact ⟨fun h ↦ h.symm,fun h ↦ h.symm⟩
  simp only [he]

theorem dominates (hn : threshold ≤ N) (hx : x ∈ region N) :
    siftInd (cutPrimes N) (N - x.1*x.2) ≤ payment N (weight N) x := by
  rw [payment_eq hn hx]
  have hD : 1 < Kernel53.level N 0.166633 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166633)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.166633) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper _

theorem prime_eq (hn : threshold ≤ N) (hx : x ∈ survivors N)
    (hz : z N < N - x.1*x.2) : payment N (weight N) x = 1 := by
  obtain ⟨hr,hp⟩ := mem_filter.mp hx
  have h1 : weight N 1 = 1 := T06.coeff_upper_one _ _ _
  have hm := (support hn (q:=1) (by rw [h1]; norm_num)).1
  unfold payment
  rw [sum_eq_single_of_mem 1 hm,ite_eq_left (Subsingleton.elim _ _),h1]
  intro q hq hne
  split
  · rename_i he
    rw [ZMod.natCast_eq_natCast_iff] at he
    have hd := (Q10.dvd_sub_iff_modEq (mem_filter.mp hr).2).mpr he.symm
    have eq := (Nat.dvd_prime hp).mp hd
    have heq := eq.resolve_left hne
    subst q
    by_contra hw
    have hs := (support hn hw).2.2.1
    have hmem := hs (Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩)
    exact hz.not_ge (Nat.le_floor (S10.small_lt_z hn hmem).le)
  · rfl

theorem upper (hn : threshold ≤ N) : Product85.Upper N (z N) (weight N) where
  unit q _ := unit N q
  nn _ hx := le_trans (by unfold siftInd; split <;> norm_num) (dominates hn hx)
  prime _ hx hz := (prime_eq hn hx hz).ge

def mass (N : ℕ) := ∑ q ∈ moduli N, weight N q / (q.totient:ℝ)

theorem mass_eq (hn : threshold ≤ N) :
    mass N = wDensity (cutPrimes N) Decomp.gShift (weight N) := by
  unfold mass
  rw [transfer hn _ (fun q h ↦ by rw [h,zero_div]),wDensity]
  refine sum_congr rfl fun q hq ↦ ?_
  by_cases hw : weight N q = 0
  · rw [hw,zero_div,zero_mul]
  rw [S09.gMul_gShift (support hn hw).2.1,one_div,div_eq_mul_inv]

theorem factor_le (hn : threshold ≤ N) :
    Kernel53.factor true N 0.166633 (radius N) ≤ 3.562145200001 / 3 := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  have hs : log (Kernel53.level N 0.166633 (radius N)) / log (Core53.z N 0.166633) = 3 := by
    rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp, mul_div_mul_right _ _ hl.ne']
    norm_num
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num), S12.preGen_error]
  have heps := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^14)
    (pow_le_pow_right₀ (by norm_num) (by decide : 14 ≤ 9995))
  exact (add_le_add (div_le_div_of_nonneg_right BP15.constant_upper (by norm_num)) heps).trans
    (by norm_num)

theorem mass_bound (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 8.001617521 * CN N / log N := by
  rw [mass_eq hn]
  have hl := log_pos (large hn)
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.166633) (by norm_num))
  refine (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.166633) (radius N)).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (factor_le hn) (Sift.positive_density he _).le).trans
    ((mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 3.562145200001 / 3)).trans ?_)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith only [Sector.cn N]

def bias (N : ℕ) := ∑ q ∈ moduli N, weight N q / (q.totient:ℝ) * Product85.small N q

theorem main_eq (N : ℕ) :
    mainCost N (weight N) = (region N).card * mass N + bias N := by
  rw [mainCost,mass,bias,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  unfold model
  ring

theorem cost_bound (hn : threshold ≤ N) (he : Even N) :
    mainCost N (weight N) ≤ (region N).card * (8.001617521 * CN N / log N) + bias N := by
  rw [main_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (mass_bound hn he) (Nat.cast_nonneg _)) le_rfl

theorem off_bound (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ (z N:ℝ) + 1 +
      ((region N).card * (8.001617521 * CN N / log N) + bias N +
        (N:ℝ)/(10^25 * log N ^ 4)) / 2 := by
  refine (Product85.sieve hn he (upper hn)).trans ?_
  unfold price
  linarith only [cost_bound hn he]

/-! Group the signed small-conductor term *before* taking absolute values.
For a squarefree conductor d with prime set T the multiplier is the signed
Euler average below. Replacing an absent-prime probability 1-g by -g
annihilates the moduli not divisible by that prime. -/
open Decomp (gShift)
open Sift (modulus)
variable {T U : Finset ℕ} {d p : ℕ}

def response (N d : ℕ) :=
  ∑ q ∈ moduli N, if d ∣ q then weight N q / (q.totient:ℝ) else 0

def absent (T : Finset ℕ) (p : ℕ) := if p ∈ T then -gShift p else 1 - gShift p
def prob (N : ℕ) (T U : Finset ℕ) :=
  (∏ p ∈ U, gShift p) * ∏ p ∈ cutPrimes N \ U, absent T p
def payoff (N : ℕ) (U : Finset ℕ) := wSum (cutPrimes N) (weight N) (modulus U)
def ratio (T : Finset ℕ) := ∏ p ∈ T, (-1:ℝ) / ((p:ℝ)-2)

theorem response_zero (hd : d ∉ factors N) : response N d = 0 := by
  apply sum_eq_zero
  intro q hq
  by_cases hw : weight N q = 0
  · simp [hw]
  refine ite_eq_right fun h ↦ hd ?_
  have hm := Nat.mem_divisors.mp (T05.coeff_support hw).1
  exact Nat.mem_divisors.mpr ⟨dvd_trans h hm.1,hm.2⟩

private theorem factor_sub (hq : q ∈ factors N) : q.primeFactors ⊆ cutPrimes N := by
  obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hq
  have h := Nat.primeFactors_mono hd hne
  rw [show (modulus (cutPrimes N)).primeFactors = cutPrimes N from
    Nat.primeFactors_prod (Sift.is_prime N _)] at h
  exact h

private theorem recover (hq : q ∈ factors N) : modulus q.primeFactors = q := by
  have hs := Nat.squarefree_prod_primeFactors (modulus (cutPrimes N))
  rw [show (modulus (cutPrimes N)).primeFactors = cutPrimes N from
    Nat.primeFactors_prod (Sift.is_prime N _)] at hs
  exact Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd (Nat.mem_divisors.mp hq).1)

/-- A signed version of the independent divisibility average. -/
theorem signed_divisibility (hd : d ∈ factors N) (hq : q ∈ factors N) :
    (if d ∣ q then gMul gShift q else 0) =
    ∑ U ∈ (cutPrimes N).powerset, if q ∣ modulus U then prob N d.primeFactors U else 0 := by
  have hs := factor_sub hq
  have hfil : (cutPrimes N).filter (· ∈ q.primeFactors) = q.primeFactors :=
    by ext p; exact mem_filter.trans ⟨And.right,fun h ↦ ⟨hs h,h⟩⟩
  have hx : (if d ∣ q then gMul gShift q else 0) =
      ∏ p ∈ cutPrimes N, (gShift p + if p ∈ q.primeFactors then 0 else absent d.primeFactors p) := by
    by_cases h : d ∣ q
    · rw [ite_eq_left h,gMul]
      have hsub := Nat.primeFactors_mono h (Nat.pos_of_mem_divisors hq).ne'
      conv_lhs => rw [← hfil,prod_filter]
      refine prod_congr rfl fun p _ ↦ ?_
      by_cases hm : p ∈ q.primeFactors
      · simp [hm]
      simp [hm,absent,show p ∉ d.primeFactors from fun hp ↦ hm (hsub hp)]
    have hn : ¬d.primeFactors ⊆ q.primeFactors := by
      intro hsub
      have hv := prod_dvd_prod_of_subset _ _ (fun p : ℕ ↦ p) hsub
      change modulus d.primeFactors ∣ modulus q.primeFactors at hv
      rw [recover hd,recover hq] at hv
      exact h hv
    obtain ⟨p,hp,ho⟩ := not_subset.mp hn
    rw [ite_eq_right h]
    exact (prod_eq_zero (factor_sub hd hp) (by simp [ho,absent,hp])).symm
  rw [hx,prod_add]
  refine sum_congr rfl fun U hU ↦ ?_
  have hu : ∀ p ∈ U, p.Prime := fun p hp ↦ Sift.is_prime N _ p (mem_powerset.mp hU hp)
  split
  · rename_i h
    have hsub := Nat.primeFactors_mono h (Bridge.prodP_ne_zero hu)
    rw [show (modulus U).primeFactors = U from Nat.primeFactors_prod hu] at hsub
    exact congrArg _ (prod_congr rfl fun p hp ↦ ite_eq_right
      (fun hm ↦ (mem_sdiff.mp hp).2 (hsub hm)))
  · rename_i h
    have hn : ¬q.primeFactors ⊆ U := by
      intro ht
      exact h ((recover hq) ▸ prod_dvd_prod_of_subset _ _ (fun p ↦ p) ht)
    obtain ⟨p,hp,hout⟩ := not_subset.mp hn
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_sdiff.mpr ⟨hs hp,hout⟩) (ite_eq_left hp))

theorem response_avg (hn : threshold ≤ N) (hd : d ∈ factors N) :
    response N d = ∑ U ∈ (cutPrimes N).powerset, prob N d.primeFactors U * payoff N U := by
  rw [response,transfer hn _ (fun q h ↦ by simp [h])]
  simp only [payoff,wSum,sum_filter,mul_sum]
  rw [sum_comm (s := (cutPrimes N).powerset)]
  refine sum_congr rfl fun q hq ↦ ?_
  have h : (if d ∣ q then weight N q / (q.totient:ℝ) else 0) =
      weight N q * (if d ∣ q then gMul gShift q else 0) := by
    by_cases hw : weight N q = 0
    · simp [hw]
    rw [S09.gMul_gShift (support hn hw).2.1]
    split <;> ring
  rw [h,signed_divisibility hd hq,mul_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  split <;> simp [mul_comm]

theorem payoff_nonneg (hn : threshold ≤ N) (U : Finset ℕ) : 0 ≤ payoff N U := by
  have hD : 1 < Kernel53.level N 0.166633 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166633)).trans_le (le_max_left _ _)
  exact le_trans (by unfold siftInd; split <;> norm_num)
    ((upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.166633) Mertens52.start)
      (filter_union_split Mertens52.start) hD).upper (modulus U))

theorem mass_avg (hn : threshold ≤ N) :
    mass N = ∑ U ∈ (cutPrimes N).powerset, prob N ∅ U * payoff N U := by
  have h1 : 1 ∈ factors N := Nat.mem_divisors.mpr ⟨one_dvd _,
    Bridge.prodP_ne_zero (Sift.is_prime N _)⟩
  simpa [response,mass] using response_avg hn h1

theorem payoff_empty (N : ℕ) : payoff N ∅ = 1 := by
  have hp : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N 0.166633
  rw [payoff,Bridge.wSum_eq_sum_divisors_gcd hp]
  simp [modulus,weight,T06.coeff_upper_one]

theorem payoff_pre (hU : U ∈ (cutPrimes N).powerset)
    (hp : p ∈ U) (ht : p < Mertens52.start) : payoff N U = 0 := by
  have hP : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
  have hs := mem_powerset.mp hU
  have hu : ∀ p ∈ U, p.Prime := fun p h ↦ hP p (hs h)
  have hne : modulus U ≠ 0 := Bridge.prodP_ne_zero hu
  have hg : Nat.gcd (modulus U) (∏ p ∈ cutPrimes N, p) = modulus U :=
    Nat.gcd_eq_left (prod_dvd_prod_of_subset _ _ _ hs)
  have hn : (cutPrimes N).filter (· < Mertens52.start) ∩
      (modulus U).primeFactors ≠ ∅ := by
    rw [show (modulus U).primeFactors = U from Nat.primeFactors_prod hu]
    exact nonempty_iff_ne_empty.mp ⟨p,mem_inter.mpr ⟨mem_filter.mpr ⟨hs hp,ht⟩,hp⟩⟩
  rw [payoff,Bridge.wSum_eq_sum_divisors_gcd hP,hg]
  change (∑ q ∈ (modulus U).divisors, riLam
    ((cutPrimes N).filter (· < Mertens52.start))
    ((cutPrimes N).filter (fun p ↦ ¬p < Mertens52.start))
    (DPlus (Kernel53.level N 0.166633 (radius N))) q) = _
  rw [riLam_divSum (primeSplit_filter hP Mertens52.start) hne,
    sum_powerset_neg_one_real,ite_eq_right hn,zero_mul]

private theorem three (he : Even N) (hp : p ∈ cutPrimes N) : (3:ℝ) ≤ p := by
  have hne : 2 ≠ p := fun h ↦ (mem_filter.mp hp).2.2 (h ▸ even_iff_two_dvd.mp he)
  exact_mod_cast (show 3 ≤ p from (Sift.is_prime N _ _ hp).two_le.lt_of_ne hne)

theorem prob_split (he : Even N) (ht : T ⊆ cutPrimes N) (U : Finset ℕ) :
    prob N T U = prob N ∅ U * ratio (T \ U) := by
  have hfil : (cutPrimes N \ U).filter (· ∈ T) = T \ U := by
    ext p
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨ht h.1,h.2⟩,h.1⟩⟩
  rw [prob,prob,ratio,← hfil,prod_filter,mul_assoc,← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun p hp ↦ ?_)
  by_cases h : p ∈ T
  · have h3 := three he (mem_sdiff.mp hp).1
    have h1 : (p:ℝ)-1 ≠ 0 := by linarith only [h3]
    have h2 : (p:ℝ)-2 ≠ 0 := by linarith only [h3]
    simp only [absent,h,ite_true,notMem_empty,ite_false,gShift]
    field_simp
    ring
  simp [absent,h]

theorem prob_nonneg (he : Even N) (hU : U ∈ (cutPrimes N).powerset) :
    0 ≤ prob N ∅ U := by
  refine mul_nonneg (prod_nonneg fun p hp ↦
    (S10.small_gShift he (mem_powerset.mp hU hp)).2.1) ?_
  refine prod_nonneg fun p hp ↦ ?_
  simpa [absent] using sub_nonneg.mpr (S10.small_gShift he (mem_sdiff.mp hp).1).2.2.le

theorem ratio_le (he : Even N) (ht : T ⊆ cutPrimes N) : |ratio T| ≤ 1 := by
  rw [ratio,abs_prod]
  apply prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
  intro p hp
  have h3 := three he (ht hp)
  have h : (1:ℝ) ≤ p-2 := by linarith only [h3]
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le h),abs_neg,abs_one]
  exact div_le_one_of_le₀ h (zero_le_one.trans h)

theorem response_exact (hn : threshold ≤ N) (he : Even N) (hd : d ∈ factors N)
    (hpre : ∀ p ∈ d.primeFactors, p < Mertens52.start) :
    response N d = mass N * ratio d.primeFactors := by
  rw [response_avg hn hd,mass_avg hn,sum_mul]
  refine sum_congr rfl fun U hU ↦ ?_
  by_cases hh : Disjoint d.primeFactors U
  · rw [prob_split he (factor_sub hd),sdiff_eq_self_of_disjoint hh]
    ring
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp hh
  rw [payoff_pre hU hp' (hpre p hp),mul_zero,mul_zero,zero_mul]

/-- Uniform cancellation around the exact unsieved Euler coefficient.
The entire loss is at most the excess mass of the upper sieve. -/
theorem response_error (hn : threshold ≤ N) (he : Even N) (hd : d ∈ factors N) :
    |response N d - Q11.density (cutPrimes N) * ratio d.primeFactors| ≤
      mass N - Q11.density (cutPrimes N) := by
  let V := Q11.density (cutPrimes N)
  have h0 : prob N ∅ ∅ * payoff N ∅ = V := by
    simp [prob,payoff_empty,absent,V,Q11.density,gShift]
  have h1 : prob N d.primeFactors ∅ * payoff N ∅ = V * ratio d.primeFactors := by
    rw [prob_split he (factor_sub hd),sdiff_empty,mul_right_comm,h0]
  have hem := empty_mem_powerset (cutPrimes N)
  rw [response_avg hn hd,mass_avg hn,← sum_erase_add _ _ hem,h1,add_sub_cancel_right,
    ← sum_erase_add _ (fun U ↦ prob N ∅ U * payoff N U) hem,h0,add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U hU ↦ ?_)
  have hpos := prob_nonneg he (mem_erase.mp hU).2
  rw [prob_split he (factor_sub hd),abs_mul,abs_mul,abs_of_nonneg hpos,
    abs_of_nonneg (payoff_nonneg hn U)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hpos
    (ratio_le he ((sdiff_subset : d.primeFactors \ U ⊆ d.primeFactors).trans (factor_sub hd))))
    (payoff_nonneg hn U)

theorem response_le (hn : threshold ≤ N) (he : Even N) (hd : d ∈ factors N) :
    |response N d| ≤ mass N := by
  have h := response_error hn he hd
  have h' := ratio_le he (factor_sub hd)
  have hv : 0 ≤ Q11.density (cutPrimes N) := (Sift.positive_density he _).le
  have ht := abs_sub_abs_le_abs_sub (response N d) (Q11.density (cutPrimes N) * ratio d.primeFactors)
  rw [abs_mul,abs_of_nonneg hv] at ht
  linarith only [ht,h,mul_le_of_le_one_right hv h']

open A80N05 (packet atMod Pair)
def conductors (N : ℕ) := (packet (capN N)).filter fun x ↦
  (x.1:ℝ) ≤ Product85.U N ∧ x.1 ∈ factors N

theorem regroup (N : ℕ) :
    bias N = ∑ x ∈ conductors N, response N x.1 * Product85.proj N x := by
  unfold bias Product85.small atMod
  simp only [sum_filter,mul_sum]
  rw [sum_comm,conductors,sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hc : (x.1:ℝ) ≤ Product85.U N
  · have eq : (∑ q ∈ moduli N, weight N q / (q.totient:ℝ) *
        (if x.1 ∣ q then (if Product85.U N < x.1 then 0 else Product85.proj N x) else 0)) =
        response N x.1 * Product85.proj N x := by
      rw [response,sum_mul]
      refine sum_congr rfl fun q _ ↦ ?_
      by_cases hd : x.1 ∣ q <;> simp [hd,not_lt.mpr hc]
    rw [eq]
    by_cases hd : x.1 ∈ factors N
    · rw [ite_eq_left ⟨hc,hd⟩]
    simp [hd,response_zero hd]
  simp [hc,not_le.mp hc]

/-- Every conductor is charged only once. The main Euler part is signed;
even without subtracting any exactly presieved conductors, the remainder
has at most 15.79% of the sieve mass. -/
theorem excess (hn : threshold ≤ N) (he : Even N) :
    mass N - Q11.density (cutPrimes N) ≤ 0.1579 * mass N := by
  have h := (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.166633) (radius N)).2
  have hv := h.trans (mul_le_mul_of_nonneg_left (factor_le hn) (Sift.positive_density he _).le)
  rw [mass_eq hn]
  unfold cutPrimes weight
  linarith only [hv,Sift.positive_density he 0.166633]

def pre (d : ℕ) : Prop := ∀ p ∈ d.primeFactors, p < Mertens52.start
def center (N d : ℕ) : ℝ :=
  (if pre d then mass N else Q11.density (cutPrimes N)) * ratio d.primeFactors

theorem multiplier (hn : threshold ≤ N) (he : Even N) (hd : d ∈ factors N) :
    |response N d - center N d| ≤ if pre d then 0 else 0.1579 * mass N := by
  by_cases h : pre d
  · rw [center,ite_eq_left h,response_exact hn he hd h,sub_self,abs_zero]
    simp [h]
  simp only [center,ite_eq_right h]
  exact (response_error hn he hd).trans (excess hn he)

def signedBias (N : ℕ) :=
  ∑ x ∈ conductors N, center N x.1 * Product85.proj N x
def tailNorm (N : ℕ) :=
  ∑ x ∈ conductors N with ¬pre x.1, |Product85.proj N x|

theorem bias_error (hn : threshold ≤ N) (he : Even N) :
    |bias N - signedBias N| ≤ 0.1579 * mass N * tailNorm N := by
  rw [regroup,signedBias,← sum_sub_distrib,tailNorm,sum_filter,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx ↦ ?_)
  have h := multiplier hn he (mem_filter.mp hx).2.2
  rw [← sub_mul,abs_mul]
  by_cases hp : pre x.1
  · simp only [ite_eq_left hp] at h
    simpa [hp] using mul_le_mul_of_nonneg_right h (abs_nonneg (Product85.proj N x))
  simpa [hp] using mul_le_mul_of_nonneg_right h (abs_nonneg (Product85.proj N x))

/-! A symmetric logarithmic estimate for the entire prime-pair region.
Only the very small products are charged by a separate counting term. -/
open private Article169.BG13.scale from Route57.G13

def band (N : ℕ) := primes (Cut.z N 0.58825) \ primes (Cut.z N 0.41175)

private theorem band_prime {r : ℕ} (hr : r ∈ band N) : r.Prime :=
  (mem_filter.mp (mem_sdiff.mp hr).1).2

theorem band_sum (hn : threshold ≤ N) :
    ∑ r ∈ band N, 1 / (r:ℝ) ≤ 0.35673566 := by
  have hlog : log ((0.58825 : ℝ)/0.41175) + 1/10^12 ≤ 0.35673566 := by
    rw [← le_sub_iff_add_le, log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [sum_range_succ,Nat.factorial]
  refine le_trans ?_ ((BL09.interval_sharp hn (by norm_num) (by norm_num)).trans hlog)
  refine sum_le_sum fun r hr ↦ one_div_le_one_div_of_le ?_ (sub_le_self _ zero_le_one)
  exact sub_pos.mpr (by exact_mod_cast (band_prime hr).one_lt)

theorem region_swap (hx : x ∈ region N) : x.swap ∈ region N := by
  obtain ⟨hp,hN⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hp).symm,
    (Nat.mul_comm x.2 x.1).le.trans hN⟩

theorem region_band (hn : threshold ≤ N) (hx : x ∈ region N) : x.1 ∈ band N := by
  obtain ⟨hp,hN⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hp
  have hpr := (mem_filter.mp (mem_filter.mp hr).1).2
  have hpq := (mem_filter.mp (mem_filter.mp hq).1).2
  have h0 := zero_lt_one.trans (large hn)
  have hr0 : 0 < (x.1:ℝ) := Nat.cast_pos.mpr hpr.pos
  have hq0 : 0 < (x.2:ℝ) := Nat.cast_pos.mpr hpq.pos
  have h := log_le_log (mul_pos hr0 hq0) (show (x.1:ℝ)*x.2 ≤ N by exact_mod_cast hN)
  rw [log_mul hr0.ne' hq0.ne'] at h
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr ?_),hpr⟩,?_⟩
  · apply (log_lt_log_iff hr0 (rpow_pos_of_pos h0 _)).mp
    rw [log_rpow h0]
    linarith only [h,(mem_filter.mp hq).2]
  intro hh
  have hu : (x.1:ℝ) < (N:ℝ)^(0.41175:ℝ) :=
    Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hh).1)
  have hu' := log_lt_log hr0 hu
  rw [log_rpow h0] at hu'
  exact hu'.not_ge (mem_filter.mp hr).2.le

def score (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  (if (x.2:ℝ) ≤ (N:ℝ)/x.1 then log x.2 else 0) +
  (if (x.2:ℝ) ≤ (N:ℝ)/x.1 / (10^8 * log N) then log N else 0)

theorem score_nn (N : ℕ) (x : ℕ × ℕ) : 0 ≤ score N x :=
  add_nonneg (ite_nonneg (log_natCast_nonneg _) le_rfl)
    (ite_nonneg (log_natCast_nonneg _) le_rfl)

private theorem log_cut (hn : threshold ≤ N) :
    log (10^8 * log N) ≤ 0.00000002 * log N := by
  have hl := log_pos (large hn)
  rw [log_le_iff_le_exp (by positivity)]
  refine le_trans ?_ (pow_div_factorial_le_exp _ (by positivity) 2)
  norm_num [Nat.factorial]
  linarith only [mul_le_mul_of_nonneg_right (K15.huge hn) hl.le,hl]

theorem score_lower (hn : threshold ≤ N) (hx : x ∈ region N) :
    0.99999998 * log N ≤ score N x + score N x.swap := by
  have h0 := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  have hr0 : 0 < (x.1:ℝ) := Nat.cast_pos.mpr (band_prime (region_band hn hx)).pos
  have hq0 : 0 < (x.2:ℝ) :=
    Nat.cast_pos.mpr (band_prime (region_band hn (region_swap hx))).pos
  have hm : (x.1:ℝ)*x.2 ≤ N := by exact_mod_cast (mem_filter.mp hx).2
  have h1 := (le_div_iff₀ hr0).mpr ((mul_comm (x.2:ℝ) _).le.trans hm)
  have h2 := (le_div_iff₀ hq0).mpr hm
  simp only [score,Prod.fst_swap,Prod.snd_swap,ite_eq_left h1,ite_eq_left h2]
  have hnn : 0 ≤ (if (x.1:ℝ) ≤ (N:ℝ)/x.2 / (10^8 * log N) then log N else 0) := by
    split <;> linarith only [hl]
  by_cases hc : (x.2:ℝ) ≤ (N:ℝ)/x.1 / (10^8 * log N)
  · rw [ite_eq_left hc]
    linarith only [hnn,hl,log_natCast_nonneg x.1,log_natCast_nonneg x.2]
  rw [ite_eq_right hc]
  have h := log_lt_log (by positivity : 0 < (N:ℝ)/x.1 / (10^8 * log N)) (not_le.mp hc)
  rw [log_div (by positivity) (by positivity),log_div h0.ne' hr0.ne'] at h
  have hcut := log_cut hn
  have ha : 0.99999998 * log N ≤ log x.2 + log x.1 := by
    calc
      _ = log N - 0.00000002 * log N := by ring
      _ ≤ log N - log (10^8 * log N) := sub_le_sub_left hcut _
      _ ≤ _ := by linarith only [h]
  rw [add_zero]
  exact ha.trans (add_le_add le_rfl (le_add_of_nonneg_right hnn))

private theorem row_large (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ band N) :
    10^60 ≤ (N:ℝ)/r := by
  have h0 := zero_lt_one.trans (large hn)
  have hr0 := Nat.cast_pos (α:=ℝ) |>.mpr (band_prime hr).pos
  have hlt : (r:ℝ) < (N:ℝ)^(0.58825:ℝ) :=
    Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_sdiff.mp hr).1).1)
  have h := log_lt_log hr0 hlt
  rw [log_rpow h0] at h
  refine le_trans ?_ (log_le_self (div_pos h0 hr0).le)
  rw [log_div h0.ne' hr0.ne']
  linarith only [h,K15.huge hn]

theorem score_row (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ band N) :
    ∑ q ∈ band N, score N (r,q) ≤ 1.07700002 * ((N:ℝ)/r) := by
  let X := (N:ℝ)/r
  have hx : 10^60 ≤ X := row_large hn hr
  have hx0 : 0 ≤ X := by linarith only [hx]
  have hl := log_pos (large hn)
  let y := X / (10^8 * log N)
  have hy : 0 ≤ y := by unfold y; positivity
  have h1 : (∑ q ∈ (band N).filter (fun q : ℕ ↦ (q:ℝ) ≤ X), log (q:ℝ)) ≤ Chebyshev.theta X := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ log_natCast_nonneg q
    intro q hq
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (mem_filter.mp hq).2,band_prime (mem_filter.mp hq).1⟩
  have h2 : ((band N).filter fun q : ℕ ↦ (q:ℝ) ≤ y).card ≤ ⌊y⌋₊ := by
    have hs : ((band N).filter fun q : ℕ ↦ (q:ℝ) ≤ y) ⊆ Icc 1 ⌊y⌋₊ :=
      fun q hq ↦ mem_Icc.mpr ⟨(band_prime (mem_filter.mp hq).1).one_le,
        Nat.le_floor (mem_filter.mp hq).2⟩
    simpa using card_le_card hs
  have h3 := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h2).trans (Nat.floor_le hy)) hl.le
  have hy' : y * log N = X/10^8 := by unfold y; field_simp
  rw [hy'] at h3
  simp only [score,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  change _ ≤ 1.07700002 * X
  refine (add_le_add h1 h3).trans ?_
  linarith only [(Article169.BG13.scale hx).2 X hx0 le_rfl,hx0]

theorem region_bound (hn : threshold ≤ N) :
    ((region N).card:ℝ) * log N ≤ 0.768408642 * N := by
  have hs : region N ⊆ band N ×ˢ band N := fun x hx ↦
    mem_product.mpr ⟨region_band hn hx,region_band hn (region_swap hx)⟩
  have hrow : ∑ x ∈ region N, score N x ≤
      1.07700002 * N * 0.35673566 := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ ↦ score_nn N x)).trans ?_
    rw [sum_product]
    refine (sum_le_sum fun r hr ↦ score_row hn hr).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (band_sum hn) (by positivity))
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    ring
  have heq : ∑ x ∈ region N, score N x.swap = ∑ x ∈ region N, score N x := by
    refine sum_bij' (fun x _ ↦ x.swap) (fun x _ ↦ x.swap)
      (fun _ h ↦ region_swap h) (fun _ h ↦ region_swap h) ?_ ?_ (fun _ _ ↦ rfl)
    · exact fun _ _ ↦ Prod.swap_swap _
    · exact fun _ _ ↦ Prod.swap_swap _
  have h := sum_le_sum fun x hx ↦ score_lower hn (x:=x) hx
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,heq] at h
  linarith only [h,hrow,Nat.cast_nonneg (α:=ℝ) N]

theorem principal (hn : threshold ≤ N) :
    (region N).card * (8.001617521 * CN N / log N) ≤ 6.14851206 * H N := by
  have hl := log_pos (large hn)
  have hc : 0 < CN N := lt_trans (by norm_num) (Sector.cn N)
  have h := region_bound hn
  unfold H
  field_simp
  linarith only [h,Nat.cast_nonneg (α:=ℝ) N]

theorem endpoints (hn : threshold ≤ N) : (z N:ℝ) + 1 ≤ 2 * (H N / 10^100) := by
  have hN := large hn
  have hz : (z N:ℝ) ≤ (N:ℝ)^(1/4:ℝ) :=
    (Nat.floor_le (by unfold Core53.z; positivity : 0 ≤ Core53.z N 0.166633)).trans
      (rpow_le_rpow_of_exponent_le hN.le (by norm_num))
  have h1 : (1:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr (show 1*1 ≤ N by have := above hn; omega))
  have h2 := one_le_rpow hN.le (by norm_num : (0:ℝ) ≤ 1/4)
  have hq := (le_mul_of_one_le_left (zero_le_one.trans h2) h1).trans
    (X06.sqrt_mul_quarter hn)
  linarith only [h2,hq,hz]

theorem distribution_cost (hn : threshold ≤ N) :
    (N:ℝ) / (10^25 * log N ^ 4) ≤ H N / 10^25 := by
  have hl := log_pos (large hn)
  have hp := zero_lt_one.trans (large hn)
  have hc : 0 < CN N := lt_trans (by norm_num) (Sector.cn N)
  have h : 1 ≤ CN N * log N ^ 2 := by
    have hl2 : 2 ≤ log N ^ 2 := by linarith only [mul_le_mul_of_nonneg_right (K15.huge hn) hl.le,K15.huge hn]
    exact le_trans (by norm_num : (1:ℝ) ≤ 65/100 * 2)
      (mul_le_mul (Sector.cn N).le hl2 (by norm_num) hc.le)
  unfold H
  field_simp
  linarith only [h]

/-- Fully numerical principal contribution to the off-diagonal count.
Only the signed primitive projection remains in this inequality. -/
theorem price_bound (hn : threshold ≤ N) (he : Even N) :
    price N (z N) (weight N) ≤ 3.074256031 * H N + bias N / 2 := by
  unfold price
  linarith only [endpoints hn,distribution_cost hn,cost_bound hn he,principal hn,
    P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 3.074256031 * H N + bias N / 2 :=
  (Product85.sieve hn he (upper hn)).trans (price_bound hn he)

theorem projected_count (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 3.074256031 * H N +
      (signedBias N + 0.1579 * mass N * tailNorm N) / 2 := by
  linarith only [count hn he,(le_abs_self _).trans (bias_error hn he)]

/-! At most one local prime (3) has p/(p-2)^2 > 1. This gives a
uniform bound for the cost of discarding individual large conductors,
including a possible exceptional character, without a zero-free estimate. -/
theorem ratio_square (he : Even N) (hd : d ∈ factors N) :
    ratio d.primeFactors ^ 2 * d ≤ 3 := by
  have eq : (d:ℝ) = ∏ p ∈ d.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg Nat.cast (recover hd).symm
  rw [eq,ratio,← prod_pow,← prod_mul_distrib]
  refine (prod_le_prod₀ (g := fun p : ℕ ↦ if 3 = p then (3:ℝ) else 1)
    (fun p _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) ?_).trans ?_
  · intro p hp
    have h3 := three he (factor_sub hd hp)
    by_cases h : 3 = p
    · subst p; norm_num
    have h4 : (4:ℝ) ≤ p := by
      have h3' : 3 ≤ p := by exact_mod_cast h3
      exact_mod_cast (show 4 ≤ p by omega)
    rw [ite_eq_right h,div_pow,div_mul_eq_mul_div,div_le_iff₀
      (sq_pos_of_pos (by linarith only [h4] : 0 < (p:ℝ)-2))]
    nlinarith only [h4,sq_nonneg ((p:ℝ)-4)]
  rw [prod_ite_eq]
  split <;> norm_num

theorem ratio_large (he : Even N) (hd : d ∈ factors N) (hl : 10^20 ≤ d) :
    |ratio d.primeFactors| ≤ 2 / 10^10 := by
  have hl' : (10:ℝ)^20 ≤ d := by exact_mod_cast hl
  have h := (mul_le_mul_of_nonneg_left hl' (sq_nonneg (ratio d.primeFactors))).trans
    (ratio_square he hd)
  rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
  linarith only [h]

theorem mass_pos (hn : threshold ≤ N) (he : Even N) : 0 < mass N := by
  rw [mass_eq hn]
  exact (Sift.positive_density he 0.166633).trans_le
    (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.166633) (radius N)).1

theorem response_large (hn : threshold ≤ N) (he : Even N)
    (hd : d ∈ factors N) (hl : 10^20 ≤ d) :
    |response N d| ≤ 0.1579000002 * mass N := by
  have hm := mass_pos hn he
  have hV : 0 < Q11.density (cutPrimes N) := Sift.positive_density he _
  have hh := abs_sub_abs_le_abs_sub (response N d) (Q11.density (cutPrimes N) * ratio d.primeFactors)
  rw [abs_mul,abs_of_pos hV] at hh
  have hb := mul_le_mul_of_nonneg_left (ratio_large he hd hl) hV.le
  have hu := response_error hn he hd
  linarith only [hh,hb,hu,abs_nonneg (response N d - Q11.density (cutPrimes N) *
    ratio d.primeFactors),excess hn he]

theorem projection_bound (N : ℕ) (x : Pair) :
    |Product85.proj N x| ≤ (region N).card := by
  unfold Product85.proj Product85.raw
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) (x.2.norm_le_one _)).trans ?_
  unfold Product85.twist
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := region N) (fun y _ ↦
    x.2.norm_le_one ((y.1*y.2:ℕ):ZMod x.1))

theorem one_conductor (hn : threshold ≤ N) (he : Even N)
    {x : Pair} (hx : x ∈ conductors N) (hd : 10^20 ≤ x.1) :
    |response N x.1 * Product85.proj N x| ≤ 0.970850056 * H N := by
  rw [abs_mul]
  have hm := response_large hn he (mem_filter.mp hx).2.2 hd
  refine (mul_le_mul hm (projection_bound N x) (abs_nonneg _) (by
    have := mass_pos hn he; positivity)).trans ?_
  have h := (mul_le_mul_of_nonneg_left (mass_bound hn he)
    (Nat.cast_nonneg (α:=ℝ) (region N).card)).trans (principal hn)
  linarith only [h,P13.hpos (above hn)]

/-- Arbitrary removal of up to four primitive characters of conductor at
least 10^20. The residual is still signed, and need not be nonnegative. -/
theorem discard_four (hn : threshold ≤ N) (he : Even N) (s : Finset Pair)
    (hs : s ⊆ conductors N) (hc : s.card ≤ 4) (hd : ∀ x ∈ s, 10^20 ≤ x.1) :
    (OffDiagonal.count N:ℝ) ≤ 5.015956143 * H N +
      (∑ x ∈ conductors N \ s, response N x.1 * Product85.proj N x) / 2 := by
  have h : (∑ x ∈ s, response N x.1 * Product85.proj N x) ≤ 4 * (0.970850056 * H N) := by
    refine (sum_le_sum fun x hx ↦ (le_abs_self _).trans
      (one_conductor hn he (hs hx) (hd x hx))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by
      have := P13.hpos (above hn); positivity)
  rw [sum_sdiff_eq_sub hs,← regroup]
  linarith only [count hn he,h]

#print axioms upper
#print axioms prime_eq
#print axioms response_exact
#print axioms response_error
#print axioms bias_error
#print axioms region_bound
#print axioms principal
#print axioms count
#print axioms projected_count
#print axioms discard_four
end Article169.A86N09
