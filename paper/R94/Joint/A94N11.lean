import Overlap93

/-! R94/11. The lower sieve on the two disjoint rectangles of Shell93.
The two geometric endpoints, both sieve cuts and the target remain unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.A94N11
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open Sift
open A90N09.Joint (radius level_eq cutPrimes payment moduli)
open B90N03.Lower (mass lw Compatible)
open A88N05 (region PrimeBand)
open A93N11 (shell outer mid strip hits excess)
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N : ℕ}


/-- A two-term correction to the trapezoidal remainder. -/
private def corr (x : ℝ) := (1/x)/2 + (1/x)^2/12 - (1/x)^4/120

private theorem step (x : ℝ) (hx : 0 < x) :
    log (x+1) - log x ≤ 1/x + corr (x+1) - corr x := by
  let t := 1/(2*x+1)
  have ht : 0 < t := by unfold t; positivity
  have h1 : |t| < 1 := by
    rw [abs_of_pos ht]
    exact (div_lt_one (by positivity : 0 < 2*x+1)).mpr (by linarith)
  have hh := (abs_le.mp (sum_range_sub_log_div_le h1 3)).2
  have eq : (1+t)/(1-t) = (x+1)/x := by
    rw [div_eq_iff (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) h1)).ne']
    unfold t
    field_simp
    ring
  rw [eq,log_div (by positivity) hx.ne',abs_of_pos ht] at hh
  norm_num [sum_range_succ] at hh
  have hr : 2 * (t + t^3/3 + t^5/5 + t^7/(1-t^2)) ≤ 1/x + corr (x+1) - corr x := by
    have ht2 : 1-t^2 = 4*x*(x+1)/(2*x+1)^2 := by
      unfold t
      field_simp
      ring
    rw [ht2]
    unfold t corr
    field_simp
    apply le_of_sub_nonneg
    ring_nf
    positivity
  linarith only [hh,hr]

private theorem gamma_bound (m : ℕ) :
    eulerMascheroniSeq m + corr ((m:ℝ)+1) ≤ eulerMascheroniConstant := by
  let f (j : ℕ) := eulerMascheroniSeq j + corr ((j:ℝ)+1)
  have hmono : Monotone f := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    have h := step (j+1) (by positivity)
    unfold f eulerMascheroniSeq
    rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
    rw [one_div] at h
    linarith only [h]
  have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hl : Filter.Tendsto f Filter.atTop (nhds eulerMascheroniConstant) := by
    simpa [f,corr] using tendsto_eulerMascheroniSeq.add
      (((hz.div_const 2).add ((hz.pow 2).div_const 12)).sub ((hz.pow 4).div_const 120))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hl
    (Filter.eventually_atTop.2 ⟨m,fun _ hj ↦ hmono hj⟩)

theorem log_two_bounds :
    0.69314718055994530941723 ≤ log 2 ∧ log 2 ≤ 0.69314718055994530941724 := by
  have h := Real.sum_range_sub_log_div_le (x:=1/3) (by norm_num) 26
  rw [show ((1:ℝ)+1/3)/(1-1/3) = 2 by norm_num] at h
  norm_num [sum_range_succ] at h
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

set_option maxHeartbeats 12000000 in
theorem gamma_lower : 0.57721566490153286060 ≤ eulerMascheroniConstant := by
  have hh : (820159049056771681276096 / 10^23 : ℚ) ≤ harmonic 2047 := by decide +kernel
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hh'
  have h := gamma_bound 2047
  rw [eulerMascheroniSeq,show (↑(2047:ℕ) : ℝ) + 1 = 2^11 by norm_num,log_pow,
    Nat.cast_ofNat] at h
  unfold corr at h
  linarith only [h,hh',log_two_bounds.2]

theorem buchstab_lower : 3.5621448359803959704 ≤ cBuchstab := by
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57721566490153286060) 21).trans
    (exp_le_exp.mpr gamma_lower)
  unfold cBuchstab
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  norm_num [sum_range_succ,Nat.factorial]

#print axioms buchstab_lower

theorem factor_min (hn : threshold ≤ N) :
    cBuchstab * 0.69314718055994530941723 / 3 - 1/10^35 ≤
      Kernel53.factor false N 0.16666666666666666666 (radius N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hp := zero_lt_one.trans hN
  have hl := log_pos hN
  have hs : log (Kernel53.level N 0.16666666666666666666 (radius N)) /
      log (Core53.z N 0.16666666666666666666) = 3 := by
    rw [level_eq hn,radius,Core53.z,log_rpow hp,log_rpow hp,mul_div_mul_right _ _ hl.ne']
    norm_num
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hs]
  rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num),show (3:ℝ)-1=2 by norm_num]
  have herr : 25000 * Mertens52.eps ≤ 1 / 10^35 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 35 ≤ 9995))
  linarith only [herr,mul_le_mul_of_nonneg_left log_two_bounds.1 cBuchstab_pos.le]

theorem lower_mass (hn : threshold ≤ N) (he : Even N) :
    5.545177444479562474491 * CN N / log N ≤ mass N := by
  have hd := A93N19.base hn he
  have hf : 0.8230302166019934315127 ≤
      Kernel53.factor false N 0.16666666666666666666 (radius N) := by
    linarith only [factor_min hn,buchstab_lower]
  have hm := (mul_le_mul_of_nonneg_left hf (positive_density he _).le).trans
    (BL05.lower_density hn he (by norm_num) (radius N)).1
  rw [B90N03.Lower.mass_eq hn]
  unfold lw
  unfold cutPrimes at hd ⊢
  rw [mul_div_assoc] at hd ⊢
  linarith only [hm,hd,(positive_density he 0.16666666666666666666).le]

#print axioms lower_mass

open Product86 (exceptionSet)
open B90N03.Lower (distribution collect payment_eq lower units)

section Exceptional
open GoldbachBelowTwo.Lower170.Decomp (gShift)
open A80N05 (Pair)
open B90N03.Lower (response retained)
open private Article169.A90N09.Joint.start_large from A90N09

/-- The generic Tilt79 loss uses a prime of size only 10^20. Here the
prime outside the presieve is at least 10^110. The distribution is unchanged. -/
theorem large_factor {B : Finset ℕ} {c : ℝ} {r : ℕ}
    (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (hb : B ⊆ small N c)
    (h : r ∈ B) (hr : Mertens52.start ≤ r) (D : ℝ) :
    |Moment79.response (small N c) B gShift (Kernel53.coeff false N c D)| ≤
      29 / 10^50 * Q11.density (small N c) := by
  have hbig : (10:ℝ)^110 ≤ r := by
    exact_mod_cast Article169.A90N09.Joint.start_large.trans hr
  have hsmall : gShift r ≤ 1/10^54 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hbig])
  have h₀ := Smooth79.start_size.trans hr
  let k (p : ℕ) := if p = r then (1:ℝ)/10^50 else 1
  have hh (p : ℕ) (hp : p ∈ small N c) :
      0 ≤ Tilt79.changeAt r p ∧ Tilt79.changeAt r p ≤ 1 :=
    ⟨(Tilt79.half he hp).1.trans (Tilt79.inside he h₀ hp).1,
      (Tilt79.inside he h₀ hp).2.trans (by norm_num)⟩
  have hit (p : ℕ) (hp : p ∈ small N c) :
      |gShift p| ≤ k p * Tilt79.changeAt r p := by
    rw [abs_of_nonneg (Tilt79.half he hp).1]
    by_cases e : p = r
    · subst p
      simp only [k,Tilt79.changeAt,ite_true]
      linarith only [hsmall]
    simp [k,Tilt79.changeAt,e]
  have miss (p : ℕ) (hp : p ∈ small N c) :
      |Moment79.absent gShift B p| ≤ k p * (1 - Tilt79.changeAt r p) := by
    obtain ⟨h1,h2⟩ := Tilt79.half he hp
    by_cases e : p = r
    · subst p
      simp only [Moment79.absent,k,Tilt79.changeAt,ite_true,h,abs_neg,abs_of_nonneg h1]
      linarith only [hsmall]
    simp only [k,Tilt79.changeAt,ite_eq_right e,one_mul,Moment79.absent,abs_le]
    split <;> constructor <;> linarith
  have hx : ∏ p ∈ small N c, k p = 1/10^50 := by
    rw [prod_eq_single_of_mem r (hb h) (fun p _ e ↦ by simp [k,e])]
    simp [k]
  refine (Moment79.bound (is_prime N c) hb hit miss _).trans ?_
  rw [hx]
  have hv : eulerProd (Tilt79.changeAt r) (small N c) ≤ Q11.density (small N c) :=
    (Tilt79.compare he h₀ (Subset.refl (small N c))).1
  linarith only [hv,Moment79.budget hn hc hh (Tilt79.mertens he h₀ c) false D]

theorem lower_response {B : Finset ℕ} {c : ℝ} (hn : threshold ≤ N) (he : Even N)
    (hc : 0 < c) (hb : B ⊆ small N c) (hd : 10^100 ≤ modulus B) (D : ℝ) :
    |Moment79.response (small N c) B gShift (Kernel53.coeff false N c D)| ≤
      (1 / 10^48) * Q11.density (small N c) := by
  have hv := (positive_density he c).le
  by_cases h : ∀ p ∈ B, p < Mertens52.start
  · refine (Smooth79.weighted hn he hc hb h false D).trans ?_
    have hd' : (10:ℝ)^100 ≤ modulus B := by exact_mod_cast hd
    have hu := (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)).trans (Smooth79.square he hb)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hu,sq_nonneg (Q11.density (small N c))]
  push Not at h
  obtain ⟨p,hp,hp'⟩ := h
  exact (large_factor hn he hc hb hp hp' D).trans (mul_le_mul_of_nonneg_right (by norm_num) hv)

theorem conductor {p : Pair} {t : ℂ} (hn : threshold ≤ N) (he : Even N)
    (ht : Page81.Candidate N p t) : |response N p.1| ≤ (1/10^45) * CN N / log N := by
  have hs := (A80N05.active_real he (mem_filter.mp (mem_filter.mp ht.1).1).1
    (mem_filter.mp ht.1).2).1
  have hb := (A85N12.small_conductor hn ht).trans (U09.small_mono N
    (by norm_num : (0.079899:ℝ) ≤ 0.16666666666666666666))
  have hrec : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hs
  have hb' : 10^100 ≤ modulus p.1.primeFactors := hrec.symm ▸ Page81.large hn ht
  have hr : response N p.1 =
      Moment79.response (cutPrimes N) p.1.primeFactors gShift (lw N) := by
    rw [response,B90N03.Lower.transfer hn _ (fun q h => by simp [h]),Moment79.response]
    refine sum_congr rfl fun q hq => ?_
    by_cases hw : lw N q = 0
    · simp [hw]
    have hsq := (B90N03.Lower.support hn hw).2.1
    have hi : p.1 ∣ q ↔ p.1.primeFactors ⊆ q.primeFactors := by
      refine ⟨fun hdq => Nat.primeFactors_mono hdq hsq.ne_zero,fun hu => ?_⟩
      have hv := prod_dvd_prod_of_subset _ _ (fun a : ℕ => a) hu
      rwa [Nat.prod_primeFactors_of_squarefree hs,Nat.prod_primeFactors_of_squarefree hsq] at hv
    simp only [hi,S09.gMul_gShift hsq,one_div]
    split <;> simp [div_eq_mul_inv]
  have hm : |response N p.1| ≤ (1/10^45) * CN N / log N := by
    rw [hr]
    have hl' := log_pos (show (1:ℝ) < N by exact_mod_cast (above hn))
    have hd := (le_div_iff₀ hl').mpr (BD10.density_upper hn he
      (by norm_num : (0.01:ℝ) ≤ 0.16666666666666666666) (by norm_num))
    refine (lower_response hn he (by norm_num) hb hb' (radius N)).trans ?_
    refine (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 1/10^48)).trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hl'.le
    linarith only [Sector.cn N]
  exact hm

theorem exceptional_cost (S B : Finset ℕ) (hn : threshold ≤ N) (he : Even N) :
    |retained S B N| ≤ ((1/10^45) * CN N / log N) * (A88N05.region S B N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · simp only [retained,h,inter_empty,sum_empty]; positivity
  obtain ⟨hp,t,ht⟩ := mem_filter.mp h
  rw [retained,Product86.single hn ht,inter_eq_right.mpr (singleton_subset_iff.mpr hp),sum_singleton]

  rw [abs_mul]
  exact mul_le_mul (conductor hn he ht) (A88N05.proj_le S B N p)
    (abs_nonneg _) (by positivity)

#print axioms lower_response
#print axioms exceptional_cost
end Exceptional

/-- The coefficient is net of the exceptional character, before the BV error. -/
def rate : ℝ := 5.54517744447956247449

theorem rate_gain : 5.545175999999 < rate := by norm_num [rate]

theorem switched (S T : Finset ℕ) (hn : threshold ≤ N) (he : Even N)
    (hb : PrimeBand T N) (hr : S ⊆ Ioc (Product85.w N) N) (hc : Compatible S T N) :
    (rate * CN N / log N) * (region S T N).card ≤
      (∑ x ∈ region S T N, payment N (lw N) x) + H N / 10^241 := by
  have h : (∑ q ∈ moduli N, lw N q * A88N05.corrected S T N (exceptionSet N) q) ≤
      (∑ x ∈ region S T N, payment N (lw N) x) + H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl (distribution S T hn hb hr hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change _ ≤ ((A88N05.onAP S T N q).card:ℝ) * lw N q + _
    rw [← abs_mul]
    linarith only [neg_le_abs (lw N q * (((A88N05.onAP S T N q).card:ℝ) -
      A88N05.corrected S T N (exceptionSet N) q))]
  rw [collect] at h
  refine le_trans ?_ h
  have hh := add_le_add
    (mul_le_mul_of_nonneg_right (lower_mass hn he) (Nat.cast_nonneg (α:=ℝ) (region S T N).card))
    (abs_le.mp (exceptional_cost S T hn he)).1
  refine le_trans ?_ hh
  have hc0 : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hp : 0 ≤ (CN N / log N) * (region S T N).card := by positivity
  unfold rate
  rw [mul_div_assoc,mul_div_assoc,mul_div_assoc]
  linarith only [hp]

/-- Both rectangles use the lower sieve cut at 0.16666666666666666666.
Avoiding these primes implies avoiding those in the definition of hits. -/
theorem rectangle (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (hb : PrimeBand T N) :
    (rate * CN N / log N) * (region S T N).card ≤
      ((hits N (region S T N)).card:ℝ) + H N / 10^241 := by
  have ho : PrimeBand (outer N) N := A88N05.band_above hn (by norm_num)
  have hr := hs.trans (A88N05.band_ready _ hn ho).range
  have hl : Compatible S T N := fun _ hq ↦
    ⟨fun _ h ↦ units hn le_rfl (hs h) hq,fun _ h ↦ units hn le_rfl (ht h) hq⟩
  refine (switched S T hn he hb hr hl).trans (add_le_add ?_ le_rfl)
  unfold hits
  rw [← sum_boole]
  refine sum_le_sum fun x hx ↦ ?_
  rw [payment_eq S T hn hx]
  refine (lower hn _).trans ?_
  unfold siftInd
  split
  · rename_i h
    exact (ite_eq_left (fun p hp ↦ h p (U09.small_mono N
      (by norm_num : (0.166666:ℝ) ≤ 0.16666666666666666666) hp))).ge
  split <;> norm_num


/-- Only composites actually counted by C are used. A positive value means
that this row alone beats the analytic lower bound before counting primes. -/
def row (N : ℕ) (S T : Finset ℕ) (r : ℕ) : ℝ :=
  (((region S T N ∩ excess N).filter fun x ↦ x.1 = r).card:ℝ) -
    (rate * CN N / log N) * ((region S T N).filter fun x ↦ x.1 = r).card

def credit (N : ℕ) (S T : Finset ℕ) := ∑ r ∈ S, max 0 (row N S T r)

def gain (N : ℕ) := credit N (strip N) (outer N) + credit N (mid N) (strip N)

theorem gain_nonneg (N : ℕ) : 0 ≤ gain N :=
  add_nonneg (sum_nonneg fun _ _ ↦ le_max_left _ _) (sum_nonneg fun _ _ ↦ le_max_left _ _)

theorem select {S T R : Finset ℕ} (hs : R ⊆ S) :
    (region S T N).filter (fun x ↦ x.1 ∈ R) = region R T N := by
  ext x
  simp only [region,mem_filter,mem_product]
  exact ⟨fun ⟨⟨⟨_,ht⟩,hu⟩,hr⟩ ↦ ⟨⟨hr,ht⟩,hu⟩,
    fun ⟨⟨hr,ht⟩,hu⟩ ↦ ⟨⟨⟨hs hr,ht⟩,hu⟩,hr⟩⟩

theorem rows (N : ℕ) {S R : Finset ℕ} (T : Finset ℕ) (hs : R ⊆ S) :
    ∑ r ∈ R, row N S T r = ((region R T N ∩ excess N).card:ℝ) -
      (rate * CN N / log N) * (region R T N).card := by
  have hr : (region S T N ∩ excess N).filter (fun x ↦ x.1 ∈ R) =
      region R T N ∩ excess N := by
    rw [← select hs]
    ext x
    simp only [mem_filter,mem_inter]
    exact and_right_comm
  unfold row
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,
    sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter,hr,select hs]

theorem composite_hit (N : ℕ) (S T : Finset ℕ) :
    region S T N ∩ excess N ⊆ hits N (region S T N) := by
  intro x hx
  obtain ⟨hr,hx⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨hr,(mem_filter.mp (mem_sdiff.mp hx).1).2.2⟩

/-- Use the lower sieve once, on the remaining rows as a single mask.
No error proportional to the number of rows is required. -/
theorem credited (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (hb : PrimeBand T N) :
    (rate * CN N / log N) * (region S T N).card + credit N S T ≤
      ((hits N (region S T N)).card:ℝ) + H N / 10^241 := by
  let R := S.filter fun r ↦ 0 ≤ row N S T r
  have hr : R ⊆ S := filter_subset _ _
  have eq : credit N S T = ∑ r ∈ R, row N S T r := by
    unfold credit R
    rw [sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  have rest : S \ R ⊆ S := sdiff_subset
  have e : region S T N = region R T N ∪ region (S \ R) T N := by
    rw [← select hr,← select rest]
    ext x
    simp only [mem_union,mem_filter,mem_sdiff]
    constructor
    · intro h
      by_cases k : x.1 ∈ R
      · exact Or.inl ⟨h,k⟩
      exact Or.inr ⟨h,(mem_product.mp (mem_filter.mp h).1).1,k⟩
    exact fun h ↦ h.elim And.left And.left
  have d : Disjoint (region R T N) (region (S \ R) T N) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (mem_product.mp (mem_filter.mp hy).1).1).2
      (mem_product.mp (mem_filter.mp hx).1).1
  have h := rectangle hn he (rest.trans hs) ht hb
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (composite_hit N R T))
  have hh : ((hits N (region S T N)).card:ℝ) = (hits N (region R T N)).card +
      ((hits N (region (S \ R) T N)).card:ℝ) := by
    unfold hits
    rw [e,filter_union,card_union_of_disjoint
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) d),Nat.cast_add]
  rw [eq,rows N T hr,hh,e,card_union_of_disjoint d,Nat.cast_add,mul_add]
  linarith only [h,hu]

#print axioms credited
#print axioms gain_nonneg

/-- Volume and the analytic factor are separated for reuse. -/
theorem shell_credit (hn : threshold ≤ N) (he : Even N) :
    (rate * CN N / log N) * (shell N).card + gain N ≤
      ((hits N (shell N)).card:ℝ) + 2 * (H N / 10^241) := by
  have h₁ := credited hn he (S:=strip N) (T:=outer N) sdiff_subset (Subset.refl _)
    (A88N05.band_above hn (by norm_num))
  have h₂ := credited hn he (A93N11.nested hn) (T:=strip N) sdiff_subset (A93N11.band_strip hn)
  obtain ⟨hs,hd⟩ := A93N11.split_shell hn
  have hh : ((hits N (shell N)).card:ℝ) =
      (hits N (region (strip N) (outer N) N)).card +
      ((hits N (region (mid N) (strip N) N)).card:ℝ) := by
    unfold hits
    rw [hs,filter_union,card_union_of_disjoint
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd),Nat.cast_add]
  unfold gain
  rw [hh,hs,card_union_of_disjoint hd,Nat.cast_add,mul_add]
  linarith only [h₁,h₂]

theorem hit_gain (hn : threshold ≤ N) (he : Even N) :
    0.0006416598085552332091916532 * H N + gain N < ((hits N (shell N)).card:ℝ) := by
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have lo := (mul_le_mul_of_nonneg_left (Shell93.volume hn).1
    (show 0 ≤ rate * CN N / log N by unfold rate; positivity))
  rw [show rate * CN N / log N * (0.00011571492796754957585810 * ((N:ℝ)/log N)) =
      rate * 0.00011571492796754957585810 * H N by unfold H; ring] at lo
  have hv := shell_credit hn he
  unfold rate at lo hv
  linarith only [lo,hv,P13.hpos (above hn)]

theorem hit_lower (hn : threshold ≤ N) (he : Even N) :
    0.0006416598085552332091916532 * H N < ((hits N (shell N)).card:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (gain_nonneg N)) (hit_gain hn he)

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.0006416598085552332091916531 * H N + 2 * (A93N10.hits N).card + gain N <
      ((excess N).card:ℝ) + 2 * (D b170 N:ℝ) := by
  linarith only [hit_gain hn he,(Shell93.partition hn).2,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : ((excess N).card:ℝ) ≤ 0.0006347812925552332091916531 * H N +
      2 * (A93N10.hits N).card + gain N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,margin hn he]

theorem interval (hn : threshold ≤ N) (he : Even N) :
    0.0006416598085552332091916531 * H N + 2 * (A93N10.hits N).card <
      ((excess N).card:ℝ) + 2 * (D b170 N:ℝ) ∧
    ((excess N).card:ℝ) < 0.000925723264897430489674 * H N := by
  refine ⟨?_,(Shell93.interval hn he).2⟩
  linarith only [hit_lower hn he,(Shell93.partition hn).2,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : ((excess N).card:ℝ) ≤ 0.0006347812925552332091916531 * H N +
      2 * (A93N10.hits N).card) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,(interval hn he).1]

#print axioms switched
#print axioms rectangle
#print axioms shell_credit
#print axioms hit_gain
#print axioms margin
#print axioms point
#print axioms hit_lower
#print axioms interval
#print axioms sufficient

/-- A set of prime-free rows can have no shortfall beyond the common error
budget. This sum measures the shortfall on each row before aggregation. -/
def shortfall (N : ℕ) (S T : Finset ℕ) := ∑ r ∈ S, max 0 (-row N S T r)

def required (N : ℕ) := shortfall N (strip N) (outer N) + shortfall N (mid N) (strip N)

theorem account (N : ℕ) (S T : Finset ℕ) :
    credit N S T - shortfall N S T = ((region S T N ∩ excess N).card:ℝ) -
      (rate * CN N / log N) * (region S T N).card := by
  rw [credit,shortfall,← sum_sub_distrib,← rows N T (Subset.refl S)]
  refine sum_congr rfl fun r _ ↦ ?_
  rcases le_total 0 (row N S T r) with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem exact_rows (hn : threshold ≤ N) :
    required N + ((excess N).card:ℝ) = rate * CN N / log N * (shell N).card + gain N := by
  have hs : excess N ⊆ shell N := by
    intro x hx
    obtain ⟨hc,hout⟩ := mem_sdiff.mp hx
    have hb := (mem_sdiff.mp (mem_filter.mp hc).1).1
    rw [← A93N11.base_eq hn] at hb
    exact mem_sdiff.mpr ⟨hb,fun h ↦ hout (mem_inter.mpr ⟨hc,h⟩)⟩
  obtain ⟨he,hd⟩ := A93N11.split_shell hn
  have hc : ((excess N).card:ℝ) = (region (strip N) (outer N) N ∩ excess N).card +
      ((region (mid N) (strip N) N ∩ excess N).card:ℝ) := by
    have eq := inter_eq_right.mpr hs
    rw [he,union_inter_distrib_right] at eq
    exact (congrArg (fun s : Finset (ℕ × ℕ) ↦ (s.card:ℝ)) eq.symm).trans (by
      rw [card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_left hd),
        Nat.cast_add])
  unfold required gain
  rw [he,card_union_of_disjoint hd,Nat.cast_add,mul_add]
  linarith only [hc,account N (strip N) (outer N),account N (mid N) (strip N)]

theorem row_bound (hn : threshold ≤ N) (he : Even N) :
    required N + 2 * (A93N10.hits N).card < 2 * (D b170 N:ℝ) + H N / 10^98 := by
  linarith only [exact_rows hn,shell_credit hn he,(Shell93.partition hn).2,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem row_point (hn : threshold ≤ N) (he : Even N)
    (h : 0.000006878516 * H N + H N / 10^98 ≤ required N + 2 * (A93N10.hits N).card) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,row_bound hn he]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.0006347812925552332091916531 * H N + gain N < Close93.cost N ∧
    required N + 2 * (A93N10.hits N).card < 0.000006878516 * H N + H N / 10^98 := by
  unfold Close93.cost
  exact ⟨by linarith only [hd,margin hn he],by linarith only [hd,row_bound hn he]⟩

/-- If the normalized R93 adjusted count were realized with D = 0, its
composite surplus would be confined to a short interval. No existence claim. -/
theorem adjusted_window (hn : threshold ≤ N) (he : Even N)
    (hc : ((excess N).card:ℝ) = 0.0008 * H N) (hd : D b170 N = 0) :
    0.000158340191444766790808291 * H N < gain N ∧
    gain N < 0.000158340191444766790808347 * H N ∧ required N < H N / 10^98 := by
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hu := mul_le_mul_of_nonneg_left (Shell93.volume hn).2
    (show 0 ≤ rate * CN N / log N by unfold rate; positivity)
  rw [show rate * CN N / log N * (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
      rate * 0.00011571492796754957585811 * H N by unfold H; ring] at hu
  have hr := exact_rows hn
  unfold rate at hu hr
  have hn0 : 0 ≤ required N :=
    add_nonneg (sum_nonneg fun _ _ ↦ le_max_left _ _) (sum_nonneg fun _ _ ↦ le_max_left _ _)
  have hm := margin hn he
  have hb := row_bound hn he
  rw [hd,Nat.cast_zero] at hm hb
  refine ⟨?_,?_,?_⟩
  · linarith only [hc,hr,hu,hn0,P13.hpos (above hn)]
  · linarith only [hc,hm,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,P13.hpos (above hn)]
  · linarith only [hb,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card]

#print axioms exact_rows
#print axioms row_bound
#print axioms row_point
#print axioms forced
#print axioms adjusted_window
end Article169.A94N11
