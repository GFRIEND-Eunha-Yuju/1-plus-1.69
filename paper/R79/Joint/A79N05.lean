import Nodes78

/-! Multiples of a possible exceptional modulus in the actual discrepancy.
Use the varying Selberg weight on q itself. The Euler expansion only uses
primes not dividing d, so each resulting inner sum has spacing 2*d*modulus s.
No claim about zeros or the distribution outside the removed set is needed
for any of the removal estimates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.A79N05
open Finset Real Sift Wider51 Charge55 Side75A12
open A76N12 (multiples)
open A77N12 (slope)
open A78N12 (err node)
open private Article169.A77N12.factor Article169.A77N12.localFactor
  Article169.A77N12.product_bound Article169.A77N12.base Article169.A77N12.weight
  Article169.A77N12.base_spec Article169.A77N12.weight_pos Article169.A77N12.harmonic
  Article169.A77N12.log_limit Article169.A77N12.slope_facts
  Article169.A77N12.varying_cost from A77N12

variable {N d m q : ℕ} {s : Finset ℕ}

private def free (N d : ℕ) := Article169.A77N12.base N \ d.primeFactors

private theorem prime_free (he : Even N) (p : ℕ) (hp : p ∈ free N d) :
    p.Prime ∧ 2 < p :=
  Article169.A77N12.base_spec he p (mem_sdiff.mp hp).1

private theorem weight_nn (he : Even N) (hs : s ∈ (free N d).powerset) :
    0 ≤ Article169.A77N12.weight s :=
  Article169.A77N12.weight_pos he
    (mem_powerset.mpr ((mem_powerset.mp hs).trans sdiff_subset))

private theorem phi_id (q : ℕ) :
    (q.totient:ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
  have h := congrArg (fun x : ℚ ↦ (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,
    Rat.cast_inv] using h

private theorem expand (he : Even N) (hd : 0 < d) (hq : q ∈ multiples N d) :
    (q.totient:ℝ)⁻¹ ≤ ((d:ℝ) * (d.totient:ℝ)⁻¹) *
      ∑ s ∈ (free N d).powerset, Article169.A77N12.weight s *
        (if d * modulus s ∣ q then (q:ℝ)⁻¹ else 0) := by
  obtain ⟨hq0,hdq⟩ := mem_filter.mp hq
  have hqp : 0 < q := (mem_Icc.mp (mem_filter.mp hq0).1).1
  have hs : d.primeFactors ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨hp,hdp,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp,hdp.trans hdq,hqp.ne'⟩
  let t := q.primeFactors \ d.primeFactors
  have hsub : t ⊆ free N d := by
    intro p hp
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨q,hq0,(mem_sdiff.mp hp).1⟩,(mem_sdiff.mp hp).2⟩
  have hphi : (q.totient:ℝ) =
      ((q:ℝ) * (∏ p ∈ t, (1-(p:ℝ)⁻¹))) * ((d.totient:ℝ) / d) := by
    rw [phi_id,phi_id,mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 0),
      mul_assoc,prod_sdiff hs]
  have hf : (∏ p ∈ t, (1 - (p:ℝ)⁻¹))⁻¹ =
      ∏ p ∈ t, (1 + Article169.A77N12.factor p) := by
    rw [← prod_inv_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    have hp1 : (1:ℝ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).one_lt
    have hp0 := zero_lt_one.trans hp1
    have hp2 : 0 < (p:ℝ)-1 := by linarith
    rw [show 1 - (p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp,Article169.A77N12.factor]
    field_simp
    ring
  rw [hphi,mul_inv_rev,inv_div,div_eq_mul_inv,mul_inv_rev,hf,prod_one_add,sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hsub)
    (fun u hu _ ↦ mul_nonneg (weight_nn he hu) (ite_nonneg (by positivity) le_rfl)))
  refine sum_le_sum fun u hu ↦ ?_
  have hc : d.Coprime (modulus u) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    obtain ⟨hpq,hpd⟩ := mem_sdiff.mp (mem_powerset.mp hu hp)
    have hpr := Nat.prime_of_mem_primeFactors hpq
    exact (hpr.coprime_iff_not_dvd.mpr fun h =>
      hpd (Nat.mem_primeFactors.mpr ⟨hpr,h,hd.ne'⟩)).symm
  have hdiv : modulus u ∣ q := dvd_trans (prod_dvd_prod_of_subset _ _ (fun p ↦ p)
    ((mem_powerset.mp hu).trans sdiff_subset)) (Nat.prod_primeFactors_dvd q)
  rw [ite_eq_left (hc.mul_dvd_of_dvd_of_dvd hdq hdiv)]
  exact le_rfl

def weighted (N : ℕ) (s : Finset ℕ) :=
  ∑ q ∈ s, slope (log N) (log q) * (q.totient:ℝ)⁻¹

private theorem slope_pos (hn : threshold ≤ N) (hq : q ∈ slice N) :
    0 ≤ slope (log N) (log q) :=
  zero_le_one.trans (Article169.A77N12.slope_facts (Sector.at_tower hn)
    (log_natCast_nonneg q) (Article169.A77N12.log_limit hn hq)).1

private theorem restricted (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) :
    weighted N (multiples N d) ≤ (0.443199 * log N * (d.totient:ℝ)⁻¹) *
      ∏ p ∈ free N d, Article169.A77N12.localFactor p := by
  unfold weighted
  refine (sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (expand he hd hq)
    (slope_pos hn (mem_filter.mp hq).1)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  simp only [Article169.A77N12.localFactor,prod_one_add,mul_sum]
  refine sum_le_sum fun s hs ↦ ?_
  have hm := Moment.mp (t := s) (fun p h ↦ (prime_free he p (mem_powerset.mp hs h)).1)
  have h := mul_le_mul_of_nonneg_left (Article169.A77N12.harmonic hn he (Nat.mul_pos hd hm))
    (mul_nonneg (by positivity : 0 ≤ (d:ℝ) * (d.totient:ℝ)⁻¹) (weight_nn he hs))
  refine le_trans ?_ (h.trans_eq ?_)
  · simp only [mul_ite,mul_zero]
    rw [← sum_filter, mul_sum]
    unfold multiples
    refine le_of_eq (sum_congr ?_ fun q hq ↦ ?_)
    · ext q
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,dvd_trans (dvd_mul_right d _) h.2⟩,h.2⟩⟩
    · ring
  · have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [Article169.A77N12.weight,modulus,Nat.cast_prod,prod_mul_distrib,
      prod_inv_distrib,Nat.cast_mul,mul_inv_rev]
    field_simp

theorem weighted_multiples (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) :
    weighted N (multiples N d) ≤ 0.574537 * log N * (d.totient:ℝ)⁻¹ := by
  have hl := mul_nonneg (log_natCast_nonneg N) (by positivity : 0 ≤ (d.totient:ℝ)⁻¹)
  refine (restricted hn he hd).trans ?_
  linarith only [hl,mul_le_mul_of_nonneg_left
    (Article169.A77N12.product_bound _ (prime_free (d:=d) he)) hl]

#print axioms weighted_multiples

/-- A common error for a set of moduli, charged once even for a union. -/
def remainder (N : ℕ) := (N:ℝ)/(1+log N)^136

private theorem inv_cost (hn : threshold ≤ N) (he : Even N) (hs : s ⊆ slice N) :
    2 * (N:ℝ)^(0.9999:ℝ) * log N * (∑ q ∈ s, (q:ℝ)⁻¹) ≤ remainder N := by
  have h := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (q:ℝ)⁻¹)
    hs (fun _ _ _ => by positivity)).trans (Next75A12.full_odd_cost hn he)
  have hl := log_natCast_nonneg N
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (Article169.A77N12.varying_cost hn)

/-- The varying-radius bound restricted to an arbitrary part of the actual slice. -/
theorem err_le (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N-2) (hs : s ⊆ slice N) :
    err N m s ≤ (m:ℝ) * weighted N s + 2 * remainder N := by
  have hl := log_natCast_nonneg N
  have hc : s.card ≤ capN N := by
    refine (card_le_card (show s ⊆ Icc 1 (capN N) from hs.trans (filter_subset _ _))).trans ?_
    rw [Nat.card_Icc]; omega
  unfold err
  refine (sum_le_sum fun q hq ↦ A77N12.varying_progression hn hm (hs hq)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,
    two_mul (remainder N),← add_assoc]
  exact add_le_add (add_le_add le_rfl (inv_cost hn he hs))
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans (B76N12.power_cost hn))

theorem err_multiples (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) (hm : m ≤ N-2) :
    err N m (multiples N d) ≤ 0.574537 * m * log N / d.totient + 2 * remainder N := by
  refine (err_le hn he hm (filter_subset _ _)).trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (weighted_multiples hn he hd)
    (Nat.cast_nonneg m)).trans_eq (by ring)

theorem err_tau (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) (hm : m ≤ N-2) :
    err N m (multiples N d) ≤
      0.574537 * m * log N * Weighted.tau d / d + 2 * remainder N := by
  refine (err_multiples hn he hd hm).trans (add_le_add ?_ le_rfl)
  have hl := log_natCast_nonneg N
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd),div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (H08.div_totient_le_tau hd) (by positivity)

#print axioms err_multiples
#print axioms err_tau

/-- On odd integers every proper divisor has totient at most half the
full totient. Keeping the divisor 1 exact gains almost a factor two in
the conductor test. -/
theorem odd_tau_phi (hd : 1 < d) (ho : ¬ 2 ∣ d) :
    2 * d ≤ d.divisors.card * d.totient + 2 := by
  have hp := zero_lt_one.trans hd
  have pt (k : ℕ) (hk : k ∈ d.divisors) :
      2*k.totient + (if k=1 then d.totient else 0) ≤
      d.totient + (if k=d then d.totient else 0) + (if k=1 then 2 else 0) := by
    by_cases h1 : k = 1
    · subst k
      simp [hd.ne,Nat.totient_one]
      omega
    by_cases h2 : k = d
    · simp [h2,hd.ne']
      omega
    have hkd := (Nat.mem_divisors.mp hk).1
    have hdiv : 0 < d/k := Nat.div_pos (Nat.le_of_dvd hp hkd) (Nat.pos_of_mem_divisors hk)
    have he : (d/k).totient ≠ 1 := by
      intro hh
      rcases Nat.totient_eq_one_iff.mp hh with h|h
      · have ha := Nat.mul_div_cancel' hkd
        rw [h,mul_one] at ha
        exact h2 ha
      · exact ho (h ▸ Nat.div_dvd_of_dvd hkd)
    have h3 : 2 ≤ (d/k).totient := by have := Nat.totient_pos.mpr hdiv; omega
    have h4 := Nat.totient_super_multiplicative k (d/k)
    rw [Nat.mul_div_cancel' hkd] at h4
    simp only [ite_eq_right h1,ite_eq_right h2,add_zero]
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ h3).trans h4
  have h := sum_le_sum pt
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,Nat.sum_totient] at h
  simp [Nat.mem_divisors_self d hp.ne',Nat.one_mem_divisors.mpr hp.ne'] at h
  omega

theorem visible_tau (he : Even N) (hd : 1 < d) (hq : q ∈ multiples N d) :
    2 * (d:ℝ) ≤ Weighted.tau d * d.totient + 2 := by
  have h := A76N12.down (mem_filter.mp hq).1 (mem_filter.mp hq).2
  have ho : ¬ 2 ∣ d := fun ht => Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left ht (mem_filter.mp h).2) (even_iff_two_dvd.mp he)
  unfold Weighted.tau
  exact_mod_cast odd_tau_phi hd ho

theorem err_tau_sharp (hn : threshold ≤ N) (he : Even N) (hd : 1 < d) (hm : m ≤ N-2) :
    err N m (multiples N d) ≤
      0.2872685 * m * log N * Weighted.tau d / ((d:ℝ)-1) + 2 * remainder N := by
  have h1 : (1:ℝ) < d := by exact_mod_cast hd
  have h2 : 0 < (d:ℝ)-1 := sub_pos.mpr h1
  have hl := log_natCast_nonneg N
  rcases (multiples N d).eq_empty_or_nonempty with h|⟨q,hq⟩
  · rw [err,h,sum_empty]
    unfold Weighted.tau remainder
    positivity
  have hp : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (zero_lt_one.trans hd))
  refine (err_multiples hn he (zero_lt_one.trans hd) hm).trans (add_le_add ?_ le_rfl)
  rw [div_le_div_iff₀ hp h2]
  linarith only [mul_le_mul_of_nonneg_left (visible_tau he hd hq)
    (mul_nonneg (Nat.cast_nonneg m) hl)]

/- The error term is common to any union of conductor classes.
A modulus that is a multiple of several conductors is counted once. -/
def excluded (N : ℕ) (D : Finset ℕ) := D.biUnion (multiples N)
def normal (N : ℕ) (D : Finset ℕ) := slice N \ excluded N D
def load (D : Finset ℕ) := ∑ d ∈ D, (d.totient:ℝ)⁻¹
variable {D : Finset ℕ}

theorem excluded_sub (N : ℕ) (D : Finset ℕ) : excluded N D ⊆ slice N := by
  intro q hq
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hq
  exact (mem_filter.mp hd).1

theorem normal_iff : q ∈ normal N D ↔ q ∈ slice N ∧ ∀ d ∈ D, ¬ d ∣ q := by
  simp only [normal,excluded,mem_sdiff,mem_biUnion,multiples,mem_filter]
  exact ⟨fun h => ⟨h.1,fun d hd hq => h.2 ⟨d,hd,h.1,hq⟩⟩,
    fun h => ⟨h.1,fun ⟨d,hd,_,hq⟩ => h.2 d hd hq⟩⟩

theorem split (N m : ℕ) (D : Finset ℕ) :
    discrepancy N m = err N m (normal N D) + err N m (excluded N D) :=
  (sum_sdiff (excluded_sub N D)).symm

private theorem union_bound (N : ℕ) (D : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ q ∈ slice N, 0 ≤ f q) :
    ∑ q ∈ excluded N D, f q ≤ ∑ d ∈ D, ∑ q ∈ multiples N d, f q := by
  induction D using Finset.induction_on with
  | empty => simp [excluded]
  | @insert a D ha ih =>
    have h : (∑ q ∈ multiples N a ∪ excluded N D, f q) +
        (∑ q ∈ multiples N a ∩ excluded N D, f q) =
        (∑ q ∈ multiples N a, f q) + ∑ q ∈ excluded N D, f q := sum_union_inter
    have h0 : 0 ≤ ∑ q ∈ multiples N a ∩ excluded N D, f q :=
      sum_nonneg fun q hq => hf q (excluded_sub N D (mem_inter.mp hq).2)
    rw [sum_insert ha,show excluded N (insert a D) = multiples N a ∪ excluded N D from
      by simp only [excluded,biUnion_insert]]
    linarith only [h,h0,ih]

theorem weighted_excluded (hn : threshold ≤ N) (he : Even N) (hD : ∀ d ∈ D, 0 < d) :
    weighted N (excluded N D) ≤ 0.574537 * log N * load D := by
  unfold weighted load
  rw [mul_sum]
  exact (union_bound N D _ (fun q hq => mul_nonneg (slope_pos hn hq)
    (by positivity))).trans (sum_le_sum fun d hd => weighted_multiples hn he (hD d hd))

theorem phi_excluded (hn : threshold ≤ N) (he : Even N) (hD : ∀ d ∈ D, 0 < d) :
    ∑ q ∈ excluded N D, (q.totient:ℝ)⁻¹ ≤ 0.324021 * log N * load D := by
  unfold load
  rw [mul_sum]
  exact (union_bound N D _ (fun _ _ => by positivity)).trans
    (sum_le_sum fun d hd => A78N12.multiple_phi hn he (hD d hd))

theorem err_excluded (hn : threshold ≤ N) (he : Even N) (hD : ∀ d ∈ D, 0 < d)
    (hm : m ≤ N-2) :
    err N m (excluded N D) ≤ 0.574537 * m * log N * load D + 2 * remainder N := by
  refine (err_le hn he hm (excluded_sub N D)).trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (weighted_excluded hn he hD)
    (Nat.cast_nonneg m)).trans_eq (by ring)

#print axioms err_tau_sharp
#print axioms err_excluded

/-- One common tail at every prefix. -/
theorem tiny (hn : threshold ≤ N) :
    2 * remainder N ≤ (1/10^30:ℝ) * N / log N := by
  have hl := K15.huge hn
  have hp : 0 < log N := by linarith only [hl]
  have hb : (10:ℝ)^30*2 * log N ≤ (1+log N)^136 := by
    refine le_trans (b := (1+log N)^2) ?_ (pow_le_pow_right₀ (by linarith) (by decide))
    rw [sq]
    exact mul_le_mul (by linarith only [hl]) (by linarith only [hl]) hp.le (by positivity)
  unfold remainder
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg N)]

theorem family_rate (hn : threshold ≤ N) (he : Even N)
    (hD : ∀ d ∈ D, 0 < d) (hm : m ≤ N-2) {w : ℝ} (hw : load D * log N ^ 2 ≤ w) :
    err N m (excluded N D) ≤ (0.574537*w+1/10^30) * N / log N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hN : (m:ℝ) ≤ N := Nat.cast_le.mpr (hm.trans (Nat.sub_le _ _))
  have hd : 0 ≤ load D := sum_nonneg fun _ _ => by positivity
  refine (err_excluded hn he hD hm).trans ?_
  rw [add_mul,add_div]
  refine add_le_add ?_ (tiny hn)
  rw [le_div_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_right hN (mul_nonneg hd (sq_nonneg (log N)))]

/-- For K ≥ 1, d/τ(d) ≥ K (log N)^2 suffices. The coefficient is
half the varying-radius constant up to 10⁻⁸. No coprimality hypothesis
on the conductor is required. -/
theorem conductor_rate (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    {K : ℝ} (hK : 1 ≤ K) (h : K * Weighted.tau d * log N^2 ≤ d) (hm : m ≤ N-2) :
    err N m (multiples N d) ≤ (0.28726851/K+1/10^30) * N / log N := by
  have hl := K15.huge hn
  have hp : 0 < log N := by linarith only [hl]
  have ht : 1 ≤ Weighted.tau d := by
    unfold Weighted.tau
    exact_mod_cast (show 1 ≤ d.divisors.card from card_pos.mpr ⟨d,Nat.mem_divisors_self d hd.ne'⟩)
  have hhuge : (10:ℝ)^30 ≤ d :=
    le_trans (b := K * Weighted.tau d * log N ^ 2)
      ((show (10:ℝ)^30 ≤ log N ^ 2 by
        nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) hp.le]).trans
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hK ht))) h
  have h1 : (1:ℝ) < d := by linarith only [hhuge]
  have hK0 := zero_lt_one.trans_le hK
  have hN : (m:ℝ) ≤ N := Nat.cast_le.mpr (hm.trans (Nat.sub_le _ _))
  have hmain : 0.2872685 * (m:ℝ) * log N * Weighted.tau d / ((d:ℝ)-1) ≤
      0.28726851/K*N / log N := by
    have hh : 0.2872685 * (K * Weighted.tau d * log N^2) ≤ 0.28726851*((d:ℝ)-1) :=
      by linarith only [h,hhuge]
    have hh' := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg m)
    have hb := mul_le_mul_of_nonneg_right hN (sub_nonneg.mpr h1.le)
    have hd1 := sub_pos.mpr h1
    field_simp
    linarith only [hh',hb]
  refine (err_tau_sharp hn he (by exact_mod_cast h1) hm).trans ?_
  rw [add_mul,add_div]
  exact add_le_add hmain (tiny hn)

theorem conductor30 (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (h : 30 * Weighted.tau d * log N^2 ≤ d) (hm : m ≤ N-2) :
    err N m (multiples N d) ≤ 0.009575618 * N / log N :=
  (conductor_rate hn he hd (by norm_num) h hm).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (Nat.cast_nonneg N)) (log_natCast_nonneg N))

theorem conductor15 (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (h : 15 * Weighted.tau d * log N^2 ≤ d) (hm : m ≤ N-2) :
    err N m (multiples N d) ≤ 0.019151235 * N / log N :=
  (conductor_rate hn he hd (by norm_num) h hm).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (Nat.cast_nonneg N)) (log_natCast_nonneg N))

def away (N d : ℕ) := (slice N).filter fun q => ¬ d ∣ q

theorem split_one (N m d : ℕ) :
    discrepancy N m = err N m (away N d) + err N m (multiples N d) := by
  rw [add_comm]
  exact (sum_filter_add_sum_filter_not (slice N) (fun q => d ∣ q) (Prefix54.err N m)).symm

theorem endpoint30 (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (h : 30 * Weighted.tau d * log N^2 ≤ d) :
    discrepancy N (N-2) ≤ err N (N-2) (away N d) + 0.009575618 * N / log N := by
  rw [split_one N (N-2) d]
  exact add_le_add le_rfl (conductor30 hn he hd h le_rfl)

theorem to_endpoint (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (h : 30 * Weighted.tau d * log N^2 ≤ d)
    (ha : err N (N-2) (away N d) ≤ 0.010424382 * N / log N) : Nodes78.Endpoint N := by
  unfold Nodes78.Endpoint
  refine (endpoint30 hn he hd h).trans ((add_le_add ha le_rfl).trans_eq ?_)
  ring

#print axioms conductor_rate
#print axioms family_rate
#print axioms endpoint30
#print axioms to_endpoint

/- Transferring a removal estimate to the actual mesh. In particular
the last node is paid only by the endpoint estimate. -/
open Nodes78 (scale indices)

theorem scale_tiny (hn : threshold ≤ N) :
    0.02 * N / log N ≤ (1/10^30:ℝ) * N / scale N := by
  have hl := K15.huge hn
  have hp : 0 < log N := by linarith only [hl]
  have hr : √(log N) ≤ log N / 10^32 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    field_simp
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) hp.le,hp]
  have hh := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [log_sqrt hp.le] at hh
  have hb : 0.02 * scale N ≤ (1/10^30:ℝ) * log N := by
    rw [scale,log_mul (by norm_num) hp.ne']
    linarith only [hr,hh,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000)]
  rw [div_le_div_iff₀ hp (Nodes78.scale_pos hn)]
  linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg N)]

/-- This is a remaining distribution obligation, not an unconditional theorem. -/
def Outside (N : ℕ) (s : Finset ℕ) (c : ℝ) : Prop :=
  (err N (N-2) s ≤ (0.02-c) * N / log N) ∧
  ∀ k ∈ indices N, node N k < N-2 →
    err N (node N k) s ≤ (0.0004-1/10^30) * N / scale N

theorem nodes (hn : threshold ≤ N) {c : ℝ} (hc : c ≤ 0.02)
    (h : ∀ m ≤ N-2, discrepancy N m ≤ err N m s + c * N / log N)
    (ha : Outside N s c) : Nodes78.Interior N ∧ Nodes78.Endpoint N := by
  have he : Nodes78.Endpoint N := by
    unfold Nodes78.Endpoint
    refine (h (N-2) le_rfl).trans ((add_le_add ha.1 le_rfl).trans_eq ?_)
    ring
  refine ⟨?_,he⟩
  intro k hk
  have hb : node N k ≤ N-2 := min_le_left _ _
  rcases hb.eq_or_lt with hk'|hk'
  · rw [hk']
    exact le_trans he (Nodes78.threshold_compare hn)
  have h0 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N))
    (log_natCast_nonneg N)).trans (scale_tiny hn)
  refine (h _ hb).trans ((add_le_add (ha.2 k hk hk') h0).trans_eq ?_)
  ring

theorem family_nodes (hn : threshold ≤ N) (he : Even N)
    (hD : ∀ d ∈ D, 0 < d) {w : ℝ} (hw : load D * log N^2 ≤ w)
    (hw' : 0.574537*w + 1/10^30 ≤ 0.02)
    (ha : Outside N (normal N D) (0.574537*w + 1/10^30)) :
    Nodes78.Interior N ∧ Nodes78.Endpoint N := by
  refine nodes hn hw' ?_ ha
  intro m hm
  rw [split N m D]
  exact add_le_add le_rfl (family_rate hn he hD hm hw)

theorem conductor_nodes (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    {K : ℝ} (hK : 14.364 ≤ K) (h : K * Weighted.tau d * log N^2 ≤ d)
    (ha : Outside N (away N d) (0.28726851/K+1/10^30)) :
    Nodes78.Interior N ∧ Nodes78.Endpoint N := by
  have hk0 : 0 < K := by linarith
  have hc : 0.28726851/K+1/10^30 ≤ 0.02 := by
    rw [← le_sub_iff_add_le,div_le_iff₀ hk0]
    linarith only [hK]
  refine nodes hn hc ?_ ha
  intro m hm
  rw [split_one N m d]
  exact add_le_add le_rfl (conductor_rate hn he hd (by linarith only [hK]) h hm)

theorem nodes30 (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (h : 30 * Weighted.tau d * log N^2 ≤ d)
    (ha : Outside N (away N d) 0.009575618) :
    Nodes78.Interior N ∧ Nodes78.Endpoint N := by
  refine nodes hn (by norm_num : (0.009575618:ℝ) ≤ 0.02) ?_ ha
  intro m hm
  rw [split_one N m d]
  exact add_le_add le_rfl (conductor30 hn he hd h hm)

theorem pooled30 (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (h : 30 * Weighted.tau d * log N^2 ≤ d)
    (ha : Outside N (away N d) 0.009575618) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  obtain ⟨hi,ht⟩ := nodes30 hn he hd h ha
  exact Nodes78.pooled hn he hi ht

theorem forced30 (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (h : 30 * Weighted.tau d * log N^2 ≤ d) (hf : ¬Joint.Pooled N 1.699998) :
    0.010424382 * N / log N < err N (N-2) (away N d) ∨
    ∃ k ∈ indices N, node N k < N-2 ∧
      (0.0004-1/10^30) * N / scale N < err N (node N k) (away N d) := by
  by_contra! hn'
  apply hf
  refine (pooled30 hn he hd h ⟨?_,hn'.2⟩).1
  rw [show (0.02:ℝ) - 0.009575618 = 0.010424382 by norm_num]
  exact hn'.1

#print axioms conductor_nodes
#print axioms family_nodes
#print axioms forced30

/- The same removal can be done after unweighting. Count the primes
themselves before using the Selberg square, so that no Abel grid or
distribution estimate is needed on excluded moduli. -/
open Kernel53 (realAP)
open A77N12 (test support density progression wide)
open private Article169.A77N12.test_prime Article169.A77N12.wide_pos
  Article169.A77N12.wide_main Article169.A77N12.wide_error
  Article169.A77N12.cn from A77N12

theorem prime_majorant (hq : 0 < q) {R : ℕ} (hR : 1 ≤ R) (N : ℕ) :
    realAP N q ≤ (N:ℝ) / q * (1 / Z13.mass density (support q R)) + (R:ℝ)^2 + R := by
  let u := (pool N).filter fun p ↦ p ≡ N [MOD q]
  have facts {p : ℕ} (h : p ∈ u) : p.Prime ∧ p ∈ progression N N q := by
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨he,hf⟩ := mem_filter.mp (mem_filter.mp ha).1
    exact ⟨hf,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hf.pos,(mem_range.mp he).le⟩,hb⟩⟩
  have hs : u.filter (fun p ↦ ¬ R < p) ⊆ Ioc 0 R := by
    intro p h
    obtain ⟨hu,hp⟩ := mem_filter.mp h
    exact mem_Ioc.mpr ⟨(facts hu).1.pos,le_of_not_gt hp⟩
  have hsm := card_le_card hs
  rw [Nat.card_Ioc,Nat.sub_zero] at hsm
  have hl : u.filter (fun p ↦ R < p) ⊆ progression N N q :=
    fun p h ↦ (facts (mem_filter.mp h).1).2
  rw [realAP,ap,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (u.card:ℝ) ≤ _
  rw [← card_filter_add_card_filter_not (s := u) (fun p ↦ R < p),Nat.cast_add]
  refine add_le_add ?_ (Nat.cast_le.mpr hsm)
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f := fun n ↦ (test q R n)^2)
    hl (fun _ _ _ ↦ sq_nonneg _)).trans (A77N12.square_bound hq hR N N))
  have he : (∑ n ∈ u.filter (fun p ↦ R < p), (test q R n)^2) =
      ∑ _ ∈ u.filter (fun p ↦ R < p), (1:ℝ) := by
    refine sum_congr rfl fun p h ↦ ?_
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    rw [Article169.A77N12.test_prime hR (facts ha).1 hb,one_pow]
  rw [he,sum_const,nsmul_eq_mul,mul_one]

theorem prime_point (hn : threshold ≤ N) (hq : q ∈ slice N) :
    |Ux17.E N q| * log N ≤
      (N:ℝ) * (slope (log N) (log q) * (q.totient:ℝ)⁻¹) +
      0.00001 * N * (q.totient:ℝ)⁻¹ +
      2 * (N:ℝ)^(0.9999:ℝ) * log N * (q:ℝ)⁻¹ := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h1 := (Article169.A77N12.slope_facts (Sector.at_tower hn)
    (log_natCast_nonneg q) (Article169.A77N12.log_limit hn hq)).1
  have hq' : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hmain := Article169.A77N12.wide_main hn hq N
  have htail := mul_le_mul_of_nonneg_right (Article169.A77N12.wide_error hn hq) hl.le
  have hup := mul_le_mul_of_nonneg_right
    (prime_majorant hq' (Article169.A77N12.wide_pos hn hq) N) hl.le
  have hx := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mp (BL01.mass_lower hn))
    (by positivity : 0 ≤ (q.totient:ℝ)⁻¹)
  have hy := mul_le_mul_of_nonneg_right ((le_div_iff₀ hl).mp (BL01.mass_le hn))
    (by positivity : 0 ≤ (q.totient:ℝ)⁻¹)
  have hp : 0 ≤ realAP N q := by
    unfold realAP ap
    exact sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  have hz := mul_nonneg hp hl.le
  have hsl := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (N:ℝ)*(q.totient:ℝ)⁻¹)
  have hnq : 0 ≤ (N:ℝ)*(q.totient:ℝ)⁻¹ := by positivity
  rw [show |Ux17.E N q| * log N = |Ux17.E N q * log N| by rw [abs_mul,abs_of_pos hl],
    Ux17.E,T04.err,abs_le]
  rw [div_eq_mul_inv (T09.X N)]
  rw [div_eq_mul_inv (N:ℝ) (q.totient:ℝ)] at hmain
  constructor
  · linarith only [hz,hy,hsl,hnq,
      show 0 ≤ 2 * (N:ℝ)^(0.9999:ℝ) * log N * (q:ℝ)⁻¹ by positivity]
  · linarith only [hup,hmain,htail,hx]

theorem prime_sum (hn : threshold ≤ N) (he : Even N) (hs : s ⊆ slice N) :
    A76N12.mass N s * log N ≤
      (N:ℝ) * weighted N s + 0.00001 * N * (∑ q ∈ s, (q.totient:ℝ)⁻¹) + remainder N := by
  rw [A76N12.mass,sum_mul]
  refine (sum_le_sum fun q hq => prime_point hn (hs hq)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  exact add_le_add le_rfl (inv_cost hn he hs)

theorem prime_excluded (hn : threshold ≤ N) (he : Even N) (hD : ∀ d ∈ D, 0 < d) :
    A76N12.mass N (excluded N D) * log N ≤
      0.57454024021 * N * log N * load D + remainder N := by
  refine (prime_sum hn he (excluded_sub N D)).trans (add_le_add ?_ le_rfl)
  linarith only [mul_le_mul_of_nonneg_left (weighted_excluded hn he hD) (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left (phi_excluded hn he hD) (Nat.cast_nonneg N)]

theorem prime_multiples (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) :
    A76N12.mass N (multiples N d) * log N ≤
      0.57454024021 * N * log N / d.totient + remainder N := by
  refine (prime_sum (s:=multiples N d) hn he (filter_subset _ _)).trans (add_le_add ?_ le_rfl)
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left (weighted_multiples hn he hd) (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left (A78N12.multiple_phi hn he hd) (Nat.cast_nonneg N)]

#print axioms prime_multiples
#print axioms prime_excluded

private theorem prime_scale (hn : threshold ≤ N) {x y : ℝ} (hy : 0 ≤ y)
    (h : x * log N ≤ y * N / log N + remainder N) :
    x ≤ ((y+1/10^30)/0.66004)*H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hb : 0 ≤ remainder N := by unfold remainder; positivity
  have hu : x * log N ≤ (y+1/10^30)*N / log N := by
    rw [add_mul,add_div]
    linarith only [h,hb,tiny hn]
  have hc := mul_le_mul_of_nonneg_right (Article169.A77N12.cn N)
    (mul_nonneg (show 0 ≤ y+1/10^30 by positivity) (Nat.cast_nonneg N))
  rw [H]
  rw [le_div_iff₀ hl] at hu
  field_simp
  linarith only [hu,hc]

theorem mass_family (hn : threshold ≤ N) (he : Even N) (hD : ∀ d ∈ D, 0 < d) :
    A76N12.mass N (excluded N D) ≤
      ((0.57454024021 * load D * log N^2 + 1/10^30) / 0.66004) * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hw : 0 ≤ load D := sum_nonneg fun _ _ => by positivity
  refine prime_scale hn (by positivity) ((prime_excluded hn he hD).trans_eq ?_)
  congr 1
  field_simp

theorem mass_conductor (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    {K : ℝ} (hK : 1 ≤ K) (h : K * Weighted.tau d * log N^2 ≤ d) :
    A76N12.mass N (multiples N d) ≤ (0.435235/K + 1/10^29)*H N := by
  have hl := K15.huge hn
  have hp : 0 < log N := by linarith only [hl]
  have hH := P13.hpos (above hn)
  have hk := zero_lt_one.trans_le hK
  rcases (multiples N d).eq_empty_or_nonempty with hem|⟨q,hq⟩
  · rw [A76N12.mass,hem,sum_empty]
    positivity
  have ht : 1 ≤ Weighted.tau d := by
    unfold Weighted.tau
    exact_mod_cast (show 1 ≤ d.divisors.card from card_pos.mpr ⟨d,Nat.mem_divisors_self d hd.ne'⟩)
  have hhuge : (10:ℝ)^30 ≤ d :=
    le_trans (b := K * Weighted.tau d * log N ^ 2)
      ((show (10:ℝ)^30 ≤ log N ^ 2 by
        nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) hp.le]).trans
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hK ht))) h
  have h1 : (1:ℝ) < d := by linarith only [hhuge]
  have hφ : 0.57454024021 * K * log N^2 ≤ 0.287271 * d.totient := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ht)
    linarith only [visible_tau he (by exact_mod_cast h1) hq,h,hhuge]
  have hmain : 0.57454024021 * N * log N / d.totient ≤ 0.287271/K * N / log N := by
    have htp : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hφ (Nat.cast_nonneg N)]
  have hh := (prime_multiples hn he hd).trans (add_le_add hmain le_rfl)
  refine (prime_scale hn (by positivity) hh).trans (mul_le_mul_of_nonneg_right ?_ hH.le)
  field_simp
  linarith only [hk]

theorem total_split (N d : ℕ) :
    totalErr N = A76N12.mass N (away N d) + A76N12.mass N (multiples N d) := by
  rw [add_comm]
  exact (sum_filter_add_sum_filter_not (slice N) (fun q => d ∣ q) (fun q => |Ux17.E N q|)).symm

theorem total30 (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (h : 30 * Weighted.tau d * log N^2 ≤ d) :
    totalErr N ≤ A76N12.mass N (away N d) + 0.014508 * H N := by
  rw [total_split N d]
  exact add_le_add le_rfl ((mass_conductor hn he hd (by norm_num) h).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le))

theorem total1338 (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (h : 13.38 * Weighted.tau d * log N^2 ≤ d) :
    totalErr N ≤ A76N12.mass N (away N d) + 0.03253 * H N := by
  rw [total_split N d]
  exact add_le_add le_rfl ((mass_conductor hn he hd (by norm_num) h).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le))

theorem pooled_of_mass30 (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (h : 30 * Weighted.tau d * log N^2 ≤ d)
    (ha : A76N12.mass N (away N d) ≤ 0.01802805593243869 * H N) :
    Joint.Pooled N 1.699998 := by
  apply Effective78.pooled_of_error hn he
  linarith only [total30 hn he hd h,ha]

#print axioms mass_conductor
#print axioms mass_family
#print axioms total30
#print axioms total1338
#print axioms pooled_of_mass30

/-- Direct lower bound with the d-multiples eliminated. Both net terms
and the contribution from the other moduli remain explicit. -/
theorem count30 (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (h : 30 * Weighted.tau d * log N^2 ≤ d) :
    0.01018035193186996 * H N + 5.53573939858681188 * (H N / log N) +
      A78N09.credit N - A78N09.net N - 4.475 * A76N12.mass N (away N d) -
      Cover78.net N < (Article169.D b170 N:ℝ) := by
  linarith only [Effective78.other_count hn he, total30 hn he hd h]

#print axioms odd_tau_phi
#print axioms nodes30
#print axioms pooled30
#print axioms count30

end Article169.A79N05
