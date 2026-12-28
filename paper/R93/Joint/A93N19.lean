import Pooled92
import A92N03
import A92N13
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.A93N19
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09 (edge refund)
open A90N09.Joint
open Product86 (exceptionSet)
open A92N03 (inside strip genuine)
open Sift
variable {N : ℕ}
open Wider51 LeanLab.PNTPort BV Charge55
open C86N05 (rem)
open A90N09.Joint (weight)
attribute [local irreducible] Mertens52.start Mertens52.eps

/-- Euler contribution of all nonempty small prime patterns. -/
def extra (N : ℕ) : ℝ :=
  ∑ U ∈ (cutPrimes N).powerset.erase ∅, prob N ∅ U * payoff N U

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N :=
  sum_nonneg fun U hu ↦ mul_nonneg (prob_nonneg he (mem_erase.mp hu).2)
    (payoff_nonneg hn U)

theorem decompose (hn : threshold ≤ N) :
    mass N = Q11.density (cutPrimes N) + extra N := by
  rw [mass_avg hn, ← add_sum_erase _ _ (show (∅ : Finset ℕ) ∈
    (cutPrimes N).powerset from mem_powerset.mpr (empty_subset _)),payoff_empty,mul_one]
  simp [extra,prob,absent,Decomp.gShift,Q11.density]

theorem base (hn : threshold ≤ N) (he : Even N) :
    6.737513802802622037 * CN N / log N ≤ Q11.density (cutPrimes N) := by
  have h := D89N01.Density.density hn he
  have hc : Q11.density (small N ordinary) * (100 / 1149) ≤
      (1 + Mertens52.eps) * (Q11.density (small N 0.16666666666666666666) *
      0.16666666666666666666) :=
    S17.density_compare hn (a := ordinary) (c := 0.16666666666666666666)
      (by norm_num [ordinary]) (by norm_num [ordinary])
  have hs := (positive_density he 0.16666666666666666666).le
  have herr : 25000 * Mertens52.eps ≤ 1 / 10^30 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 30 ≤ 9995))
  have hl := mul_le_mul_of_nonneg_right herr hs
  unfold cutPrimes
  rw [mul_div_assoc] at h ⊢
  linarith only [h,hc,hs,hl]

theorem small_cost (S T : Finset ℕ) (hn : threshold ≤ N) (he : Even N) :
    |Flex.retained S T N| ≤ (8.000000000000000015 * (1/10^40) * CN N / log N) *
      (A88N05.region S T N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · simp only [Flex.retained,h,inter_empty,sum_empty,abs_zero]; positivity
  obtain ⟨hp,t,ht⟩ := mem_filter.mp h
  rw [Flex.retained,Product86.single hn ht,
    inter_eq_right.mpr (singleton_subset_iff.mpr hp),sum_singleton,abs_mul]
  exact mul_le_mul (exceptional_mass hn he (Page81.large hn ht))
    (A88N05.proj_le S T N p) (abs_nonneg _) (by positivity)

theorem total_lower (S T : Finset ℕ) (hn : threshold ≤ N) (he : Even N)
    (hb : A88N05.PrimeBand T N) (hr : S ⊆ Ioc (Product85.w N) N)
    (hc : Flex.Compatible S T N) :
    (6.737513802802622036 * CN N / log N + extra N) * (A88N05.region S T N).card ≤
      (∑ p ∈ A88N05.region S T N, payment N (weight N) p) + H N / 10^241 := by
  have h : (∑ q ∈ moduli N, weight N q * A88N05.corrected S T N (exceptionSet N) q) ≤
      (∑ p ∈ A88N05.region S T N, payment N (weight N) p) + H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl (Flex.distribution S T hn hb hr hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change _ ≤ ((A88N05.onAP S T N q).card:ℝ) * weight N q + _
    rw [← abs_mul]
    linarith only [neg_le_abs (weight N q * (((A88N05.onAP S T N q).card:ℝ) -
      A88N05.corrected S T N (exceptionSet N) q))]
  rw [Flex.collect,decompose hn] at h
  have hj := (abs_le.mp (small_cost S T hn he)).1
  have hk : 6.737513802802622036 * CN N / log N +
      8.000000000000000015 * (1/10^40) * CN N / log N ≤ Q11.density (cutPrimes N) := by
    refine le_trans ?_ (base hn he)
    rw [← add_div,← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (by linarith only [Sector.cn N])) (log_natCast_nonneg N)
  linarith only [h,hj,mul_le_mul_of_nonneg_right hk
    (Nat.cast_nonneg (α:=ℝ) (A88N05.region S T N).card)]


open A88N05 (region survivors)
open A90N09.Joint (z)

theorem prime_two {S T : Finset ℕ} {x : ℕ × ℕ} (hn : threshold ≤ N)
    (hx : x ∈ survivors S T N) : payment N (weight N) x ≤ 2 := by
  obtain ⟨hr,hp⟩ := mem_filter.mp hx
  change Nat.Prime (N - x.1*x.2) at hp
  rw [Flex.payment_eq S T hn hr,wSum]
  let L := (∏ p ∈ cutPrimes N, p).divisors.filter fun d ↦ d ∣ N - x.1*x.2
  have hl : L ⊆ {1, N - x.1*x.2} := by
    intro d hd
    simpa only [mem_insert,mem_singleton] using (Nat.dvd_prime hp).mp (mem_filter.mp hd).2
  calc
    _ ≤ ∑ _ ∈ L, (1:ℝ) := sum_le_sum fun q _ ↦ (le_abs_self _).trans (unit N q)
    _ ≤ ∑ _ ∈ ({1, N - x.1*x.2} : Finset ℕ), (1:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ ↦ zero_le_one)
    _ = 2 := by
      rw [sum_insert (by simp [Ne.symm hp.ne_one]),sum_singleton]
      norm_num

def price (N : ℕ) := 6.737513802802622036 * CN N / log N + extra N
def debit (N : ℕ) (S : Finset ℕ) :=
  price N * (region S (strip N) N).card - (survivors S (strip N) N).card
def localPay (N : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ region S (strip N) N \ survivors S (strip N) N, payment N (weight N) x

theorem local_lower (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} (hs : S ⊆ strip N) :
    debit N S ≤ localPay N S + H N / 10^99 := by
  have ha : 0.41175 ≤ A92N03.inner := by norm_num [A92N03.inner]
  have hb := A88N05.band_above hn (show 0.166633 ≤ A92N03.inner by norm_num [A92N03.inner])
  have hr := hs.trans (A88N05.band_ready _ hn hb).range
  have hc : Flex.Compatible S (strip N) N :=
    fun _ h ↦ ⟨fun _ hm ↦ A90N09.units hn ha (hs hm) h,fun _ ht ↦ A90N09.units hn ha ht h⟩
  have ht := total_lower S (strip N) hn he hb hr hc
  have hu : (∑ x ∈ survivors S (strip N) N, payment N (weight N) x) ≤
      ((survivors S (strip N) N).card:ℝ) +
      ((survivors S (strip N) N).filter (fun x ↦ rem N x ≤ z N)).card := by
    rw [← sum_boole,← mul_one ((survivors S (strip N) N).card:ℝ),
      ← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · simpa only [one_add_one_eq_two] using prime_two hn hx
    · rename_i hz
      rw [add_zero,Flex.prime_eq S (strip N) hn hx (lt_of_not_ge hz)]
  have hx := sum_sdiff (f:=payment N (weight N))
    (show survivors S (strip N) N ⊆ region S (strip N) N from filter_subset _ _)
  unfold debit price localPay
  linarith only [hu,ht,hx,Flex.small_pairs S (strip N) hn hr hb,P13.hpos (above hn)]

theorem subset_local (hn : threshold ≤ N) {S : Finset ℕ} (hs : S ⊆ strip N) :
    localPay N S ≤ refund N edge := by
  have hsub : region S (strip N) N \ survivors S (strip N) N ⊆
      B90N09.box N \ B90N09.good N := by
    intro x hx
    obtain ⟨hr,hf⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hu⟩ := mem_filter.mp hr
    obtain ⟨ha,hb⟩ := mem_product.mp hy
    refine mem_sdiff.mpr ⟨A92N03.inside_sub hn
      (mem_filter.mpr ⟨mem_product.mpr ⟨hs ha,hb⟩,hu⟩),?_⟩
    exact fun h ↦ hf (mem_filter.mpr ⟨hr,(mem_filter.mp h).2⟩)
  exact sum_le_sum_of_subset_of_nonneg hsub
    (fun _ hx _ ↦ A90N09.pay_nn hn (mem_sdiff.mp hx).1)

def premium (N : ℕ) := extra N * (inside N).card

theorem premium_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ premium N :=
  mul_nonneg (extra_nn hn he) (Nat.cast_nonneg _)

theorem full (hn : threshold ≤ N) (he : Even N) :
    4.806243215935995002 * H N + premium N ≤
      2 * (B b170 N:ℝ) + localPay N (strip N) := by
  have h := local_lower hn he (Subset.refl (strip N))
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hv := mul_le_mul_of_nonneg_left (A92N03.volume hn)
    (by positivity : 0 ≤ 6.737513802802622036 * CN N / log N)
  rw [show 6.737513802802622036 * CN N / log N *
      (0.713355602171342324 * ((N:ℝ) / log N)) =
      6.737513802802622036 * 0.713355602171342324 * H N by unfold H; ring] at hv
  have hg : ((genuine N).card:ℝ) ≤ 2 * (B b170 N:ℝ) := by exact_mod_cast A92N03.genuine_cap hn
  unfold debit price at h
  unfold premium
  change (_ + extra N) * ((inside N).card:ℝ) - (genuine N).card ≤ _ at h
  linarith only [h,hv,hg,P13.hpos (above hn)]

theorem refund_floor (hn : threshold ≤ N) (he : Even N) :
    4.806243215935995002 * H N + premium N ≤
      2 * (B b170 N:ℝ) + refund N edge :=
  (full hn he).trans (add_le_add le_rfl (subset_local hn (Subset.refl (strip N))))

#print axioms local_lower
#print axioms refund_floor

/-- Fixed-first-factor deficiency, in units of one payment. -/
def row (N r : ℕ) : ℝ :=
  price N * ((inside N).filter (fun x ↦ x.1 = r)).card -
    ((genuine N).filter (fun x ↦ x.1 = r)).card

def shortfall (N : ℕ) := ∑ r ∈ strip N, max 0 (row N r)
def surplus (N : ℕ) := ∑ r ∈ strip N, max 0 (-row N r)

theorem rows_eq {S : Finset ℕ} (hs : S ⊆ strip N) :
    ∑ r ∈ S, row N r = debit N S := by
  have hi : (inside N).filter (fun x ↦ x.1 ∈ S) = region S (strip N) N := by
    ext x
    simp only [A92N03.inside,region,mem_filter,mem_product]
    exact ⟨fun ⟨⟨⟨_,ht⟩,hu⟩,hr⟩ ↦ ⟨⟨hr,ht⟩,hu⟩,
      fun ⟨⟨hr,ht⟩,hu⟩ ↦ ⟨⟨⟨hs hr,ht⟩,hu⟩,hr⟩⟩
  have hg : (genuine N).filter (fun x ↦ x.1 ∈ S) = survivors S (strip N) N := by
    change ((inside N).filter _).filter _ = (region S (strip N) N).filter _
    rw [filter_comm,hi]
  unfold row debit
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,
    sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter,hi,hg]

theorem net (N : ℕ) : shortfall N - surplus N = debit N (strip N) := by
  rw [shortfall,surplus,← sum_sub_distrib,← rows_eq (Subset.refl (strip N))]
  refine sum_congr rfl fun r _ ↦ ?_
  rcases le_total 0 (row N r) with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]

/-- The first factor may be selected after observing all prime counts.
Only one distribution error is charged for the whole positive part. -/
theorem refund_shortfall (hn : threshold ≤ N) (he : Even N) :
    shortfall N ≤ refund N edge + H N / 10^99 := by
  let S := (strip N).filter (fun r ↦ 0 ≤ row N r)
  have hs : S ⊆ strip N := filter_subset _ _
  have h : shortfall N = debit N S := by
    rw [← rows_eq hs,shortfall]
    unfold S
    rw [sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  rw [h]
  exact (local_lower hn he hs).trans (add_le_add (subset_local hn hs) le_rfl)

theorem surplus_nn (N : ℕ) : 0 ≤ surplus N := sum_nonneg fun _ _ ↦ le_max_left _ _

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    4.806243215935995002 * H N + premium N + surplus N ≤
      2 * (B b170 N:ℝ) + refund N edge := by
  have h := net N
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hv := mul_le_mul_of_nonneg_left (A92N03.volume hn)
    (by positivity : 0 ≤ 6.737513802802622036 * CN N / log N)
  rw [show 6.737513802802622036 * CN N / log N *
      (0.713355602171342324 * ((N:ℝ) / log N)) =
      6.737513802802622036 * 0.713355602171342324 * H N by unfold H; ring] at hv
  have hg : ((genuine N).card:ℝ) ≤ 2 * (B b170 N:ℝ) := by exact_mod_cast A92N03.genuine_cap hn
  unfold debit price at h
  unfold premium
  change _ = (_ + extra N) * ((inside N).card:ℝ) - (genuine N).card at h
  linarith only [h,hv,hg,P13.hpos (above hn),refund_shortfall hn he]

theorem pressure (hn : threshold ≤ N) (he : Even N) :
    premium N + surplus N ≤ 0.900601601434743606 * H N := by
  linarith only [sharp hn he,A90N09.bad_bound hn he]

theorem trade (hn : threshold ≤ N) (he : Even N) :
    2.406243215935995002 * H N + premium N + surplus N ≤ refund N edge ∨
      1.2 * H N < (B b170 N:ℝ) := by
  rcases lt_or_ge (1.2 * H N) (B b170 N:ℝ) with h|h
  · exact .inr h
  exact .inl (by linarith only [sharp hn he,h])

#print axioms refund_shortfall
#print axioms sharp
#print axioms pressure
#print axioms trade

/-- Rough nonsurvivors already paid for on the interior. -/
def occupied (N r : ℕ) :=
  ∑ x ∈ (inside N \ genuine N).filter (fun x ↦ x.1 = r), B90N03.test N x

def residual (N : ℕ) :=
  ∑ r ∈ strip N, max 0 (row N r - occupied N r)

def certified (N : ℕ) := B90N03.negative N + B90N03.falsePlus N + residual N

theorem failed_filter {S : Finset ℕ} (hs : S ⊆ strip N) :
    (inside N \ genuine N).filter (fun x ↦ x.1 ∈ S) =
      region S (strip N) N \ survivors S (strip N) N := by
  ext x
  simp only [A92N03.genuine,A92N03.inside,survivors,region,mem_filter,mem_sdiff,mem_product]
  constructor
  · rintro ⟨⟨⟨⟨hl,hr⟩,hu⟩,hn⟩,hm⟩
    exact ⟨⟨⟨hm,hr⟩,hu⟩,fun h ↦ hn ⟨⟨⟨hl,hr⟩,hu⟩,h.2⟩⟩
  rintro ⟨⟨⟨hm,hr⟩,hu⟩,hn⟩
  exact ⟨⟨⟨⟨hs hm,hr⟩,hu⟩,fun h ↦ hn ⟨⟨⟨hm,hr⟩,hu⟩,h.2⟩⟩,hm⟩

theorem occupied_sum {S : Finset ℕ} (hs : S ⊆ strip N) :
    ∑ r ∈ S, occupied N r =
      ∑ x ∈ region S (strip N) N \ survivors S (strip N) N, B90N03.test N x := by
  rw [← failed_filter hs]
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=S)
    (fun _ hx ↦ (mem_filter.mp hx).2) (B90N03.test N))
  refine sum_congr rfl fun r hr ↦ sum_congr ?_ (fun _ _ ↦ rfl)
  ext x
  simp only [mem_filter]
  exact ⟨fun h ↦ ⟨⟨h.1,h.2.symm ▸ hr⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩

theorem unused_local (hn : threshold ≤ N) {S : Finset ℕ} (hs : S ⊆ strip N) :
    localPay N S - (∑ r ∈ S, occupied N r) ≤ B90N03.unused N := by
  have hsub : region S (strip N) N \ survivors S (strip N) N ⊆ B90N03.failed N := by
    rw [← failed_filter hs]
    intro x hx
    obtain ⟨hr,hf⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    exact mem_sdiff.mpr ⟨A92N03.inside_sub hn hr,
      fun h ↦ hf (mem_filter.mpr ⟨hr,(mem_filter.mp h).2⟩)⟩
  rw [occupied_sum hs,B90N03.unused,B90N03.split_mass,localPay,← sum_sub_distrib]
  change _ ≤ (∑ x ∈ B90N03.failed N, payment N (weight N) x) - _
  rw [← sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg hsub fun _ hx _ ↦
    sub_nonneg.mpr (Flex.dominates _ _ hn (mem_sdiff.mp hx).1)

/-- The rowwise excess can be added to *all* old rough charges without overlap. -/
theorem residual_le (hn : threshold ≤ N) (he : Even N) :
    residual N ≤ B90N03.unused N + H N / 10^99 := by
  let S := (strip N).filter (fun r ↦ 0 ≤ row N r - occupied N r)
  have hs : S ⊆ strip N := filter_subset _ _
  have h : residual N = ∑ r ∈ S, (row N r - occupied N r) := by
    unfold S residual
    rw [sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  rw [h,sum_sub_distrib,rows_eq hs]
  linarith only [local_lower hn he hs,unused_local hn hs]

theorem certified_le (hn : threshold ≤ N) (he : Even N) :
    certified N ≤ refund N edge + H N / 10^99 := by
  have h := residual_le hn he
  unfold B90N03.unused at h
  unfold certified
  linarith only [h]

theorem fail (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    certified N + 2 * A92N13.gain N <
      4.177733509579968608 * H N + H N / 10^99 := by
  linarith only [(A92N13.forced hn he hd).1,A90N09.bad_bound hn he,certified_le hn he]

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : 4.177733509579968608 * H N + H N / 10^99 ≤ certified N + 2 * A92N13.gain N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  lt_of_not_ge fun hd ↦ (fail hn he hd).not_ge h

#print axioms residual_le
#print axioms certified_le
#print axioms fail
#print axioms sufficient

open A90N09.Coupled (band)
open B90N09 (box good primeMass rough)

/-- Absolute comparison with the Euler main term, on the original support. -/
theorem exact_total (hn : threshold ≤ N) (he : Even N) :
    |(∑ x ∈ box N, payment N (weight N) x) - mass N * (box N).card| ≤ H N / 10^38 := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have hc : Flex.Compatible (band N) (band N) N :=
    fun _ h ↦ ⟨fun _ hm ↦ A90N09.units hn ha hm h,fun _ ht ↦ A90N09.units hn ha ht h⟩
  have h : |(∑ x ∈ box N, payment N (weight N) x) -
      ∑ q ∈ moduli N, weight N q * A88N05.corrected (band N) (band N) N (exceptionSet N) q|
      ≤ H N / 10^241 := by
    unfold payment
    rw [sum_comm,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (Flex.distribution (band N) (band N) hn hb hr hc he))
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change |((A88N05.onAP (band N) (band N) N q).card:ℝ) * weight N q - _| ≤ _
    rw [mul_comm _ (weight N q),← mul_sub,abs_mul]
  rw [Flex.collect] at h
  have hu : ((box N).card:ℝ) ≤ (N:ℝ) / log N := by
    have ht : 90/log N ≤ 90/10^40 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
    refine (C89N05.region_card hn ha (by norm_num [edge])).trans ?_
    exact mul_le_of_le_one_left (by positivity) (by linarith only [ht,A90N09.edge_log])
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hs := (small_cost (band N) (band N) hn he).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [show 8.000000000000000015 * (1/10^40) * CN N / log N * ((N:ℝ)/log N) =
    8.000000000000000015 * (1/10^40) * H N by unfold H; ring] at hs
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨s₁,s₂⟩ := abs_le.mp hs
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,s₁,s₂,P13.hpos (above hn)]

theorem prime_paid (hn : threshold ≤ N) :
    |(∑ x ∈ good N, payment N (weight N) x) - primeMass N| ≤ H N / 10^98 := by
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have h := Flex.small_pairs _ _ hn hr hb
  have ht : (∑ x ∈ good N, payment N (weight N) x) ≤
      2 * ((good N).filter fun x ↦ rem N x ≤ z N).card + primeMass N := by
    unfold primeMass
    rw [← sum_boole,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · rw [mul_one]
      exact (prime_two hn hx).trans (le_add_of_nonneg_right (B90N09.rough_nn _ _))
    · rename_i hz
      have hpr := (mem_filter.mp hx).2
      rw [mul_zero,zero_add,Flex.prime_eq _ _ hn hx (lt_of_not_ge hz)]
      unfold rough siftInd
      refine le_of_eq (ite_eq_left ?_).symm
      intro p hp hd
      apply hz
      rw [← (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ p hp) hpr).mp hd]
      exact Nat.le_floor (S10.small_lt_z hn hp).le
  have hl : primeMass N ≤ ∑ x ∈ good N, payment N (weight N) x :=
    sum_le_sum fun _ hx ↦ Flex.dominates _ _ hn (mem_filter.mp hx).1
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [ht,h,P13.hpos (above hn)]

theorem sandwich (hn : threshold ≤ N) (he : Even N) :
    |refund N edge + 2 * (B b170 N:ℝ) - mass N * (box N).card| ≤ 6.421e-18 * H N := by
  have h := exact_total hn he
  rw [← sum_sdiff (f:=payment N (weight N)) (show good N ⊆ box N from filter_subset _ _)] at h
  change |refund N edge + (∑ x ∈ good N, payment N (weight N) x) - _| ≤ _ at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨s₁,s₂⟩ := abs_le.mp (prime_paid hn)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,s₁,s₂,B90N09.prime_lower hn,
    A92N03.prime_ceiling hn he,P13.hpos (above hn)]

#print axioms exact_total
#print axioms prime_paid
#print axioms sandwich

/-- The part of the old rough-sieve slack that must already be paid
by the nonrough upper-sieve excess. -/
theorem unused_forced (hn : threshold ≤ N) (he : Even N) :
    B90N09.slack N + premium N + surplus N ≤
      B90N03.unused N + 0.900601601434743606 * H N := by
  have h : B90N09.mass N = B90N03.negative N + B90N03.falsePlus N + primeMass N :=
    B90N03.rough_eq N
  unfold B90N09.slack B90N03.unused
  linarith only [sharp hn he,h,B90N09.prime_lower hn,P13.hpos (above hn)]

/-- The local certificate can also be compared with the actual Euler
main term rather than its numerical ceiling. -/
theorem local_margin (hn : threshold ≤ N) (he : Even N) :
    0.764559093153385 * H N + A92N13.gain N +
      (certified N - mass N * (box N).card - 6.422e-18 * H N) / 2 <
        (D b170 N:ℝ) := by
  have h := A92N13.signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,certified_le hn he,(abs_le.mp (sandwich hn he)).2,P13.hpos (above hn)]

theorem local_target (hn : threshold ≤ N) (he : Even N)
    (h : mass N * (box N).card ≤
      certified N + 2 * A92N13.gain N + 1.529111307790769993578 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [local_margin hn he,h]

#print axioms premium_nn
#print axioms surplus_nn
#print axioms unused_forced
#print axioms local_margin
#print axioms local_target
end Article169.A93N19
