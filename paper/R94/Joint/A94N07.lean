import Overlap93
import A93N07

/-! Switch the outer shell to the distinct prime remainders in R93.07. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A94N07
open Finset Real
open A93N11 (outer mid strip shell excess)
open A93N07 (gain doubleRows singleRows)
open A92N01 (outputs missed)
open A88N05 (region survivors)
open A90N09.Joint (cutPrimes)
open A90N18 (Y)
open C86N05 (rem)
variable {N p r q : ℕ}
open A88N05 (abovePrimes)
open GoldbachBelowTwo.Lower170 (siftInd)

/-- Each r in base is smaller than every q in mid. -/
def base (N : ℕ) := abovePrimes N Y \ mid N
def extra (N : ℕ) := base N \ strip N
def box (N : ℕ) (S : Finset ℕ) := region S (mid N) N
def primePairs (N : ℕ) (S : Finset ℕ) := survivors S (mid N) N
open A90N09.Joint (payment radius)
open B90N03.Lower (lw)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire

def L (N : ℕ) := B90N03.Lower.mass N - (1/10^12) * CN N / log N
def debit (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  if (rem N x).Prime then 0 else B90N03.test N x
def slack (N : ℕ) (x : ℕ × ℕ) := B90N03.test N x - payment N (lw N) x
def charge (N : ℕ) (x : ℕ × ℕ) := debit N x - slack N x

open private Article169.R70A08.c_lower from R70A08
attribute [local irreducible] Mertens52.eps

private theorem log_floor : 0.69314718055994530941723212145 ≤ log (2:ℝ) := by
  have h := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 30
  rw [show ((1:ℝ)+1/3)/(1-1/3) = 2 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [h]

theorem factor_floor (hn : threshold ≤ N) :
    0.823030216593976960159 ≤ Kernel53.factor false N 0.16666666666666666666 (radius N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hp := zero_lt_one.trans hN
  have hs : log (Kernel53.level N 0.16666666666666666666 (radius N)) /
      log (Core53.z N 0.16666666666666666666) = 3 := by
    rw [A90N09.Joint.level_eq hn,radius,Core53.z,log_rpow hp,log_rpow hp,
      mul_div_mul_right _ _ (log_pos hN).ne']
    norm_num
  have hc := mul_le_mul Article169.R70A08.c_lower log_floor (by norm_num) cBuchstab_pos.le
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hs]
  rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num),show (3:ℝ)-1=2 by norm_num]
  have herr : 25000 * Mertens52.eps ≤ 1 / 10^25 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 25 ≤ 9995))
  linarith only [herr,hc]

theorem floor (hn : threshold ≤ N) (he : Even N) :
    5.54517744442455138809 * CN N / log N ≤ L N := by
  have h := (BL05.lower_density hn he (by norm_num : (0:ℝ) < 0.16666666666666666666)
    (radius N)).1
  have hs := (Sift.positive_density he 0.16666666666666666666).le
  have hf := mul_le_mul_of_nonneg_right (factor_floor hn) hs
  have ht := mul_le_mul_of_nonneg_left (A93N19.base hn he) (by norm_num : (0:ℝ) ≤ 0.823030216593976960159)
  have hp : 0 ≤ CN N / log N := div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg N)
  unfold L
  rw [B90N03.Lower.mass_eq hn]
  rw [mul_div_assoc] at ht
  rw [mul_div_assoc,mul_div_assoc]
  unfold cutPrimes at ht ⊢
  unfold lw
  linarith only [h,hf,ht,hp]

theorem transferred (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (ht : A88N05.PrimeBand T N) (hr : S ⊆ Ioc (Product85.w N) N)
    (hc : B90N03.Lower.Compatible S T N) :
    L N * (region S T N).card ≤
      (∑ x ∈ region S T N, payment N (lw N) x) + H N / 10^241 := by
  have h : (∑ d ∈ A90N09.Joint.moduli N, lw N d *
      A88N05.corrected S T N (Product86.exceptionSet N) d) ≤
      (∑ x ∈ region S T N, payment N (lw N) x) + H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl (B90N03.Lower.distribution S T hn ht hr hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change _ ≤ ((A88N05.onAP S T N d).card:ℝ) * lw N d + _
    rw [← abs_mul]
    linarith only [neg_le_abs (lw N d * (((A88N05.onAP S T N d).card:ℝ) -
      A88N05.corrected S T N (Product86.exceptionSet N) d))]
  rw [B90N03.Lower.collect] at h
  unfold L
  linarith only [h,(abs_le.mp (B90N03.Lower.exceptional_cost S T hn he)).1]

theorem slack_nn (hn : threshold ≤ N) {S : Finset ℕ} {x : ℕ × ℕ}
    (hx : x ∈ box N S) : 0 ≤ slack N x := by
  unfold slack
  rw [B90N03.Lower.payment_eq S (mid N) hn hx]
  exact sub_nonneg.mpr (B90N03.Lower.lower hn _)

def row (N r : ℕ) := ∑ x ∈ box N {r}, (L N - charge N x)
def positive (N : ℕ) (S : Finset ℕ) := ∑ r ∈ S, max 0 (row N r)
def clipped (N : ℕ) (S : Finset ℕ) := ∑ r ∈ S, max 0 (-row N r)

theorem strip_sub (hn : threshold ≤ N) : strip N ⊆ base N := by
  intro r hr
  obtain ⟨hr,hm⟩ := mem_sdiff.mp hr
  obtain ⟨hu,hp,h⟩ := mem_filter.mp hr
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu,hp,(rpow_le_rpow_of_exponent_le hN.le
    (by norm_num [Y] : Y ≤ 0.41175)).trans_lt h⟩,hm⟩

theorem below (hr : r ∈ base N) : (r:ℝ) ≤ (N:ℝ)^(0.41176401384:ℝ) := by
  obtain ⟨hr,hm⟩ := mem_sdiff.mp hr
  obtain ⟨hu,hp,_⟩ := mem_filter.mp hr
  exact le_of_not_gt fun h => hm (mem_filter.mpr ⟨hu,hp,h⟩)

theorem ordered (hr : r ∈ base N) (hq : q ∈ mid N) : r < q :=
  Nat.cast_lt.mp ((below hr).trans_lt (mem_filter.mp hq).2.2)

theorem sum_rows (N : ℕ) (S : Finset ℕ) :
    ∑ r ∈ S, row N r = L N * (box N S).card - ∑ x ∈ box N S, charge N x := by
  have hs : ∀ x ∈ box N S, Prod.fst x ∈ S :=
    fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1
  have h : ∑ r ∈ S, row N r = ∑ x ∈ box N S, (L N - charge N x) := by
    rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) hs]
    refine sum_congr rfl fun r hr => sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [box,region,mem_filter,mem_product,mem_singleton]
    constructor
    · rintro ⟨⟨hx,hq⟩,hu⟩
      exact ⟨⟨⟨hx.symm ▸ hr,hq⟩,hu⟩,hx⟩
    exact fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩
  rw [h,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]

theorem signed_rows (N : ℕ) (S : Finset ℕ) :
    positive N S + ∑ x ∈ box N S, charge N x =
      L N * (box N S).card + clipped N S := by
  have h : positive N S - clipped N S = ∑ r ∈ S, row N r := by
    unfold positive clipped
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rcases le_total 0 (row N r) with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]
  linarith only [h,sum_rows N S]

theorem rect_pay (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (ht : A88N05.PrimeBand T N) (hr : S ⊆ Ioc (Product85.w N) N)
    (hc : B90N03.Lower.Compatible S T N) :
    L N * (region S T N).card - (∑ x ∈ region S T N, charge N x) ≤
      ((survivors S T N).card:ℝ) + H N / 10^241 := by
  rw [sub_le_iff_le_add,add_right_comm]
  refine (transferred hn he ht hr hc).trans (add_le_add ?_ le_rfl)
  unfold survivors
  rw [← sum_boole,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  unfold charge slack debit
  by_cases h : (rem N x).Prime
  · rw [ite_eq_left h,ite_eq_left h]
    have hu : B90N03.test N x ≤ 1 := by unfold B90N03.test siftInd; split <;> norm_num
    linarith only [hu]
  rw [ite_eq_right h,ite_eq_right h]
  linarith

/-- The lower sieve allows an arbitrary subset of the smaller primes.
Only composites surviving the full cut are charged, plus the cases 0,1. -/
theorem switch_rows (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} (hs : S ⊆ base N) :
    (∑ r ∈ S, row N r) ≤ ((primePairs N S).card:ℝ) + H N / 10^241 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have ha : S ⊆ abovePrimes N Y := hs.trans sdiff_subset
  have hb := A88N05.band_above hn (show 0.166633 ≤ Y by norm_num [Y])
  have hr := ha.trans (A88N05.band_ready _ hn hb).range
  have ht : A88N05.PrimeBand (mid N) N := A88N05.band_above hn (by norm_num)
  have unit (r : ℕ) (h : r ∈ S) : ∀ q, B90N03.Lower.lw N q ≠ 0 → r.Coprime q := by
    obtain ⟨_,hp,h⟩ := mem_filter.mp (ha h)
    have hv := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) h
    rw [log_rpow (zero_lt_one.trans hN)] at hv
    exact (B90N03.Lower.eligible hn hp ((mul_le_mul_of_nonneg_right
      (by norm_num [Y] : (0.16666666666666666666:ℝ) ≤ Y) (log_pos hN).le).trans hv.le)).2
  have hc : B90N03.Lower.Compatible S (mid N) N := fun _ h =>
    ⟨fun _ hx => unit _ hx _ h,fun _ hx => B90N03.Lower.units hn
      (by norm_num : (0.41175:ℝ) ≤ 0.41176401384) hx h⟩
  rw [sum_rows]
  exact rect_pay hn he ht hr hc

/-- Take the positive part before adding rows, for one transfer error. -/
theorem switch_positive (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} (hs : S ⊆ base N) :
    positive N S ≤ ((primePairs N S).card:ℝ) + H N / 10^241 := by
  let T := S.filter fun r => 0 ≤ row N r
  have ht : T ⊆ S := filter_subset _ _
  have h : positive N S = ∑ r ∈ T, row N r := by
    unfold positive T
    rw [sum_filter]
    exact sum_congr rfl fun _ _ => max_def _ _
  rw [h]
  exact (switch_rows hn he (ht.trans hs)).trans (add_le_add (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ (filter_subset_filter _
      (product_subset_product ht (Subset.refl _)))))) le_rfl)

/-- Unique row indices throughout the union, even before sieving. -/
theorem info {S : Finset ℕ} (hs : S ⊆ base N) (h : (r,q) ∈ box N S) :
    r ∈ base N ∧ q ∈ mid N ∧ r.Prime ∧ q.Prime ∧ r < q ∧ r*q ≤ N := by
  obtain ⟨hx,hm⟩ := mem_filter.mp h
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  have hu : r ∈ base N := hs hr
  exact ⟨hu,hq,(mem_filter.mp (mem_sdiff.mp hu).1).2.1,
    (mem_filter.mp hq).2.1,ordered hu hq,hm⟩

theorem unique_rem {S : Finset ℕ} (hs : S ⊆ base N) :
    Set.InjOn (rem N) ↑(box N S) := by
  rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
  obtain ⟨_,_,ha,hb,hl,hu⟩ := info hs hx
  obtain ⟨_,_,hc,hd,hk,hv⟩ := info hs hy
  change N-a*b = N-c*d at he
  have h : a*b = c*d := by omega
  rcases A92N01.same_product ha hb hc hd h with h|h
  · exact Prod.ext h.1 h.2
  omega

def switched (N : ℕ) := (primePairs N (base N)).image (rem N)

theorem switched_card (N : ℕ) : (switched N).card = (primePairs N (base N)).card :=
  card_image_of_injOn ((unique_rem (Subset.refl (base N))).mono
    (show primePairs N (base N) ⊆ box N (base N) from filter_subset _ _))

theorem data (hn : threshold ≤ N) (hp : p ∈ switched N) :
    p ∈ missed N ∧ 1 < N-p ∧ ∀ d ∈ (N-p).primeFactors, (N:ℝ)^Y < d := by
  obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨hr,_,ha,hb,hl,hu⟩ := info (Subset.refl (base N)) hx
  have hv := ha.one_lt.trans_le (Nat.le_mul_of_pos_right a hb.pos)
  change Nat.Prime (N-a*b) at hp
  change N-a*b ∈ missed N ∧ 1 < N-(N-a*b) ∧ ∀ d ∈ (N-(N-a*b)).primeFactors, (N:ℝ)^Y < d
  rw [Nat.sub_sub_self hu]
  have hm := (mem_filter.mp (mem_sdiff.mp hr).1).2.2
  refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,
    Or.inr ⟨a,b,ha,hb,hl.le,Nat.sub_sub_self hu⟩⟩,?_⟩,hv,?_⟩
  · intro ho
    have h := (A93N07.output_data ho).2.2.2
    rw [Nat.sub_sub_self hu] at h
    have hd := h a (Nat.mem_primeFactors.mpr
      ⟨ha,dvd_mul_right _ _,(zero_lt_one.trans hv).ne'⟩)
    have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
    exact (below hr).not_gt ((rpow_le_rpow_of_exponent_le hN.le
      (by norm_num [A90N09.edge] : (0.41176401384:ℝ) ≤ A90N09.edge)).trans_lt hd)
  intro d hd
  obtain ⟨pr,h,_⟩ := Nat.mem_primeFactors.mp hd
  rcases pr.dvd_mul.mp h with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq pr ha).mp h]
    exact hm
  rw [(Nat.prime_dvd_prime_iff_eq pr hb).mp h]
  exact hm.trans (Nat.cast_lt.mpr hl)

theorem into_gain (hn : threshold ≤ N) (hp : p ∈ switched N) (hd : ¬ p ∣ N) :
    p ∈ gain N := by
  obtain ⟨hm,hv,hmin⟩ := data hn hp
  obtain ⟨ht,ho⟩ := mem_sdiff.mp hm
  obtain ⟨hpr,ht⟩ := mem_filter.mp ht
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hl (d : ℕ) (h : d ∈ (N-p).primeFactors) : Y ≤ V04.size N d := by
    have hx := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) (hmin d h)
    rw [log_rpow (zero_lt_one.trans hN)] at hx
    exact (le_div_iff₀ (log_pos hN)).mpr hx.le
  have hr : Tables.rough N (N-p) :=
    ⟨hv,fun d h => le_trans (by norm_num [Y] : (100:ℝ)/1149 ≤ Y) (hl d h)⟩
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hpr,hv,hd⟩,hr⟩,
    ?_,?_⟩,ho⟩
  · apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun d h =>
      (hl d (mem_filter.mp h).1).not_gt (mem_filter.mp h).2
  exact fun h => (mem_filter.mp (mem_filter.mp h).1).2.1 ht

/-- Complementary prime divisors lost in the old box or the enlarged
band are charged together, since all of them exceed N^Y. -/
def divisors (N : ℕ) := (switched N).filter fun p => p ∣ N

theorem joint_loss (hn : threshold ≤ N) : (divisors N).card + (A93N07.loss N).card ≤ 3 := by
  let T := divisors N ∪ A93N07.loss N
  have hd : Disjoint (divisors N) (A93N07.loss N) := disjoint_left.mpr fun p h k =>
    (mem_sdiff.mp (data hn (mem_filter.mp h).1).1).2 ((A93N07.mem_loss hn).mp k).1
  rw [← card_union_of_disjoint hd]
  change T.card ≤ 3
  have hn0 := zero_lt_one.trans (show 1 < N from above hn)
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have aux (p : ℕ) (hp : p ∈ T) : p ∈ N.primeFactors ∧ (N:ℝ)^Y < p := by
    rcases mem_union.mp hp with h|h
    · obtain ⟨hs,hd⟩ := mem_filter.mp h
      obtain ⟨hm,hv,hmin⟩ := data hn hs
      have hpr := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hm).1).1).2
      exact ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,hn0.ne'⟩,hmin p (Nat.mem_primeFactors.mpr
        ⟨hpr,Nat.dvd_sub hd (dvd_refl p),(zero_lt_one.trans hv).ne'⟩)⟩
    obtain ⟨ho,hd⟩ := (A93N07.mem_loss hn).mp h
    obtain ⟨hm,_,hv,hmin⟩ := A93N07.output_data ho
    have hpr := (mem_filter.mp hm).2
    have h := hmin p (Nat.mem_primeFactors.mpr
      ⟨hpr,Nat.dvd_sub hd (dvd_refl p),(zero_lt_one.trans hv).ne'⟩)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,hn0.ne'⟩,(rpow_le_rpow_of_exponent_le hN.le
      (by norm_num [Y,A90N09.edge] : Y ≤ A90N09.edge)).trans_lt h⟩
  have hs : T ⊆ N.primeFactors := fun p h => (aux p h).1
  have hu : (∏ p ∈ T, (p:ℝ)) ≤ N := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hn0 ((prod_dvd_prod_of_subset _ _ id hs).trans
      (Nat.prod_primeFactors_dvd N)))
  have hl : (∑ _p ∈ T, Y * log N) ≤ ∑ p ∈ T, log p := by
    refine sum_le_sum fun p h => ?_
    have hx := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) (aux p h).2
    rw [log_rpow (zero_lt_one.trans hN)] at hx
    exact hx.le
  have hp (p : ℕ) (h : p ∈ T) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (hs h)).pos
  have hx := log_le_log (Finset.prod_pos hp) hu
  rw [Real.log_prod (fun i hi => (hp i hi).ne')] at hx
  rw [sum_const,nsmul_eq_mul] at hl
  by_contra! h
  have h4 : (4:ℝ) ≤ T.card := by exact_mod_cast (show 4 ≤ T.card from h)
  unfold Y at hl
  linarith only [hl,hx,log_pos hN,mul_le_mul_of_nonneg_right h4 (log_pos hN).le]

theorem gain_bound (hn : threshold ≤ N) :
    (switched N).card + (A93N07.loss N).card ≤ (gain N).card + 3 := by
  have h : ((switched N).filter (fun p => ¬p ∣ N)) ⊆ gain N :=
    fun _ h => into_gain hn (mem_filter.mp h).1 (mem_filter.mp h).2
  have h1 := card_le_card h
  have h2 := joint_loss hn
  unfold divisors at h2
  have h3 := card_filter_add_card_filter_not (s:=switched N) (fun p => p ∣ N)
  omega

/-- Distinct, valid outputs omitted by the strict inner sieve are retained too. -/
def innerFits (N : ℕ) := outputs N ∩ A93N10.fitsRows N
def remaining (N : ℕ) := missed N \ switched N
def smallBad (N : ℕ) := missed N ∩ A90N13.badRows N

theorem small_cost (hn : threshold ≤ N) : ((smallBad N).card:ℝ) ≤ H N / 10^150 := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (Q18.card_u_le hn)
  intro p hp
  obtain ⟨hm,hb⟩ := mem_inter.mp hp
  obtain ⟨hp,hbad⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hp,le_of_not_gt fun h =>
    (mem_sdiff.mp hm).2 (A93N07.bad_output hn hp h hbad)⟩

theorem hits_sub (N : ℕ) : A93N10.hits N ⊆ innerFits N := by
  intro p hp
  obtain ⟨hr,hf⟩ := mem_inter.mp hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  exact mem_inter.mpr ⟨mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩,hf⟩

theorem fits_count (N : ℕ) :
    (missed N).card + (innerFits N).card = D b170 N + (smallBad N).card := by
  have h : outputs N \ A90N13.badRows N = innerFits N := by
    ext p
    constructor
    · intro h
      obtain ⟨ho,hb⟩ := mem_sdiff.mp h
      obtain ⟨hp,ht,_⟩ := A93N07.output_data ho
      refine mem_inter.mpr ⟨ho,mem_filter.mpr ⟨hp,?_⟩⟩
      rcases ht with h|⟨r,q,hr,hq,hl,he⟩
      · exact Or.inl h
      exact Or.inr ⟨r,q,hr,hq,hl,he,le_of_not_gt fun h =>
        hb (mem_filter.mpr ⟨hp,r,q,hr,hq,hl,he,h⟩)⟩
    intro h
    obtain ⟨ho,hf⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨ho,fun hb =>
      P01.disjoint b170 (N-p) ⟨(mem_filter.mp hf).2,(mem_filter.mp hb).2⟩⟩
  have hs : A90N13.badRows N \ outputs N = smallBad N := by
    ext p
    constructor
    · intro h
      obtain ⟨hb,ho⟩ := mem_sdiff.mp h
      obtain ⟨hp,r,q,hr,hq,hl,he,_⟩ := mem_filter.mp hb
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨hp,Or.inr ⟨r,q,hr,hq,hl,he⟩⟩,ho⟩,hb⟩
    intro h
    obtain ⟨hm,hb⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨hb,(mem_sdiff.mp hm).2⟩
  have ha := card_sdiff_add_card_inter (outputs N) (A90N13.badRows N)
  have hb := card_sdiff_add_card_inter (A90N13.badRows N) (outputs N)
  rw [h] at ha
  rw [hs,inter_comm] at hb
  have hc := (A92N01.cover N).trans (P01.split b170 N)
  change _ = D b170 N + (A90N13.badRows N).card at hc
  omega

theorem outside_count (hn : threshold ≤ N) :
    (remaining N).card + (switched N).card = (missed N).card :=
  card_sdiff_add_card_eq_card (fun _ h => (data hn h).1)

/-- Strip by strip lies in the tiny-product sector. -/
theorem strip_square (hn : threshold ≤ N) :
    ((strip N).card:ℝ) * (strip N).card ≤ (N:ℝ) / (1 + log N)^12 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have h0 := zero_lt_one.trans hN
  have hx := rpow_pos_of_pos h0 (0.41176401384:ℝ)
  have hr : strip N ⊆ Icc 1 ⌊(N:ℝ)^(0.41176401384:ℝ)⌋₊ := by
    intro r hr
    exact mem_Icc.mpr ⟨(mem_filter.mp (mem_sdiff.mp hr).1).2.1.pos,
      Nat.le_floor (below (strip_sub hn hr))⟩
  have hc := card_le_card hr
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hu := (Nat.cast_le (α:=ℝ) |>.mpr hc).trans (Nat.floor_le hx.le)
  refine (mul_self_le_mul_self (Nat.cast_nonneg _) hu).trans ?_
  change _ ≤ Sector.tiny N
  rw [← rpow_add h0,← log_le_log_iff (by positivity) (by unfold Sector.tiny; positivity),
    log_rpow h0]
  linarith only [D89N06.tiny_log_fine hn,log_pos hN]

theorem shell_volume (hn : threshold ≤ N) :
    0.000057857463983774787929049 * ((N:ℝ)/log N) ≤ ((box N (strip N)).card:ℝ) := by
  have hu : region (strip N) (outer N) N ⊆
      box N (strip N) ∪ (strip N ×ˢ strip N) := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    by_cases h : x.2 ∈ mid N
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hr,h⟩,hp⟩)
    exact mem_union_right _ (mem_product.mpr ⟨hr,mem_sdiff.mpr ⟨hq,h⟩⟩)
  have hv : (region (mid N) (strip N) N).card ≤ (box N (strip N)).card := by
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨r,q⟩ hx
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hr⟩,(Nat.mul_comm q r).trans_le hm⟩
    exact fun _ _ _ _ h => Prod.swap_injective h
  have hs : (shell N).card ≤ (box N (strip N)).card + (strip N).card * (strip N).card +
      (box N (strip N)).card := by
    rw [(A93N11.split_shell hn).1,← card_product]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_le_card hu).trans (card_union_le _ _)) hv)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hs
  push_cast at hc
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hsq : (10:ℝ)^40 * log N ≤ (1+log N)^12 := by
    have h1 : (1:ℝ) ≤ 1 + log N := by linarith
    refine le_trans ?_ (pow_le_pow_right₀ h1 (by decide : 2 ≤ 12))
    rw [sq]
    exact mul_le_mul (by linarith only [Grid80.tall hn]) (by linarith) hl.le (by linarith)
  have ht := (strip_square hn).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hsq)
  rw [show (N:ℝ)/(10^40*log N) = 1/10^40*((N:ℝ)/log N) by ring] at ht
  linarith only [ht,hc,(Shell93.volume hn).1,div_nonneg (Nat.cast_nonneg (α:=ℝ) N) hl.le]

def nominal (N : ℕ) := 5.54517744442455138809 * CN N / log N

theorem shell_floor (hn : threshold ≤ N) :
    0.000320829904274433802645 * H N < nominal N * (box N (strip N)).card := by
  unfold nominal
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hh := mul_le_mul_of_nonneg_left (shell_volume hn)
    (by positivity : 0 ≤ 5.54517744442455138809 * CN N / log N)
  rw [show 5.54517744442455138809 * CN N / log N *
      (0.000057857463983774787929049 * ((N:ℝ)/log N)) =
      5.54517744442455138809 * 0.000057857463983774787929049 * H N by unfold H; ring] at hh
  linarith only [hh,P13.hpos (above hn)]

/-- The hard part of the shell cost is counted in just one orientation,
and at the larger lower-sieve cutoff. -/
def billed (N : ℕ) := (box N (strip N)).filter fun x =>
  1 < rem N x ∧ ¬ (rem N x).Prime ∧ ∀ d ∈ cutPrimes N, ¬ d ∣ rem N x
def rejected (N : ℕ) := excess N \ (billed N ∪ (billed N).image Prod.swap)

theorem bill_excess (hn : threshold ≤ N) (h : (r,q) ∈ billed N) :
    (r,q) ∈ excess N ∧ (q,r) ∈ excess N ∧ r < q := by
  obtain ⟨hx,hpos,hc,hs⟩ := mem_filter.mp h
  obtain ⟨_,hq,_,_,hl,hu⟩ := info (strip_sub hn) hx
  have hr : r ∈ strip N := (mem_product.mp (mem_filter.mp hx).1).1
  obtain ⟨hr,ho⟩ := mem_sdiff.mp hr
  have hq' := A93N11.nested hn hq
  have old : ∀ d ∈ B89N05.cutPrimes N, ¬ d ∣ N-r*q := fun d hd =>
    hs d (U09.small_mono N (by norm_num : (0.166666:ℝ) ≤ 0.16666666666666666666) hd)
  have ha : (r,q) ∈ Product85.region N := by
    rw [← A93N11.base_eq hn]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq'⟩,hu⟩
  have hb : (q,r) ∈ Product85.region N := by
    rw [← A93N11.base_eq hn]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hq',hr⟩,(Nat.mul_comm _ _).trans_le hu⟩
  have hv : N-q*r = rem N (r,q) := by change N-q*r = N-r*q; rw [Nat.mul_comm q r]
  refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,fun k =>
    hc (mem_filter.mp k).2⟩,hpos,old⟩,fun k =>
      ho (mem_product.mp (mem_filter.mp (mem_inter.mp k).2).1).1⟩,?_,hl⟩
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,?_⟩,?_,?_⟩,fun k =>
    ho (mem_product.mp (mem_filter.mp (mem_inter.mp k).2).1).2⟩
  · intro k
    exact hc (hv ▸ (show (N-q*r).Prime from (mem_filter.mp k).2))
  · exact (show 1 < N-q*r by rw [hv]; exact hpos)
  intro d hd
  change ¬ d ∣ N-q*r
  rw [Nat.mul_comm q r]
  exact old d hd

theorem bill_split (hn : threshold ≤ N) :
    (rejected N).card + 2 * (billed N).card = (excess N).card := by
  have hs : billed N ∪ (billed N).image Prod.swap ⊆ excess N := by
    rintro ⟨r,q⟩ h
    rcases mem_union.mp h with h|h
    · exact (bill_excess hn h).1
    obtain ⟨⟨a,b⟩,h,he⟩ := mem_image.mp h
    rw [← he]
    exact (bill_excess hn h).2.1
  have hd : Disjoint (billed N) ((billed N).image Prod.swap) := by
    refine disjoint_left.mpr ?_
    rintro ⟨r,q⟩ hx hy
    obtain ⟨⟨a,b⟩,h,he⟩ := mem_image.mp hy
    rw [← he] at hx
    exact (bill_excess hn h).2.2.not_ge (bill_excess hn (r:=b) (q:=a) hx).2.2.le
  have h := card_sdiff_add_card_eq_card hs
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,← two_mul] at h
  exact h

theorem debit_bound (hn : threshold ≤ N) :
    (∑ x ∈ box N (strip N), debit N x) ≤ ((billed N).card:ℝ) + 2 := by
  let T := (box N (strip N)).filter fun x => rem N x ≤ 1
  have ht : T.card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (unique_rem (strip_sub hn)).mono (show T ⊆ box N (strip N) from filter_subset _ _)
  rw [card_range] at ht
  have h : (∑ x ∈ box N (strip N), debit N x) ≤ ((billed N).card:ℝ) + T.card := by
    unfold T billed
    rw [← sum_boole,← sum_boole,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    unfold debit B90N03.test siftInd
    split_ifs <;> norm_num
    grind
  exact h.trans (add_le_add le_rfl (by exact_mod_cast ht))

/-- Apply the same lower sieve from the other coordinate. The second
coordinate must be a prime interval, the first one can be selected freely. -/
def col (N : ℕ) (S : Finset ℕ) (q : ℕ) :=
  ∑ x ∈ region {q} S N, (L N - charge N x)
def columns (N : ℕ) (S : Finset ℕ) :=
  ∑ q ∈ mid N, max 0 (col N S q)

theorem col_switch (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ}
    (hs : S ⊆ base N) (hb : A88N05.PrimeBand S N) :
    columns N S ≤ ((primePairs N S).card:ℝ) + H N / 10^241 := by
  let T := (mid N).filter fun q => 0 ≤ col N S q
  have ht : T ⊆ mid N := filter_subset _ _
  have hT : A88N05.PrimeBand (mid N) N := A88N05.band_above hn (by norm_num)
  have hr := ht.trans (A88N05.band_ready _ hn hT).range
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hc : B90N03.Lower.Compatible T S N := by
    intro d hd
    refine ⟨fun q hq => B90N03.Lower.units hn
      (by norm_num : (0.41175:ℝ) ≤ 0.41176401384) (ht hq) hd,?_⟩
    intro r h
    obtain ⟨_,hp,h⟩ := mem_filter.mp (mem_sdiff.mp (hs h)).1
    have hv := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) h
    rw [log_rpow (zero_lt_one.trans hN)] at hv
    exact (B90N03.Lower.eligible hn hp ((mul_le_mul_of_nonneg_right
      (by norm_num [Y] : (0.16666666666666666666:ℝ) ≤ Y) (log_pos hN).le).trans hv.le)).2 d hd
  have hu : (survivors T S N).card ≤ (primePairs N S).card := by
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨q,r⟩ hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      obtain ⟨hq,hr⟩ := mem_product.mp hx
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,ht hq⟩,
        (Nat.mul_comm r q).trans_le hm⟩,?_⟩
      change (N-r*q).Prime
      rw [Nat.mul_comm r q]
      exact hp
    exact fun _ _ _ _ h => Prod.swap_injective h
  have h : columns N S = ∑ x ∈ region T S N, (L N - charge N x) := by
    have hm : ∀ x ∈ region T S N, Prod.fst x ∈ T :=
      fun _ h => (mem_product.mp (mem_filter.mp h).1).1
    have hv : columns N S = ∑ q ∈ T, col N S q := by
      unfold columns T
      rw [sum_filter]
      exact sum_congr rfl fun _ _ => max_def _ _
    rw [hv,← sum_fiberwise_of_maps_to (g:=Prod.fst) hm]
    refine sum_congr rfl fun q hq => sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [region,mem_filter,mem_product,mem_singleton]
    constructor
    · rintro ⟨⟨hx,hr⟩,hu⟩
      exact ⟨⟨⟨hx.symm ▸ hq,hr⟩,hu⟩,hx⟩
    exact fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩
  rw [h,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
  exact (rect_pay hn he hb hr hc).trans (add_le_add (Nat.cast_le.mpr hu) le_rfl)

theorem extra_band (hn : threshold ≤ N) : A88N05.PrimeBand (extra N) N := by
  have h := A88N05.band_above hn (show 0.166633 ≤ Y by norm_num [Y])
  have hb : extra N ⊆ abovePrimes N Y := fun _ hx =>
    (mem_sdiff.mp (mem_sdiff.mp hx).1).1
  refine ⟨fun p hp => h.point p (hb hp),?_⟩
  intro r hr s hs t ht hrt hts
  have hta := h.between r (hb hr) s (hb hs) t ht hrt hts
  obtain ⟨hs,ho⟩ := mem_sdiff.mp hs
  obtain ⟨hs,hm⟩ := mem_sdiff.mp hs
  have hnouter : t ∉ outer N := by
    intro hu
    exact ho (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2.1,
      (mem_filter.mp hu).2.2.trans_le (Nat.cast_le.mpr hts)⟩,hm⟩)
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hta,fun k => hnouter (A93N11.nested hn k)⟩,
    fun k => hnouter (mem_sdiff.mp k).1⟩

def boost (N : ℕ) (S : Finset ℕ) := max 0 (columns N S - positive N S)
def bonus (N : ℕ) := boost N (strip N) + boost N (extra N)

theorem bonus_nn (N : ℕ) : 0 ≤ bonus N := add_nonneg (le_max_left _ _) (le_max_left _ _)

theorem both (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ}
    (hs : S ⊆ base N) (hb : A88N05.PrimeBand S N) :
    positive N S + boost N S ≤ ((primePairs N S).card:ℝ) + H N / 10^241 := by
  unfold boost
  rw [← le_sub_iff_add_le',max_le_iff]
  constructor <;> linarith only [switch_positive hn he hs,col_switch hn he hs hb]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    positive N (base N) + bonus N ≤ ((switched N).card:ℝ) + 2 * H N / 10^241 := by
  have hs : positive N (extra N) + positive N (strip N) = positive N (base N) :=
    sum_sdiff (f:=fun r => max 0 (row N r)) (strip_sub hn)
  have hd : primePairs N (base N) \ primePairs N (strip N) = primePairs N (extra N) := by
    ext x
    simp only [primePairs,survivors,region,extra,mem_sdiff,mem_filter,mem_product]
    tauto
  have hu : primePairs N (strip N) ⊆ primePairs N (base N) :=
    filter_subset_filter _ (filter_subset_filter _
      (product_subset_product (strip_sub hn) (Subset.refl _)))
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hu)
  rw [hd,Nat.cast_add,← switched_card] at hc
  unfold bonus
  linarith only [hs,hc,both hn he (strip_sub hn) (A93N11.band_strip hn),
    both hn he (S:=extra N) sdiff_subset (extra_band hn)]

/-- All terms are nonnegative. The extra rows contain the additional
admissible smaller factors down to the moving Chen cutoff. -/
def saved (N : ℕ) :=
  ((rejected N).card:ℝ) + 2 * (∑ x ∈ box N (strip N), slack N x) +
    2 * clipped N (strip N) + 2 * positive N (extra N) +
    2 * ((L N - nominal N) * (box N (strip N)).card) + 2 * bonus N

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ saved N := by
  have hl : 0 ≤ L N - nominal N := sub_nonneg.mpr (floor hn he)
  have hs := sum_nonneg (fun x hx => slack_nn (S:=strip N) hn hx)
  have hc : 0 ≤ clipped N (strip N) := sum_nonneg fun _ _ => le_max_left _ _
  have hp : 0 ≤ positive N (extra N) := sum_nonneg fun _ _ => le_max_left _ _
  have hb := bonus_nn N
  unfold saved
  positivity

theorem shell_cost (hn : threshold ≤ N) :
    0.00064165980854886760528 * H N + saved N <
      ((excess N).card:ℝ) + 2 * (positive N (base N) + bonus N) := by
  have hu := congrArg (Nat.cast (R:=ℝ)) (bill_split hn)
  push_cast at hu
  have h := signed_rows N (strip N)
  unfold charge at h
  rw [sum_sub_distrib] at h
  have hs : positive N (extra N) + positive N (strip N) = positive N (base N) :=
    sum_sdiff (f:=fun r => max 0 (row N r)) (strip_sub hn)
  unfold saved
  linarith only [hu,h,hs,shell_floor hn,debit_bound hn,A92N20.four_small hn,P13.hpos (above hn)]

theorem paid (hn : threshold ≤ N) (he : Even N) :
    positive N (base N) ≤ ((switched N).card:ℝ) + H N / 10^241 := by
  rw [switched_card]
  exact switch_positive hn he (Subset.refl _)

theorem switched_lower (hn : threshold ≤ N) (he : Even N) :
    0.00064165980854886760527 * H N + saved N <
      ((excess N).card:ℝ) + 2 * (switched N).card := by
  linarith only [shell_cost hn,combined hn he,P13.hpos (above hn)]

theorem missed_lower (hn : threshold ≤ N) (he : Even N) :
    0.00064165980854886760527 * H N + saved N + 2 * (remaining N).card <
      ((excess N).card:ℝ) + 2 * (missed N).card := by
  have hc := congrArg (Nat.cast (R:=ℝ)) (outside_count hn)
  rw [Nat.cast_add] at hc
  linarith only [hc,switched_lower hn he]

theorem gain_lower (hn : threshold ≤ N) (he : Even N) :
    0.00064165980854886760526 * H N + saved N + 2 * (A93N07.loss N).card <
      ((excess N).card:ℝ) + 2 * (gain N).card := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (gain_bound hn)
  push_cast at hc
  linarith only [hc,switched_lower hn he,A92N20.four_small hn,P13.hpos (above hn)]

theorem double_lower (hn : threshold ≤ N) (he : Even N) :
    0.00064165980854886760526 * H N + saved N + 2 * (outputs N).card <
      ((excess N).card:ℝ) + 2 * (doubleRows N).card := by
  have h : (gain N).card + (outputs N).card =
      (A93N07.loss N).card + (doubleRows N).card := by
    have hu := card_sdiff_add_card_inter (doubleRows N) (outputs N)
    have hv := card_sdiff_add_card_inter (outputs N) (doubleRows N)
    rw [inter_comm] at hv
    unfold gain A93N07.loss
    omega
  have hc := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add,Nat.cast_add] at hc
  linarith only [hc,gain_lower hn he]


theorem narrow_upper (hn : threshold ≤ N) :
    2 * nominal N * (box N (strip N)).card ≤ 0.000641659808548867605292 * H N := by
  have h₁ : box N (strip N) ⊆ region (strip N) (outer N) N :=
    filter_subset_filter _ (product_subset_product (Subset.refl _) (A93N11.nested hn))
  have h₂ : (box N (strip N)).card ≤ (region (mid N) (strip N) N).card := by
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨r,q⟩ hx
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hr⟩,(Nat.mul_comm q r).trans_le hm⟩
    exact fun _ _ _ _ h => Prod.swap_injective h
  obtain ⟨hs,hd⟩ := A93N11.split_shell hn
  have hc : 2 * (box N (strip N)).card ≤ (shell N).card := by
    rw [two_mul,hs,card_union_of_disjoint hd]
    exact Nat.add_le_add (card_le_card h₁) h₂
  have hh := (Nat.cast_le (α:=ℝ) |>.mpr hc).trans (Shell93.volume hn).2
  push_cast at hh
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hu := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 5.54517744442455138809 * CN N / log N)
  rw [show 5.54517744442455138809 * CN N / log N *
      (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
      5.54517744442455138809 * 0.00011571492796754957585811 * H N by unfold H; ring] at hu
  unfold nominal
  linarith only [hu,P13.hpos (above hn)]

theorem debit_ge (N : ℕ) :
    ((billed N).card:ℝ) ≤ ∑ x ∈ box N (strip N), debit N x := by
  unfold billed
  rw [← sum_boole]
  refine sum_le_sum fun x hx => ?_
  split
  · rename_i h
    unfold debit B90N03.test siftInd
    rw [ite_eq_right h.2.1,ite_eq_left h.2.2]
  unfold debit
  split
  · exact le_rfl
  exact B90N03.test_nn _ _

/-- Cost on ordered pairs only. No D, D12, bad-row or missed count enters it. -/
def cost (N : ℕ) := ((excess N).card:ℝ) - saved N

theorem cost_bound (hn : threshold ≤ N) :
    cost N + 2 * (positive N (base N) + bonus N) ≤ 0.000641659808548867605292 * H N := by
  have hu := congrArg (Nat.cast (R:=ℝ)) (bill_split hn)
  push_cast at hu
  have h := signed_rows N (strip N)
  unfold charge at h
  rw [sum_sub_distrib] at h
  have hs : positive N (extra N) + positive N (strip N) = positive N (base N) :=
    sum_sdiff (f:=fun r => max 0 (row N r)) (strip_sub hn)
  unfold cost saved
  linarith only [hu,h,hs,narrow_upper hn,debit_ge N]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.00064165980854886760526 * H N + 2 * (remaining N).card + 2 * (innerFits N).card <
      cost N + 2 * (D b170 N:ℝ) := by
  have hf := congrArg (Nat.cast (R:=ℝ)) (fits_count N)
  rw [Nat.cast_add,Nat.cast_add] at hf
  unfold cost
  linarith only [missed_lower hn he,hf,small_cost hn,P13.hpos (above hn)]

def net (N : ℕ) := cost N - 2 * (remaining N).card - 2 * (innerFits N).card

theorem dominates (hn : threshold ≤ N) (he : Even N) :
    net N + saved N + 2 * (remaining N).card ≤ Close93.cost N ∧
      net N ≤ Close93.cost N := by
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (hits_sub N))
  unfold net cost Close93.cost
  constructor <;> linarith only [hi,saved_nn hn he,Nat.cast_nonneg (α:=ℝ) (remaining N).card]

theorem pointwise (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.00063478129254886760526 * H N - net N) / 2 < (D b170 N:ℝ) := by
  unfold net
  linarith only [margin hn he]


/-- The exact R93 discrepancy recovers the single rows and missing
orientations. The divisor cost cancels without an exceptional-set fee. -/
theorem difference_lower (hn : threshold ≤ N) (he : Even N) :
    0.00384995885129320563156 * H N + 6 * (singleRows N).card +
      6 * (A93N07.unused N).card < Correlation92.difference N + 6 * cost N := by
  unfold cost
  linarith only [A93N07.split_exact hn,gain_lower hn he]

/-- This version only uses ordered-pair costs on the right. -/
theorem shell_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.00063478129254886760526 * H N - cost N) / 2 < (D b170 N:ℝ) := by
  linarith only [margin hn he,Nat.cast_nonneg (α:=ℝ) (remaining N).card,
    Nat.cast_nonneg (α:=ℝ) (innerFits N).card]

theorem ceiling (hn : threshold ≤ N) :
    cost N ≤ 0.000641659808548867605292 * H N := by
  have hp : 0 ≤ positive N (base N) := sum_nonneg fun _ _ => le_max_left _ _
  linarith only [hp,bonus_nn N,cost_bound hn]

theorem improvement (hn : threshold ≤ N) (he : Even N) :
    net N - 0.00063478129254886760526 * H N + 0.00000000016714159863333 * H N +
      saved N + 2 * (remaining N).card ≤
      Close93.cost N - 0.00063478112540726897193 * H N := by
  linarith only [(dominates hn he).1]

/-- Switching in the opposite direction counts every b170 failure in
the projected box except for smallBad, including the square diagonal. -/
theorem bad_identity (N : ℕ) :
    2 * (B b170 N:ℝ) + 2 * (innerFits N).card =
      B90N09.primeMass N + (A93N07.unused N).card + 2 * (smallBad N).card := by
  have h := congrArg (Nat.cast (R:=ℝ)) (fits_count N)
  rw [Nat.cast_add,Nat.cast_add] at h
  linarith only [A92N01.cover_real N,A93N07.oriented N,h]

theorem bad_cap (hn : threshold ≤ N) (he : Even N) :
    2 * (B b170 N:ℝ) + 2 * (innerFits N).card + Overlap93.recovered N ≤
      A90N09.Joint.mass N * (B90N09.box N).card +
        (1/10^38 + 1/10^99 + 5/10^150) * H N := by
  linarith only [bad_identity N,small_cost hn,A93N07.unused_bound hn,Overlap93.bound hn he]

/-- An independent bound on the missed count from the inner sieve.
The two bounds need no independence assumption between the two boxes. -/
theorem joint_missed (hn : threshold ≤ N) (he : Even N) :
    max (0.00064165980854886760527 * H N - cost N + 2 * (remaining N).card)
        (1.53310541197104045393999999999999999998 * H N + 2 * Best93.credit N +
          Overlap93.recovered N - A90N09.Joint.mass N * (B90N09.box N).card)
      < 2 * ((missed N).card:ℝ) := by
  apply max_lt
  · unfold cost
    linarith only [missed_lower hn he]
  have h := congrArg (Nat.cast (R:=ℝ)) (A92N01.cover N)
  rw [Nat.cast_add] at h
  linarith only [h,Best93.signed hn he,A93N07.oriented N,
    A93N07.unused_bound hn,Overlap93.bound hn he,P13.hpos (above hn)]

#print axioms factor_floor
#print axioms floor
#print axioms switch_positive
#print axioms combined
#print axioms joint_loss
#print axioms fits_count
#print axioms saved_nn
#print axioms shell_cost
#print axioms missed_lower
#print axioms double_lower
#print axioms cost_bound
#print axioms margin
#print axioms dominates
#print axioms pointwise
#print axioms difference_lower
#print axioms shell_margin
#print axioms ceiling
#print axioms improvement
#print axioms bad_identity
#print axioms bad_cap
#print axioms joint_missed
end Article169.A94N07
