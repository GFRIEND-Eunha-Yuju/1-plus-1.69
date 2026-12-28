import High100
import A100N14

/-! One small prime and two high primes. The first row coordinate can
contain a nonunit of the switching modulus. Extend the tagged switch of
A90N09.Lift to the high band and sum with a minimum-factor weight. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.A101N19
open Finset Real Tables Angle Pricing
open V04 (size)
open A88N05 (abovePrimes region partners survivors onAP)
open A90N09 (rate rate_le rate_nn pay_nn)
open A90N09.Joint (moduli payment z weight)
open A90N09.Joint.Flex (collect exceptional_cost)
open A90N09.Lift (restrict Tagged Admissible admissible single_cost full full_eq distribution)
open Product86 (exceptionSet)
open C86N05 (rem strip W mulPair)
open A95N10 (logpos)
open A99N02 (triples shift label Triple)
variable {N r s t : ℕ} {S : Finset ℕ}

def cols (N : ℕ) := abovePrimes N 0.2945
lemma band (hn : threshold ≤ N) : A88N05.PrimeBand (cols N) N :=
  A88N05.band_above hn (by norm_num)

lemma tagged (hn : threshold ≤ N) (hs : Admissible S N)
    {x : ℕ × ℕ} (hx : x ∈ region S (cols N) N) : Tagged N (x.1*x.2) := by
  obtain ⟨hm,hq⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨a,ha⟩ := hs.tag _ hm
  refine ⟨a,fun p hp hd ↦ ha p hp ?_⟩
  have pp := Sift.is_prime N _ p hp
  rcases pp.dvd_mul.mp hd with h|h
  · exact h
  have e := (Nat.prime_dvd_prime_iff_eq pp (mem_filter.mp hq).2.1).mp h
  have hl := (mem_filter.mp hp).2.1
  rw [e] at hl
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hq' := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp hq).2.2
  rw [log_rpow hN] at hq'
  linarith only [(div_lt_iff₀ (logpos hn)).mp hl,hq',log_natCast_nonneg N]

theorem loss (hn : threshold ≤ N) (hs : Admissible S N) :
    (∑ q ∈ moduli N, weight N q * ((onAP S (cols N) N q).card:ℝ)) -
      (∑ q ∈ moduli N, weight N q * full S (cols N) N q) ≤ H N / 10^130 := by
  rw [← sum_sub_distrib]
  simp_rw [Shift89.test_eq,full_eq,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  refine (sum_le_sum fun x hx ↦ ?_).trans (Shift89.moment_cost (band hn) hn hs.range)
  refine le_trans ?_ (single_cost hn (mem_filter.mp hx).2 (tagged hn hs hx))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← mul_sub,← neg_sub,mul_neg]
  exact neg_le_abs _

theorem ap (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    (∑ x ∈ region S (cols N) N, payment N (weight N) x) ≤
      rate N * (region S (cols N) N).card + H N / 10^125 := by
  let T := cols N
  have h : (∑ q ∈ moduli N, weight N q * full S T N q) -
      (∑ q ∈ moduli N, weight N q * A88N05.corrected S T N (exceptionSet N) q) ≤ H N / 10^241 := by
    rw [← sum_sub_distrib]
    refine le_trans ?_ (distribution S T hn (band hn) hs.range he)
    refine sum_le_sum fun q _ ↦ ?_
    rw [← mul_sub,← abs_mul]
    exact le_abs_self _
  rw [collect] at h
  have eq : (∑ x ∈ region S T N, payment N (weight N) x) =
      ∑ q ∈ moduli N, weight N q * ((onAP S T N q).card:ℝ) := by
    unfold payment
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have hrate := rate_le N
  rw [add_mul,add_div] at hrate
  have hu := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  have hm := mul_le_mul_of_nonneg_right (A90N09.Joint.mass_bound hn he)
    (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  linarith only [h,eq,hu,hm,loss hn hs,exceptional_cost S T hn he,P13.hpos (above hn)]

def hits (N m : ℕ) : ℝ := (survivors {m} (cols N) N).card
def count (N m : ℕ) : ℝ := (partners (cols N) N m).card

theorem transfer (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    (∑ m ∈ S, (hits N m - rate N * count N m)) ≤ H N / 10^98 := by
  let T := cols N
  have h : ((survivors S T N).card:ℝ) ≤
      ((survivors S T N).filter (fun x ↦ rem N x ≤ z N)).card +
        ∑ x ∈ survivors S T N, payment N (weight N) x := by
    rw [← sum_boole,← sum_add_distrib,← mul_one ((survivors S T N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · exact le_add_of_nonneg_right (pay_nn hn (mem_filter.mp hx).1)
    · rename_i hz
      rw [zero_add,A90N09.Joint.Flex.prime_eq S T hn hx (lt_of_not_ge hz)]
  have hp : (∑ x ∈ survivors S T N, payment N (weight N) x) ≤
      rate N * (region S T N).card + H N / 10^125 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ hx _ ↦ pay_nn hn hx).trans (ap hn he hs)
  have hh : ∑ m ∈ S, hits N m = ((survivors S T N).card:ℝ) := by
    simpa [hits,survivors,T] using Clip94.fibers N S T (fun x ↦ (rem N x).Prime) (fun _ ↦ 1)
  have hc : (∑ m ∈ S, count N m) = ((region S T N).card:ℝ) := by
    unfold count region partners T
    simp only [card_filter,sum_product,Nat.cast_sum]
  rw [sum_sub_distrib,← mul_sum,hh,hc]
  linarith only [h,hp,A90N09.Joint.Flex.small_pairs S T hn hs.range (band hn),P13.hpos (above hn)]

#print axioms transfer

open private Article169.A93N12.prime_count from A93N12
open private Article169.A94N20.fall Article169.A94N20.eps from A94N20

def alpha (N m : ℕ) := size N m.minFac
def mids (N r : ℕ) := strip N 0.2945 ((1-size N r)/2)
def pairs (N : ℕ) := (strip N 0.087 0.18).sigma (mids N)
def rows (N : ℕ) := restrict ((pairs N).image mulPair) N

lemma ann (N m : ℕ) : 0 ≤ alpha N m :=
  div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)

lemma alpha_le (hn : threshold ≤ N) (pr : r.Prime) (s : ℕ) :
    alpha N (r*s) ≤ size N r :=
  div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _))
    (Nat.cast_le.mpr (Nat.minFac_le_of_dvd pr.two_le (dvd_mul_right _ _)))) (logpos hn).le

lemma per_product (hn : threshold ≤ N) (pr : r.Prime) (ps : s.Prime)
    (hu : 0.4 ≤ 1-size N r-size N s) :
    count N (r*s) ≤ 1.00002 * (N:ℝ) / (r*s:ℕ) /
      ((1-size N r-size N s) * log N) := by
  have hl := logpos hn
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.mul_pos pr.pos ps.pos)
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have eq : (1-size N r-size N s) * log N = log ((N:ℝ)/(r*s:ℕ)) := by
    rw [log_div hN.ne' hp.ne',Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero)
      (by exact_mod_cast ps.ne_zero),size,size,sub_mul,sub_mul,one_mul,
      div_mul_cancel₀ _ hl.ne',div_mul_cancel₀ _ hl.ne']
    ring
  have ht : 10^38 ≤ log ((N:ℝ)/(r*s:ℕ)) := by
    linarith only [eq,Grid80.tall hn,mul_le_mul_of_nonneg_right hu hl.le]
  have h := Article169.A93N12.prime_count
    (by linarith only [ht,log_le_sub_one_of_pos (div_pos hN hp)]) ht
    (partners (cols N) N (r*s)) (by
      intro t h
      obtain ⟨h,hb⟩ := mem_filter.mp h
      refine ⟨((band hn).point _ h).1,(le_div_iff₀ hp).mpr ?_⟩
      rw [mul_comm]
      exact_mod_cast hb)
  rw [eq,le_div_iff₀ (by linarith only [ht] : 0 < log ((N:ℝ)/(r*s:ℕ))),mul_div_assoc]
  unfold count
  linarith only [h,div_pos hN hp]

def den (x : ℝ) := 0.2945 * (0.7055-x)
def f (x : ℝ) := 1.005 - 1.3*x
def F (x : ℝ) := 1.005*x - 0.65*x^2

lemma envelope {x : ℝ} (hx : 0.087 ≤ x) :
    (1-x)/2 - 0.2945 + 1/10^14 ≤ f x * den x := by
  unfold f den
  linarith only [sq_nonneg (x-0.087),hx]

lemma row_bound (hn : threshold ≤ N) (hr : r ∈ strip N 0.087 0.18) :
    (∑ s ∈ mids N r, alpha N (r*s) * count N (r*s)) ≤
      (1.00002 * (N:ℝ) / log N) * (C86N05.W N r * f (size N r)) := by
  obtain ⟨hr,ha,hb⟩ := mem_filter.mp hr
  have pr := (mem_filter.mp hr).2
  have hL := logpos hn
  have hp : 0 ≤ 1.00002 * (N:ℝ) / log N := by positivity
  have hd : 0 < den (size N r) := by unfold den; linarith only [hb]
  apply le_of_mul_le_mul_left _ hd
  rw [mul_sum]
  have h : (∑ s ∈ mids N r, den (size N r) * (alpha N (r*s) * count N (r*s))) ≤
      ∑ s ∈ mids N r, (1.00002 * (N:ℝ) / log N) * (C86N05.W N r * C86N05.W N s) := by
    refine sum_le_sum fun s hs ↦ ?_
    obtain ⟨hs,hy,ht⟩ := mem_filter.mp hs
    have ps := (mem_filter.mp hs).2
    have hz : 0.4 ≤ 1-size N r-size N s := by linarith only [hb,ht]
    have hz' : 0 < 1-size N r-size N s := by linarith only [hz]
    have hy' : 0 < size N s := by linarith only [hy]
    have hx : 0 < size N r := by linarith only [ha]
    have hden : den (size N r) ≤ size N s * (1-size N r-size N s) := by
      unfold den
      linarith only [mul_nonneg (sub_nonneg.mpr hy)
        (show 0 ≤ 1-size N r-size N s-0.2945 by linarith only [hy,ht])]
    refine (mul_le_mul hden (mul_le_mul (alpha_le hn pr s) (per_product hn pr ps hz)
      (show 0 ≤ count N (r*s) from Nat.cast_nonneg _) hx.le)
      (mul_nonneg (ann _ _) (Nat.cast_nonneg _)) (by positivity)).trans_eq ?_
    have hr0 := Nat.cast_pos (α:=ℝ) |>.mpr pr.pos
    have hs0 := Nat.cast_pos (α:=ℝ) |>.mpr ps.pos
    rw [Nat.cast_mul,C86N05.W,C86N05.W]
    field_simp
  rw [← mul_sum,← mul_sum,← mul_sum] at h
  rw [← mul_sum]
  refine h.trans ?_
  have hs := (C86N05.strip_mass hn (by norm_num : (0.10:ℝ) ≤ 0.2945)
    (show 0.2945 ≤ (1-size N r)/2 by linarith only [hb])).trans (envelope ha)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (A88N10.W_nn _ _)) hp).trans_eq
    (by ring)

theorem volume (hn : threshold ≤ N) :
    (∑ m ∈ rows N, alpha N m * count N m) ≤ 0.07734 * ((N:ℝ) / log N) := by
  have h := Article169.A94N20.fall hn (by norm_num : (0.087:ℝ) ≤ 0.087)
    (by norm_num : (0.087:ℝ) ≤ 0.18) f F (by norm_num [f]) (by
      intro x y _ hxy _
      unfold f F
      constructor <;> linarith only [hxy,sq_nonneg (y-x)])
  have hs : rows N ⊆ (pairs N).image mulPair :=
    (filter_subset _ _).trans inter_subset_left
  have nn (m : ℕ) : 0 ≤ alpha N m * count N m := mul_nonneg (ann _ _) (Nat.cast_nonneg _)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun m _ _ ↦ nn m)).trans ?_
  refine (sum_image_le_of_nonneg (fun m _ ↦ nn m)).trans ?_
  unfold pairs
  rw [sum_sigma]
  refine (sum_le_sum fun r hr ↦ row_bound hn hr).trans ?_
  rw [← mul_sum]
  have hl := logpos hn
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [mul_div_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num [F,f,Article169.A94N20.eps]) (by positivity)

#print axioms volume

theorem weighted (hn : threshold ≤ N) (he : Even N) :
    (∑ m ∈ rows N, alpha N m * hits N m) ≤ 0.618721 * H N := by
  let T := (rows N).filter fun m ↦ 0 ≤ hits N m - rate N * count N m
  have hs : Admissible (rows N) N := admissible _ _
  have ht : Admissible T N :=
    ⟨(filter_subset _ _).trans hs.range,fun m hm ↦ hs.tag m (mem_filter.mp hm).1⟩
  have h : (∑ m ∈ rows N, alpha N m * (hits N m - rate N * count N m)) ≤
      ∑ m ∈ T, (hits N m - rate N * count N m) := by
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun m hm ↦ ?_
    have hm' := mem_Ioc.mp (hs.range hm)
    have hp := (Nat.zero_le _).trans_lt hm'.1
    have ha : alpha N m ≤ 1 := by
      rw [alpha,size,div_le_iff₀ (logpos hn),one_mul]
      exact log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _))
        (Nat.cast_le.mpr ((Nat.minFac_le hp).trans hm'.2))
    split
    · exact mul_le_of_le_one_left (by assumption) ha
    exact mul_nonpos_of_nonneg_of_nonpos (ann _ _) (le_of_not_ge (by assumption))
  have e := h.trans (transfer hn he ht)
  simp only [mul_sub,mul_left_comm (alpha N _) (rate N),sum_sub_distrib,← mul_sum] at e
  have hc := mul_le_mul_of_nonneg_left (volume hn) (rate_nn N)
  have eq : rate N * (0.07734 * ((N:ℝ) / log N)) =
      8.000000000000000016 * 0.07734 * H N := by unfold rate H; ring
  linarith only [e,hc,eq,P13.hpos (above hn)]

def selected (N : ℕ) := (triples N).filter fun a ↦
  size N a.1 < 0.18 ∧ 0.2945 < size N a.2.1 ∧ 0.2945 < size N a.2.2

lemma first_low (ht : (r,s,t) ∈ triples N) : 100/1149 ≤ size N r := by
  have hr : rough N (r*s*t) := (mem_filter.mp ht).2.2.2.2.2
  exact hr.2 r (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
    (by rw [(A99N02.recover ht).2.1]; simp))

lemma level_bounds (hl : 100/1149 ≤ size N r) (hu : size N r < 0.18) :
    level N r ≤ 6 ∧ (edges.getD (level N r) 0 : ℝ) ≤ size N r := by
  have table : ∀ i ∈ range 25, ∀ j ∈ range 24, i ≤ j+1 →
      edges.getD i 0 ≤ edges.getD (j+1) 0 := by decide +kernel
  have lim {k : ℕ} (hk : k ∈ range 25) (h : size N r < (edges.getD k 0:ℝ)) :
      level N r ≤ k-1 := by
    unfold level
    refine (card_le_card ?_).trans (card_range (k-1)).le
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    rw [mem_range]
    by_contra! hh
    exact h.not_ge ((Rat.cast_le (K:=ℝ) |>.mpr (table k hk i hi (by omega))).trans ht)
  have hk : level N r ≤ 6 := lim (k:=7) (by decide)
    (hu.trans (by norm_num [edges,List.getD]))
  refine ⟨hk,?_⟩
  by_cases hz : level N r = 0
  · rw [hz]
    exact le_trans (by norm_num [edges,List.getD]) hl
  by_contra! h
  have := lim (mem_range.mpr (by omega)) h
  omega

lemma price (ht : (r,s,t) ∈ selected N) :
    A99N02.weight (label N (r,s,t)) ≤ 46.85 * size N r := by
  obtain ⟨ht,hu,_⟩ := mem_filter.mp ht
  obtain ⟨hp,hf,he⟩ := A99N02.recover ht
  obtain ⟨hl,h3⟩ := mem_filter.mp hp
  obtain ⟨hk,hk'⟩ := level_bounds (first_low ht) hu
  have hw := (A99N14.weight3 hl h3).1
  rw [he] at hw
  let L := V20.low N (r*s*t)
  have hm : level N r ∈ L := by
    refine List.mem_filter.mpr ⟨(List.mem_insertionSort _).mpr ?_,decide_eq_true (by omega)⟩
    exact List.mem_map.mpr ⟨r,List.mem_dedup.mpr (by rw [hf]; simp),rfl⟩
  have hd : V20.debits.getD (level N r) 0 ≤
      (L.map fun i ↦ V20.debits.getD i 0).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨_,hm,rfl⟩)
  have hdust : A99N14.dust L ≤ 2 := by unfold A99N14.dust; split_ifs <;> omega
  have hcap : A99N14.basic L + A99N14.dust L ≤
      180000000 - V20.debits.getD (level N r) 0 + 2 := by unfold A99N14.basic; omega
  have tab : ∀ i ∈ range 7,
      ((180000000 - V20.debits.getD i 0 + 2:ℕ):ℚ) / 10^7 ≤ (4685/100) * edges.getD i 0 := by
    decide +kernel
  have hz := (Rat.cast_le (K:=ℝ)).mpr (tab (level N r) (mem_range.mpr (by omega)))
  push_cast at hz
  have hpay : 0 ≤ pay (charge N) (r*s*t) := sum_nonneg fun i _ ↦ charge_nonneg N i _
  rw [← A99N02.exact_weight ht]
  have hle : U20.residual N (r*s*t) ≤ V17.positive N (r*s*t) :=
    max_le_max (sub_le_self _ hpay) le_rfl
  rw [hw] at hle
  refine hle.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hcap) (by norm_num)).trans ?_)
  push_cast
  linarith only [hz,hk']

#print axioms price
#print axioms weighted

def pack (a : Triple) := (a.1 * a.2.1, a.2.2)

lemma embed (hn : threshold ≤ N) (h : (r,s,t) ∈ selected N) :
    (r*s,t) ∈ survivors (rows N) (cols N) N ∧ alpha N (r*s) = size N r := by
  obtain ⟨h,hu,hs,ht⟩ := mem_filter.mp h
  change size N r < 0.18 at hu
  change 0.2945 < size N s at hs
  change 0.2945 < size N t at ht
  have hr := first_low h
  have ha := (by norm_num : (0.087:ℝ) ≤ 100/1149).trans hr
  have hp := (A99N02.recover h).1
  obtain ⟨hc,hrf,_⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hprime := (Exceptions.conditions hc hrf).1
  obtain ⟨hx,hrs,hst,hle,_⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  obtain ⟨h₂,h₃⟩ := mem_product.mp h₂
  have pr : r.Prime := (mem_filter.mp h₁).2
  have ps : s.Prime := (mem_filter.mp h₂).2
  have pt : t.Prime := (mem_filter.mp h₃).2
  change r < s at hrs
  change s < t at hst
  change r*s*t < N at hle
  have hl := logpos hn
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have ht' : size N s ≤ size N t := div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr ps.pos) (Nat.cast_le.mpr hst.le)) hl.le
  have hsum : size N r + size N s + size N t ≤ 1 := by
    unfold size
    rw [← add_div,← add_div,← log_mul (by exact_mod_cast pr.ne_zero)
      (by exact_mod_cast ps.ne_zero),← Nat.cast_mul,
      ← log_mul (by exact_mod_cast (Nat.mul_pos pr.pos ps.pos).ne')
      (by exact_mod_cast pt.ne_zero),← Nat.cast_mul,div_le_iff₀ hl,one_mul]
    exact log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pt.pos))
      (Nat.cast_le.mpr hle.le)
  have hpair : r*s ∈ (pairs N).image mulPair := by
    exact mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨h₁,ha,hu.le⟩,
      mem_filter.mpr ⟨h₂,hs.le,by linarith only [hsum,ht']⟩⟩,rfl⟩
  have hw : Product85.w N < r := by
    by_contra! h
    have h1 := log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr h)
    linarith only [h1,hl,(le_div_iff₀ hl).mp ha,Product85.w_upper hn]
  have hg : Tagged N (r*s) := by
    refine ⟨r,fun p hp hd ↦ ?_⟩
    have pp := Sift.is_prime N _ p hp
    rcases pp.dvd_mul.mp hd with hd|hd
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp pr).mp hd
      exact ⟨rfl,Shift89.side_large hn pr ha⟩
    have hq : size N p < 0.16666666666666666666 := (mem_filter.mp hp).2.1
    rw [(Nat.prime_dvd_prime_iff_eq pp ps).mp hd] at hq
    linarith only [hs,hq]
  have hm : r*s ∈ rows N := mem_filter.mpr ⟨mem_inter.mpr ⟨hpair,mem_Ioc.mpr
    ⟨hw.trans_le (Nat.le_mul_of_pos_right _ ps.pos),
      (Nat.le_mul_of_pos_right _ pt.pos).trans hle.le⟩⟩,hg⟩
  have hcol : t ∈ cols N := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_mul_of_pos_left _ (Nat.mul_pos pr.pos ps.pos)).trans hle.le)),pt,?_⟩
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr pt.pos),log_rpow hN]
    exact (lt_div_iff₀ hl).mp ht
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hm,hcol⟩,hle.le⟩,hprime⟩,?_⟩
  have hmin : (r*s).minFac = r := by
    have hge := pr.one_lt.trans_le (Nat.le_mul_of_pos_right r ps.pos)
    have pm := Nat.minFac_prime hge.ne'
    have hm' := Nat.minFac_le_of_dvd pr.two_le (dvd_mul_right r s)
    rcases pm.dvd_mul.mp (Nat.minFac_dvd _) with h|h
    · exact (Nat.prime_dvd_prime_iff_eq pm pr).mp h
    exact False.elim ((hm'.trans_lt hrs).ne ((Nat.prime_dvd_prime_iff_eq pm ps).mp h))
  rw [alpha,hmin]

lemma inj (N : ℕ) : Set.InjOn pack ↑(selected N) := by
  intro a ha b hb e
  apply A99N02.unique (mem_filter.mp ha).1 (mem_filter.mp hb).1
  exact congrArg (rem N) e

def cost (N : ℕ) := ∑ a ∈ selected N, A99N02.weight (label N a)

theorem bound (hn : threshold ≤ N) (he : Even N) : cost N < 28.98708 * H N := by
  have h : cost N ≤ ∑ x ∈ survivors (rows N) (cols N) N, 46.85 * alpha N x.1 := by
    refine sum_le_sum_of_injOn pack (inj N) ?_ ?_ (fun x _ _ ↦ mul_nonneg (by norm_num) (ann _ _))
    · intro x hx
      obtain ⟨⟨r,s,t⟩,h,rfl⟩ := mem_image.mp hx
      exact (embed hn h).1
    rintro ⟨r,s,t⟩ ht
    change _ ≤ 46.85 * alpha N (r*s)
    rw [(embed hn ht).2]
    exact price ht
  have e : (∑ m ∈ rows N, alpha N m * hits N m) =
      ∑ x ∈ survivors (rows N) (cols N) N, alpha N x.1 := by
    unfold survivors
    rw [← Clip94.fibers]
    refine sum_congr rfl fun m _ ↦ ?_
    unfold hits survivors
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx ↦ congrArg (alpha N)
      (mem_singleton.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).symm
  rw [← mul_sum,← e] at h
  linarith only [h,weighted hn he,P13.hpos (above hn)]

#print axioms bound

theorem selected_sub (N : ℕ) :
    selected N ⊆ triples N \ A100N02.actual N := by
  rintro ⟨r,s,t⟩ h
  obtain ⟨ht,hu,_⟩ := mem_filter.mp h
  refine mem_sdiff.mpr ⟨ht,fun hx ↦ ?_⟩
  have hcut := (mem_filter.mp (mem_filter.mp hx).2).2
  rw [(A99N02.recover ht).2.2] at hcut
  have hm : r ∈ (r*s*t).primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
      (by rw [(A99N02.recover ht).2.1]; simp)
  exact (show size N r < 0.18 from hu).not_ge
    ((by norm_num : (0.18:ℝ) ≤ 0.2945).trans (hcut.2 r hm))

def rest (N : ℕ) :=
  ∑ a ∈ (triples N \ A100N02.actual N) \ selected N, A99N02.weight (label N a)

theorem exact_split (N : ℕ) : A100N02.remainder N = rest N + cost N := by
  unfold A100N02.remainder rest cost
  rw [sum_sdiff (selected_sub N)]

theorem remainder_bound (hn : threshold ≤ N) (he : Even N) :
    A100N02.remainder N < rest N + 28.98708 * H N := by
  rw [exact_split]
  exact add_lt_add_right (bound hn he) _

#print axioms exact_split
#print axioms remainder_bound
end Article169.A101N19
