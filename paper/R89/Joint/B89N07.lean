import Close88
import Volume88
import A86N10

/-! Retain a composite rebate on the original Rosser support. The paired
Euler bound improves the price independently of the rebate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
open scoped Classical
namespace Article169.B89N07
open Finset Real Wider51
open A86N09 (weight z)
open A86N16 (divisorSum)
open C86N05 (region partners rem onAP)
open A86N20 (coefficient)
open Switch88 (Admissible loadAt)
open A88N15 (unit unit_nonneg volume portion key kept)
open Cut87 (bill)
open Reduce88 (survivor)
variable {N n m : ℕ} {S : Finset ℕ}

def coeff : ℝ := 8.001616326497952603
def rate (N : ℕ) := coeff * CN N / log N

theorem price (hn : threshold ≤ N) (he : Even N) :
    A86N09.mass N + 8.001617521 * (1/10^40) * CN N / log N ≤ rate N := by
  have h := A86N10.scaled hn he (c:=0.166633) (t:=0.499899) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [A86N10.top]) (by norm_num)
  change A86N09.mass N * 0.499899 ≤ 4.000000000000000008 * CN N / log N at h
  have hz := div_nonneg (show 0 ≤ CN N by linarith only [Sector.cn N]) (log_natCast_nonneg N)
  unfold rate coeff
  rw [mul_div_assoc] at h
  rw [mul_div_assoc, mul_div_assoc 8.001616326497952603]
  linarith only [h,hz]

theorem switched (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    ∑ x ∈ region S N, loadAt N x ≤ rate N * (region S N).card + H N / 10^125 := by
  have h := Switch88.weighted_loss S hn he hs
  rw [C86N05.collect S, show coefficient N (weight N) 1 = A86N09.mass N from by
    simp [coefficient,A86N09.mass]] at h
  have h1 := mul_le_mul_of_nonneg_right (price hn he) (Nat.cast_nonneg (α:=ℝ) (region S N).card)
  unfold loadAt
  rw [C86N05.switch]
  linarith only [h,h1,C86N05.exception_cost S hn he]

theorem weighted (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N)
    (f : ℕ → ℝ) (hf : ∀ m ∈ S, 0 ≤ f m ∧ f m ≤ 1) :
    ∑ x ∈ region S N, f x.1 * loadAt N x ≤
      rate N * (∑ x ∈ region S N, f x.1) + H N / 10^125 := by
  have h := Switch88.by_sign (S:=S) f (fun m => ∑ t ∈ partners N m, (loadAt N (m,t) - rate N))
    (H N/10^125) hf (fun T ht => by
      rw [← Switch88.fibers T N (fun x => loadAt N x - rate N),sum_sub_distrib,
        sum_const,nsmul_eq_mul,mul_comm]
      linarith only [switched hn he (Switch88.restrict hs ht)])
  simp only [mul_sum] at h
  rw [← Switch88.fibers S N (fun x => f x.1 * (loadAt N x - rate N))] at h
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at h
  linarith only [h]

/-- No repeated-factor restriction. -/
def roughComposite (N n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ n → z N < p

theorem load_rough (hn : threshold ≤ N)
    (hr : ∀ p : ℕ, p.Prime → p ∣ n → z N < p) :
    divisorSum N (weight N) n = 1 := by
  have h1 : weight N 1 = 1 := T06.coeff_upper_one _ _ _
  have hm := (A86N09.support hn (q:=1) (by rw [h1]; norm_num)).1
  unfold divisorSum
  rw [sum_eq_single_of_mem 1 hm,ite_eq_left (one_dvd _),h1]
  intro q _ hne
  split
  · rename_i hd
    by_contra hw
    obtain ⟨_,hsq,hs,_⟩ := A86N09.support hn hw
    have hp := Nat.minFac_prime hne
    have hd' := Nat.minFac_dvd q
    exact (hr _ hp (hd'.trans hd)).not_ge (Nat.le_floor (S10.small_lt_z hn
      (hs (Nat.mem_primeFactors.mpr ⟨hp,hd',hsq.ne_zero⟩))).le)
  · rfl

#print axioms price
#print axioms weighted
#print axioms load_rough

def composites (N : ℕ) (S : Finset ℕ) :=
  (region S N).filter fun x => roughComposite N (rem N x)

def rebate (N : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ composites N S, unit N x.1

def surplus (N : ℕ) (S : Finset ℕ) :=
  ∑ v ∈ region S N \ (kept N S).image (key N), unit N v.1 * loadAt N v

theorem rebate_nn (N : ℕ) (S : Finset ℕ) : 0 ≤ rebate N S :=
  sum_nonneg fun _ _ => unit_nonneg _ _

theorem rebate_le (hn : threshold ≤ N) (S : Finset ℕ) : rebate N S ≤ surplus N S := by
  have hsub : composites N S ⊆ region S N \ (kept N S).image (key N) := by
    intro v hv
    obtain ⟨hx,_,hc,_⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨hx,fun h => ?_⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨_,e,hpr,_⟩ := A88N15.key_facts hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
    exact hc (e.symm ▸ hpr)
  unfold surplus
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ =>
    mul_nonneg (unit_nonneg N _) (Product86.nonnegative hn _)))
  refine sum_le_sum fun v hv => ?_
  rw [loadAt,load_rough hn (mem_filter.mp hv).2.2.2,mul_one]

/-- The full weight outside the injective image is returned, including the
entire contribution of every rough composite. -/
theorem bill_surplus (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    bill N (portion N S) + surplus N S ≤ rate N * volume N S + H N / 10^99 := by
  have ht : ∀ p ∈ kept N S, key N p ∈ region S N ∧ rem N (key N p) = p ∧ p.Prime ∧
      z N < p ∧ A85N11.adjusted N p = unit N (key N p).1 := fun p hp =>
    A88N15.key_facts hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have hsub : (kept N S).image (key N) ⊆ region S N := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (ht p hp).1
  have hinj : Set.InjOn (key N) (↑(kept N S)) := by
    intro p hp q hq e
    exact (ht p hp).2.1.symm.trans ((congrArg (rem N) e).trans (ht q hq).2.1)
  have hb := weighted hn he hs (unit N) (fun m _ =>
    ⟨unit_nonneg N m,(min_le_left _ _).trans (by norm_num)⟩)
  have hsum : surplus N S + ∑ p ∈ kept N S, A85N11.adjusted N p =
      ∑ v ∈ region S N, unit N v.1 * loadAt N v := by
    unfold surplus
    rw [← sum_sdiff hsub (f:=fun v => unit N v.1 * loadAt N v)]
    congr 1
    rw [sum_image hinj]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨_,e,hpr,hz,hu⟩ := ht p hp
    rw [loadAt,e,C86N05.pay_prime hn hpr hz,mul_one,hu]
  unfold volume
  linarith only [A88N15.discard hn S,hsum,hb,P13.hpos (above hn)]

theorem bill_rebate (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    bill N (portion N S) + rebate N S ≤ rate N * volume N S + H N / 10^99 :=
  (add_le_add le_rfl (rebate_le hn S)).trans (bill_surplus hn he hs)

open Prefix88 (active quote)
open Volume88 (window high charge sideRows)

#print axioms rebate_le
#print axioms bill_surplus

theorem high_price (hn : threshold ≤ N) :
    rate N * volume N (high N) + 0.00000004832320 * H N ≤ charge N := by
  have h := Volume88.charge_floor hn
  have heq : rate N * volume N (high N) = coeff / 8.001617522 * charge N := by
    unfold rate charge Switch88.rate
    ring
  rw [heq]
  unfold coeff
  linarith only [h,P13.hpos (above hn)]

theorem side (hn : threshold ≤ N) (he : Even N) :
    bill N (sideRows N) + surplus N (high N) + 0.00000004832319 * H N ≤ charge N := by
  have hsub : bill N (sideRows N) ≤ bill N (portion N (high N)) := by
    refine sum_le_sum_of_subset_of_nonneg (Volume88.side_cover hn) fun p hp _ => ?_
    have hh : p ∈ B86N11.thin N := (mem_filter.mp (mem_filter.mp hp).1).1
    exact (mem_filter.mp (mem_filter.mp hh).1).2.le
  have hs := Band88.admissible hn (show high N ⊆ window N from sdiff_subset)
  linarith only [hsub,bill_surplus hn he hs,high_price hn,P13.hpos (above hn)]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (survivor N) + surplus N (high N) ≤
      0.39750115167681 * H N + charge N - Bill88.reserve N := by
  rw [Bill88.net,Volume88.split hn]
  linarith only [A88N10.zero_bill hn he,side hn he]

#print axioms joint

/- In the high window an ordered triple must have r*s^2 < N.
Remove the entire opposite triangle before applying the switch. -/
open V04 (size)
open private Article169.A88N15.identify from A88N15
open private Article169.Next75A19.strip from Next75A19
open private Article169.A81N07.facts from A81N07
open private Article169.A88N20.mass Article169.A88N20.large
  Article169.A88N20.compare Article169.A88N20.theta_lower from A88N20
open private Article169.A77N01.log_down from A77N01
open private Article169.A86N05.logs_le Article169.A86N05.theta_short from A86N05
local notation "strip" => Article169.Next75A19.strip
local notation "facts" => Article169.A81N07.facts
variable {r s p : ℕ}

def ordered (N : ℕ) := (high N).filter fun m => m * (m/m.minFac) < N
def triangle (N : ℕ) := high N \ ordered N
def inner (N r : ℕ) := strip N ((1-size N r)/2) (0.56725-size N r)
def box (N : ℕ) := (A81N07.left N).sigma (inner N)

theorem ordered_cover (hn : threshold ≤ N) :
    sideRows N ⊆ portion N (ordered N) := by
  intro p hp
  obtain ⟨htr,hh⟩ := mem_filter.mp (Volume88.side_cover hn hp)
  obtain ⟨_,_,r,s,t,hr,hs,ht,hrs,hst,e,_⟩ := A88N15.factors hn htr
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hf : A88N15.firstTwo (N-p) = r*s := congrArg Prod.fst
    (Article169.A88N15.identify pr ps pt hrs hst e)
  refine mem_filter.mpr ⟨htr,mem_filter.mpr ⟨hh,?_⟩⟩
  rw [hf,A88N15.second pr ps hrs]
  exact (Nat.mul_lt_mul_of_pos_left hst (Nat.mul_pos pr.pos ps.pos)).trans_le
    (e.trans_le (Nat.sub_le N p))

private theorem corner (hn : threshold ≤ N) (hr : r ∈ A81N07.left N) (hs : s ∈ inner N r) :
    r.Prime ∧ s.Prime ∧ r < s ∧ r*s ∈ triangle N ∧ unit N (r*s) = 0.178 := by
  obtain ⟨pr,_,lr,ur⟩ := facts hn hr
  obtain ⟨ps,_,ls,us⟩ := facts hn hs
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hrs : r < s := by
    by_contra! he
    have h : size N s ≤ size N r := div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr ps.pos) (Nat.cast_le.mpr he)) hl.le
    linarith only [ur,ls,h]
  have he : size N (r*s) = size N r + size N s := by
    unfold size
    rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne',add_div]
  have hm : r*s < N := by
    by_contra! h
    have h' : 1 ≤ size N (r*s) := (le_div_iff₀ hl).mpr
      (by rw [one_mul];exact log_le_log hN (Nat.cast_le.mpr h))
    linarith only [he,h',us]
  have hn' : ¬ r*s*s < N := by
    intro h
    have h' := log_lt_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) ps.pos))
      (Nat.cast_lt.mpr h)
    rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr (Nat.mul_pos pr.pos ps.pos)).ne'
      (Nat.cast_pos.mpr ps.pos).ne'] at h'
    have h'' : size N (r*s) + size N s < 1 := by
      unfold size;rw [← add_div,div_lt_one hl];exact h'
    linarith only [he,ls,h'']
  have hwin : r*s ∈ window N := by
    have hrN := (Nat.le_mul_of_pos_right r ps.pos).trans_lt hm
    have hsN := (Nat.le_mul_of_pos_left s pr.pos).trans_lt hm
    exact A88N15.mem_products.mpr ⟨r,s,mem_filter.mpr ⟨mem_range.mpr hrN,pr⟩,
      mem_filter.mpr ⟨mem_range.mpr hsN,ps⟩,lr,ur.le,by linarith only [ls,ur],
      by linarith only [lr,ls],by linarith only [us],hm.le,rfl⟩
  refine ⟨pr,ps,hrs,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hwin,?_⟩,?_⟩,?_⟩
  · intro h
    have h' : size N (r*s) ≤ 0.5 := (A88N15.support (mem_filter.mp h).1).2.2.2
    linarith only [he,lr,ls,h']
  · intro h
    have h' := (mem_filter.mp h).2
    rw [A88N15.second pr ps hrs] at h'
    exact hn' h'
  · rw [A88N15.unit_eq pr ps hrs,min_eq_left]
    exact le_trans (by linarith only [ls,ur]) (le_max_right _ _)

private theorem inject (hn : threshold ≤ N) : Set.InjOn C86N05.mulPair (↑(box N)) := by
  rintro ⟨r,s⟩ h ⟨a,b⟩ h' e
  obtain ⟨hr,hs⟩ := mem_sigma.mp (show (⟨r,s⟩ : Σ _ : ℕ, ℕ) ∈ box N from h)
  obtain ⟨ha,hb⟩ := mem_sigma.mp (show (⟨a,b⟩ : Σ _ : ℕ, ℕ) ∈ box N from h')
  obtain ⟨pr,ps,hrs,_⟩ := corner hn hr hs
  obtain ⟨pa,pb,hab,_⟩ := corner hn ha hb
  change r*s = a*b at e
  have hsb : s = b := (A88N15.second pr ps hrs).symm.trans
    ((congrArg (fun m : ℕ => m/m.minFac) e).trans (A88N15.second pa pb hab))
  subst b
  have hra := Nat.eq_of_mul_eq_mul_right ps.pos e
  subst a
  rfl

#print axioms ordered_cover

open Sift Charge55 GoldbachBelowTwo.Sieve
open A88N20 (tails)

/-- The third primes retained here already satisfy the outer-prime cutoff.
This counts switching volume, prior to the sieve on N-rst. -/
private theorem partners_lower (hn : threshold ≤ N) (hr : r ∈ A81N07.left N)
    (hs : s ∈ inner N r) :
    0.99998 * ((N:ℝ)/r/s) ≤
        (partners N (r*s)).card * (0.4475 * log N) := by
  obtain ⟨pr,_,lr,ur⟩ := facts hn hr
  obtain ⟨ps,_,ls,us⟩ := facts hn hs
  have hL := Grid80.tall hn
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have lp : 0 < log N := by linarith only [hL]
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have sp : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  let x := (N:ℝ)/r/s
  have hx : 0 < x := by unfold x; positivity
  have e : log x = log N - log r - log s := by
    unfold x
    rw [log_div (by positivity) sp.ne',log_div hN.ne' rp.ne']
  have hlog : 0.43275 * log N ≤ log x := by
    have h : size N r + size N s < 0.56725 := by linarith only [us]
    rw [size,size,← add_div] at h
    linarith only [e,(div_lt_iff₀ lp).mp h]
  have hup : log x ≤ 0.4475*log N := by
    have h : 0.5525 ≤ size N r + size N s := by linarith only [lr,ls]
    rw [size,size,← add_div] at h
    linarith only [e,(le_div_iff₀ lp).mp h]
  let P := Nat.primesLE ⌊x⌋₊
  let f := fun t : ℕ => 0.432 * log N < log t
  have hi : (∑ t ∈ P.filter f, log t) ≤
      (partners N (r*s)).card * (0.4475*log N) := by
    refine le_trans (sum_le_sum (g:=fun _ => 0.4475*log N) (fun t ht => ?_)) ?_
    · obtain ⟨le,pt⟩ := Nat.mem_primesLE.mp (mem_filter.mp ht).1
      exact (log_le_log (Nat.cast_pos.mpr pt.pos) ((Nat.le_floor_iff hx.le).mp le)).trans hup
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
    intro t ht
    obtain ⟨hl,hh⟩ := mem_filter.mp ht
    obtain ⟨hle,pt⟩ := Nat.mem_primesLE.mp hl
    have hv := (Nat.le_floor_iff (by positivity : 0 ≤ (N:ℝ)/r/s)).mp hle
    rw [le_div_iff₀ sp,le_div_iff₀ rp] at hv
    have hle' : r*s*t ≤ N := by
      rw [mul_comm (t:ℝ), mul_comm _ (r:ℝ),← mul_assoc] at hv
      exact_mod_cast hv
    have he : 1 < r*s := one_lt_mul_of_lt_of_le pr.one_lt ps.one_le
    have htN : t < N := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_right he pt.pos) hle'
    change 0.432 * log N < log t at hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr htN,pt⟩,
      by linarith only [hh,lp]⟩,hle'⟩
  have lo : (∑ t ∈ P.filter (fun t => ¬ f t), log t) ≤ 1.5 * (x / 10^5) := by
    apply le_trans _ (Article169.A86N05.theta_short _ (by positivity))
    apply Article169.A86N05.logs_le
    intro t ht
    obtain ⟨h,hl⟩ := mem_filter.mp ht
    have pt := Nat.prime_of_mem_primesLE h
    refine ⟨pt,(log_le_log_iff (Nat.cast_pos.mpr pt.pos) (by positivity)).mp ?_⟩
    rw [log_div hx.ne' (by norm_num)]
    have h5 : log (10^5:ℝ) ≤ 10^5-1 := log_le_sub_one_of_pos (by norm_num)
    linarith only [not_lt.mp hl,hlog,hL,h5]
  have ht := Article169.A88N20.theta_lower hx (by linarith only [hlog,hL])
  rw [Chebyshev.theta_eq_sum_primesLE,← sum_filter_add_sum_filter_not P f] at ht
  change 0.99998 * x ≤ _
  linarith only [hi,lo,ht,hx]

private theorem corner_point (hn : threshold ≤ N) (hr : r ∈ A81N07.left N)
    (hs : s ∈ inner N r) :
    (0.39775 * ((N:ℝ)/log N)) * (1 / (r:ℝ) * (1 / (s:ℝ))) ≤
        unit N (r*s) * (partners N (r*s)).card := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  rw [(corner hn hr hs).2.2.2.2]
  apply (mul_le_mul_iff_left₀ hL).mp
  have e : (0.39775 * ((N:ℝ)/log N)) * (1 / (r:ℝ) * (1 / (s:ℝ))) * log N =
      0.39775 * ((N:ℝ)/r/s) := by
    rw [mul_assoc, mul_comm _ (log N), ← mul_assoc, mul_assoc 0.39775,
      div_mul_cancel₀ _ hL.ne']
    ring
  rw [e]
  linarith only [partners_lower hn hr hs,show 0 ≤ ((N:ℝ)/r/s) by positivity]


private theorem strip_lower (hn : threshold ≤ N) {a b l : ℝ} (ha : 0.1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hx : l + 2/10^12 ≤ log (b/a)) :
    0.999999 * l ≤ ∑ q ∈ strip N a b, 1 / (q:ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_left (Article169.A88N20.mass hn
    (by linarith only [ha] : 0.01 ≤ a) hab hb hx) (by norm_num : (0:ℝ) ≤ 0.999999)) ?_
  rw [mul_sum]
  exact sum_le_sum fun q hq => Article169.A88N20.compare (Article169.A88N20.large hn ha hq)

private theorem log_lower (hn : threshold ≤ N) (hr : r ∈ A81N07.left N) :
    0.999999 * ((0.134499999 - size N r) / 0.9245) ≤
      ∑ s ∈ inner N r, 1 / (s:ℝ) := by
  obtain ⟨_,_,lr,ur⟩ := facts hn hr
  let a := (1-size N r)/2
  let b := 0.56725-size N r
  have ha : 0.1 ≤ a := by unfold a;linarith only [ur]
  have hb : b ≤ 0.46225 := by unfold b;linarith only [lr]
  have hab : a ≤ b := by unfold a b;linarith only [ur]
  have ha' : 0 < a := by linarith only [ha]
  have hb' := ha'.trans_le hab
  refine strip_lower hn (a:=a) (b:=b) ha hab (hb.trans (by norm_num)) ?_
  have hlog := log_le_sub_one_of_pos (div_pos ha' hb')
  rw [log_div ha'.ne' hb'.ne'] at hlog
  rw [log_div hb'.ne' ha'.ne']
  have h : (b-a)/0.46225 ≤ (b-a)/b :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hb' hb
  have eq : (b-a)/b = 1-a/b := by rw [sub_div,div_self hb'.ne']
  have he : b-a = (0.1345-size N r)/2 := by unfold a b;ring
  rw [eq,he] at h
  refine le_trans ?_ (le_trans h (show 1-a/b ≤ log b - log a by linarith only [hlog]))
  norm_num [div_eq_mul_inv]
  linarith

private theorem outer_upper (hn : threshold ≤ N) :
    ∑ r ∈ A81N07.left N, C86N05.W N r ≤ 0.0295 + 1/10^14 := by
  have hsub : A81N07.left N ⊆ C86N05.strip N 0.105 0.1345 := by
    intro q hq
    obtain ⟨pr,_,lr,ur⟩ := facts hn hq
    have hl : 0 < log N := by linarith only [Grid80.tall hn]
    have h : q < N := by
      by_contra! hh
      have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
      have h' : 1 ≤ size N q := (le_div_iff₀ hl).mpr
        (by rw [one_mul];exact log_le_log hN (Nat.cast_le.mpr hh))
      linarith only [ur,h']
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h,pr⟩,lr,ur.le⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ =>
      show 0 ≤ C86N05.W N q from div_nonneg
        (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) (Nat.cast_nonneg _))).trans ?_
  linarith only [C86N05.strip_mass hn (by norm_num : (0.10:ℝ) ≤ 0.105)
    (by norm_num : (0.105:ℝ) ≤ 0.1345)]

theorem harmonic (hn : threshold ≤ N) :
    0.00411266 ≤ ∑ x ∈ box N, 1 / (x.1:ℝ) * (1 / (x.2:ℝ)) := by
  have hr : 0.999999 * 0.24760 ≤ ∑ q ∈ A81N07.left N, 1 / (q:ℝ) :=
    strip_lower hn (by norm_num) (by norm_num) (by norm_num)
      (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  rw [box,sum_sigma]
  simp only [← mul_sum]
  have h : ∑ r ∈ A81N07.left N, (0.999999 / 0.9245) *
        (0.134499999 * (1 / (r:ℝ)) - C86N05.W N r) ≤
      ∑ r ∈ A81N07.left N, 1 / (r:ℝ) * ∑ s ∈ inner N r, 1 / (s:ℝ) := by
    refine sum_le_sum fun r h => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (log_lower hn h)
      (by positivity : (0:ℝ) ≤ 1/r))
    unfold C86N05.W
    ring
  rw [← mul_sum,sum_sub_distrib,← mul_sum] at h
  linarith only [hr,h,outer_upper hn]

theorem triangle_volume (hn : threshold ≤ N) :
    0.00163581 * ((N:ℝ)/log N) ≤ volume N (triangle N) := by
  have hsub : (box N).image C86N05.mulPair ⊆ triangle N := by
    intro m hm
    obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hm
    obtain ⟨hr,hs⟩ := mem_sigma.mp h
    exact (corner hn hr hs).2.2.2.1
  rw [A88N15.volume_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ =>
    mul_nonneg (unit_nonneg N _) (Nat.cast_nonneg _)))
  rw [sum_image (inject hn)]
  have hx := div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N)
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (harmonic hn)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.39775) hx)) ?_)
  · linarith only [hx]
  rw [mul_sum]
  exact sum_le_sum fun x hx => corner_point hn (mem_sigma.mp hx).1 (mem_sigma.mp hx).2

#print axioms harmonic
#print axioms triangle_volume

theorem ordered_charge (hn : threshold ≤ N) :
    rate N * volume N (ordered N) + 0.01308917232624861 * H N ≤ charge N := by
  have hv : volume N (triangle N) + volume N (ordered N) = volume N (high N) := by
    simp only [A88N15.volume_eq]
    exact sum_sdiff (show ordered N ⊆ high N from filter_subset _ _)
  have hnn : 0 ≤ rate N := div_nonneg
    (mul_nonneg (by norm_num [coeff]) (by linarith only [Sector.cn N])) (log_natCast_nonneg N)
  have h := mul_le_mul_of_nonneg_left (triangle_volume hn) hnn
  have hid (a : ℝ) : rate N * (a * ((N:ℝ)/log N)) = coeff * a * H N := by
    unfold rate H
    ring
  rw [hid] at h
  unfold coeff at h
  have hc := high_price hn
  rw [← hv,mul_add] at hc
  linarith only [h,hc,P13.hpos (above hn)]

theorem ordered_side (hn : threshold ≤ N) (he : Even N) :
    bill N (sideRows N) + surplus N (ordered N) + 0.0130891723262486 * H N ≤ charge N := by
  have hsub : bill N (sideRows N) ≤ bill N (portion N (ordered N)) := by
    refine sum_le_sum_of_subset_of_nonneg (ordered_cover hn) fun p hp _ => ?_
    have hh : p ∈ B86N11.thin N := (mem_filter.mp (mem_filter.mp hp).1).1
    exact (mem_filter.mp (mem_filter.mp hh).1).2.le
  have hs := Band88.admissible hn (show ordered N ⊆ window N from
    Subset.trans (filter_subset _ _) sdiff_subset)
  linarith only [hsub,bill_surplus hn he hs,ordered_charge hn,P13.hpos (above hn)]

theorem ordered_net (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (survivor N) + surplus N (ordered N) ≤
      0.3844120276737514 * H N + charge N - Bill88.reserve N := by
  rw [Bill88.net,Volume88.split hn]
  linarith only [A88N10.zero_bill hn he,ordered_side hn he]

#print axioms ordered_side
#print axioms ordered_net

/- The first closed cell meeting the line x(s) = 0.16675 is empty.
Use the old certified grid, subtracting just these 118 diagonal entries. -/
open private Article169.A88N15.partner_scaled Article169.A88N15.unit_scaled
  Article169.A88N15.sum_acc from A88N15
open A88N15 (X Z x cell accumulate grid)

theorem endpoint (hn : threshold ≤ N) (he : Even N) (ps : s.Prime) :
    size N s ≠ 0.16675 := by
  intro h
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hs := (div_eq_iff hl.ne').mp h
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn;omega)
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have e : (s:ℝ)^4000 = (N:ℝ)^667 := by
    apply log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hp _)) (Set.mem_Ioi.mpr (pow_pos hN _))
    rw [log_pow,log_pow]
    push_cast
    linarith only [hs]
  have e' : s^4000 = N^667 := by exact_mod_cast e
  have hd : 2 ∣ s^4000 := by
    rw [e']
    exact dvd_pow (even_iff_two_dvd.mp he) (by decide)
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ps).mp (Nat.prime_two.dvd_of_dvd_pow hd)
  rw [← eq] at hs
  have hu := log_le_sub_one_of_pos (show (0:ℝ) < ↑(2:ℕ) by norm_num)
  push_cast at hs hu
  linarith only [hu,hs,Grid80.tall hn]

theorem diagonal_empty (hn : threshold ≤ N) (he : Even N) (i : ℕ) :
    cell N i (i+1) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun m hm => ?_
  obtain ⟨r,s,_,hs,hr,_,hsl,_,hu,_⟩ := A88N15.mem_products.mp hm
  apply endpoint hn he (mem_filter.mp hs).2
  unfold x X at hr
  unfold A88N15.z Z at hu
  push_cast at hr hu
  linarith only [hr,hsl,hu]

def diagonal (i : ℕ) := A88N15.price (quote 350000) i (i+1)

set_option maxHeartbeats 6000000 in
theorem diagonal_total : accumulate diagonal 118 = 26188877 := by decide +kernel

private theorem credit_grid (hn : threshold ≤ N) (he : Even N)
    {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) {D : ℝ} (hd : 0 ≤ D)
    (hw : ∀ i < 118, ∀ j < 915, ∀ m ∈ cell N i j,
      (1-A88N15.z (j+1)) * f m ≤ (quote 350000 i j:ℝ)/1000000 * D * (m:ℝ)⁻¹) :
    ∑ m ∈ A88N15.full N, f m ≤ 0.009632966734 * D := by
  let g (i j : ℕ) := (A88N15.price (quote 350000) i j:ℝ) / 10^12 * D
  have hrow (i : ℕ) (hi : i ∈ range 118) :
      (∑ j ∈ range 915, ∑ m ∈ cell N i j, f m) + (diagonal i:ℝ) / 10^12 * D ≤
        ∑ j ∈ range 915, g i j := by
    have hj : i+1 ∈ range 915 := mem_range.mpr (by have := mem_range.mp hi;omega)
    rw [← sum_erase_add _ _ hj,← sum_erase_add _ (g i) hj,diagonal_empty hn he,sum_empty,add_zero]
    refine add_le_add ?_ le_rfl
    refine sum_le_sum fun j hj' => ?_
    have hj'' := mem_range.mp (mem_erase.mp hj').2
    exact A88N15.cell_price (w:=quote 350000) (f:=f) hn (mem_range.mp hi) hj'' hd
      (hw i (mem_range.mp hi) j hj'')
  have h := sum_le_sum hrow
  unfold g at h
  rw [sum_add_distrib] at h
  simp only [← sum_mul,← sum_div,Article169.A88N15.sum_acc,diagonal_total] at h
  have hp : (grid (quote 350000):ℝ) ≤ 9659155611 := by exact_mod_cast Prefix88.price350
  unfold grid at hp
  refine (A88N15.grid_cover (Subset.refl (A88N15.full N)) hf).trans ?_
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_right hp hd]

theorem strict_volume (hn : threshold ≤ N) (he : Even N) :
    volume N (active N 350000) ≤ 0.009632966734 * ((N:ℝ)/log N) := by
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  rw [A88N15.volume_eq,active,sum_filter]
  refine credit_grid hn he (fun m => ?_) hd ?_
  · split
    · exact mul_nonneg (unit_nonneg N m) (Nat.cast_nonneg _)
    exact le_rfl
  intro i hi j hj m hm
  split
  next hm' =>
    have hk : Z j < 350000 := by
      have hj' : A88N15.z j ≤ size N m := (A88N15.support hm).2.2.1
      unfold A88N15.z at hj'
      push_cast at hm'
      exact_mod_cast (show (Z j:ℝ) < 350000 by linarith only [hj',hm'])
    rw [quote,ite_eq_left hk]
    have h := mul_le_mul_of_nonneg_left (Article169.A88N15.partner_scaled hn hj hm) (unit_nonneg N m)
    have h' := mul_le_mul_of_nonneg_right (Article169.A88N15.unit_scaled hi hm)
      (mul_nonneg hd (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m)))
    linarith only [h,h']
  rw [mul_zero]
  positivity

#print axioms diagonal_empty
#print axioms strict_volume

theorem prepaid (hn : threshold ≤ N) (he : Even N) :
    bill N (Prefix88.cut N 350000) + surplus N (active N 350000) ≤
      0.077079303891386061 * H N := by
  have hnn : 0 ≤ rate N := div_nonneg
    (mul_nonneg (by norm_num [coeff]) (by linarith only [Sector.cn N])) (log_natCast_nonneg N)
  have h := mul_le_mul_of_nonneg_left (strict_volume hn he) hnn
  have hid (a : ℝ) : rate N * (a * ((N:ℝ)/log N)) = coeff * a * H N := by
    unfold rate H
    ring
  rw [hid] at h
  have ha : active N 350000 ⊆ A88N15.full N := filter_subset _ _
  unfold Prefix88.cut
  unfold coeff at h
  linarith only [h,bill_surplus hn he (Band88.admissible hn ha),P13.hpos (above hn)]

theorem residual (hn : threshold ≤ N) (he : Even N) :
    0.091500812879419280 * H N + surplus N (active N 350000) <
      Bill88.net N (survivor N) + 0.178 * Close86.gap N := by
  have hs : Prefix88.cut N 350000 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h : bill N (A88N04.three N) ≤ bill N (survivor N) + bill N (Prefix88.cut N 350000) :=
    Cut87.cut N _ _ hs
  have ht := Bill88.triples hn he
  unfold Bill88.net at ht ⊢
  linarith only [h,ht,prepaid hn he]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    Bill88.reserve N + surplus N (active N 350000) + surplus N (ordered N) <
      charge N + 0.292911214794332120 * H N + 0.178 * Close86.gap N := by
  linarith only [residual hn he,ordered_net hn he]

#print axioms prepaid
#print axioms residual
#print axioms combined

/-- The two rebates have disjoint first coordinates. -/
theorem separated (N : ℕ) :
    Disjoint (region (active N 350000) N) (region (ordered N) N) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have hm : x.1 ∈ active N 350000 := (mem_product.mp (mem_filter.mp hx).1).1
  have ht : x.1 ∈ ordered N := (mem_product.mp (mem_filter.mp hy).1).1
  exact (mem_sdiff.mp (mem_filter.mp ht).1).2 hm

private theorem pair_price {b : ℝ}
    (hm : m ∈ A88N15.products N 0.105 0.1345 0.27 b) :
    0.05025 ≤ unit N m ∧ (m ∉ active N 350000 → 0.099 ≤ unit N m) := by
  obtain ⟨r,s,hr,hs,h1,h2,h3,h4,_,hN,rfl⟩ := A88N15.mem_products.mp hm
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hrs : r < s := by
    by_contra! hh
    have h : size N s ≤ size N r := div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr ps.pos) (Nat.cast_le.mpr hh)) (log_natCast_nonneg N)
    linarith only [h,h2,h3]
  rw [A88N15.unit_eq pr ps hrs]
  refine ⟨le_min (by norm_num) (le_max_of_le_right (by linarith only [h3])),fun hx => ?_⟩
  have hb : 0.35 ≤ size N r + size N s := by
    by_contra! hh
    refine hx (mem_filter.mpr ⟨A88N15.mem_products.mpr
      ⟨r,s,hr,hs,h1,h2,h3,h4,by linarith only [hh],hN,rfl⟩,?_⟩)
    have he : size N (r*s) = size N r + size N s := by
      unfold size
      rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne',add_div]
    rw [he]
    push_cast
    linarith only [hh]
  exact le_min (by norm_num) (le_max_of_le_right (by linarith only [h2,hb]))

private theorem count_le (hn : threshold ≤ N) {c : ℝ} (hs : ∀ m ∈ S, c ≤ unit N m) :
    c * (composites N S).card ≤ surplus N S := by
  refine le_trans ?_ (rebate_le hn S)
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => hs _ (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1

theorem composite_cost (hn : threshold ≤ N) :
    0.05025 * (composites N (active N 350000)).card ≤ surplus N (active N 350000) ∧
    0.099 * (composites N (ordered N)).card ≤ surplus N (ordered N) := by
  refine ⟨count_le hn (fun m h => (pair_price (mem_filter.mp h).1).1),count_le hn ?_⟩
  intro m hm
  obtain ⟨hh,hx⟩ := mem_sdiff.mp (mem_filter.mp hm).1
  exact (pair_price hh).2 hx

theorem composite_budget (hn : threshold ≤ N) (he : Even N) :
    Bill88.reserve N + 0.05025 * (composites N (active N 350000)).card +
        0.099 * (composites N (ordered N)).card <
      charge N + 0.292911214794332120 * H N + 0.178 * Close86.gap N := by
  obtain ⟨hl,hu⟩ := composite_cost hn
  linarith only [hl,hu,combined hn he]

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.515777038648422921 * H N + surplus N (active N 350000) / 0.178 <
      ((survivor N).card:ℝ) + Close86.gap N := by
  have hs : survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset (filter_subset _ _)
  have hf : 0.0003075 * H N ≤ Bill88.reserve N := by
    linarith only [Bill88.floor hn he,A78N17.plus_nonneg N,Balance87.credit_nn hn he]
  have ht := residual hn he
  unfold Bill88.net at ht
  norm_num [div_eq_mul_inv]
  linarith only [hf,ht,Reduce88.subset_price hn hs,P13.hpos (above hn)]

#print axioms separated
#print axioms composite_cost
#print axioms composite_budget
#print axioms density
end Article169.B89N07
