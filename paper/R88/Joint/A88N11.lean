import Close87
import C86N03
import C86N08
import C86N10
import C86N11

/-! Joint price of the two least factors.  The two losses in the score
are simultaneous, and the log in the partner prime count is kept
locally on the same rectangles. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A88N11
open Finset Real Sift Base57 BQ16 Charge55
open C86N10 (core Good partners region big largeSurvivors)
open A86N09 (weight z)
open Product85 (payment)
open Next75A03 (interval)
open V04 (size)
open A85N11 (adjusted)
open private Article169.Next75A03.mem_interval from Next75A03
open private Article169.A85N10.pos_interval from A85N10
open private Article169.BQ16.side_eq from Route60.Q16
variable {N i j m p : ℕ} {S : Finset ℕ}

def hi (i : ℕ) := (1801-i)/2
def hat (i j : ℕ) : ℕ :=
  min (356*1800) (min (2000*(i+1)-233*1800) (2000*(i+j+2)-822*1800))
def quote (i j : ℕ) := 2 + (40010000*hat i j)/(i*j*(1800-(i+j+2)))
def running (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => running f a n + f (a+n)
def start (trim : Bool) (i : ℕ) := if trim then max i (808-i) else i
def tab (trim : Bool) (i : ℕ) := running (quote i) (start trim i) (hi i-start trim i)
def mid := running (tab true) 304 227
set_option maxHeartbeats 50000000 in
theorem computeMid : mid = 4025738703 := by decide +kernel
def whole := running (tab false) 300 300
set_option maxHeartbeats 50000000 in
theorem compute : whole = 4625138978 := by decide +kernel

open GoldbachBelowTwo.Lower170
open Wider51

theorem running_eq (f : ℕ → ℕ) (a n : ℕ) :
    running f a n = ∑ i ∈ Ico a (a+n), f i := by
  induction n with
  | zero => simp [running]
  | succ n ih =>
    rw [running,ih,← Nat.add_assoc,sum_Ico_succ_top (by omega)]

def span (i j : ℕ) := 1800-(i+j+2)
def floorX (i : ℕ) : ℝ := i / 1800
def ceilX (i : ℕ) : ℝ := ((i:ℝ)+1) / 1800
def band (N i : ℕ) := interval N (floorX i) (ceilX i)
def products (N i j : ℕ) := (((band N i) ×ˢ (band N j)).image
    fun t => t.1*t.2).filter fun m => m ≤ N
def grid (i j : ℕ) := 300 ≤ i ∧ i < 600 ∧ i ≤ j ∧ j < hi i

private theorem limits (hg : grid i j) : 300 ≤ j ∧ 570 ≤ span i j ∧
    (span i j:ℝ) = 1800-((i:ℝ)+j+2) := by
  unfold grid hi at hg
  unfold span
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.cast_sub (by omega : i+j+2 ≤ 1800)]
  push_cast; rfl

private theorem good (hn : threshold ≤ N) (hg : grid i j) : Good N (products N i j) := by
  intro m hm
  obtain ⟨hm,hN⟩ := mem_filter.mp hm
  obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hm
  obtain ⟨hr,hs⟩ := mem_product.mp h
  obtain ⟨pr,lr,_⟩ := Article169.A85N10.pos_interval hn hr
  obtain ⟨ps,ls,_⟩ := Article169.A85N10.pos_interval hn hs
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have h0 : (300:ℝ) ≤ i := by exact_mod_cast hg.1
  have h1 : (300:ℝ) ≤ j := by exact_mod_cast (limits hg).1
  unfold floorX at lr ls
  have ⟨hw,hc⟩ := C86N10.eligible hn pr ((le_div_iff₀ hL).mp
    (show 0.166633 ≤ size N r by linarith only [h0,lr]))
  have hd := (C86N10.eligible hn ps ((le_div_iff₀ hL).mp
    (show 0.166633 ≤ size N s by linarith only [h1,ls]))).2
  exact ⟨hw.trans_le (Nat.le_mul_of_pos_right _ ps.pos),hN,
    fun q hq => (hc q hq).mul_left (hd q hq)⟩

private theorem lower_log (hn : threshold ≤ N) (hg : grid i j) (hm : m ∈ products N i j) :
    (span i j:ℝ)/1800 * log N ≤ log ((N:ℝ)/m) := by
  obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
  obtain ⟨hr,hs⟩ := mem_product.mp h
  obtain ⟨pr,_,ur⟩ := Article169.A85N10.pos_interval hn hr
  obtain ⟨ps,_,us⟩ := Article169.A85N10.pos_interval hn hs
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hN : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn))
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr pr.pos
  have hq : (0:ℝ) < s := Nat.cast_pos.mpr ps.pos
  change _ ≤ log ((N:ℝ)/(↑(r*s:ℕ):ℝ))
  rw [Nat.cast_mul,log_div hN.ne' (mul_pos hp hq).ne',log_mul hp.ne' hq.ne',(limits hg).2.2]
  unfold size ceilX at ur us
  linarith only [(div_lt_iff₀ hL).mp ur,(div_lt_iff₀ hL).mp us]

private theorem partners_bound (hn : threshold ≤ N) (hg : grid i j) (hm : m ∈ products N i j) :
    (partners N m).card * log N * (span i j:ℝ) ≤ 1800 * 1.00002 * N * (m:ℝ)⁻¹ := by
  have hlog := lower_log hn hg hm
  have hL := Grid80.tall hn
  have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (good hn hg m hm).1)
  have hN : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn))
  have hl : 10^38 ≤ log ((N:ℝ)/m) := by
    have hs : (570:ℝ) ≤ span i j := by exact_mod_cast (limits hg).2.1
    linarith only [hlog,hL,mul_le_mul_of_nonneg_right hs (log_natCast_nonneg N)]
  have hp := A86N16.prime_count (x := (N:ℝ)/m)
    (by linarith only [hl,log_le_sub_one_of_pos (div_pos hN hm0)]) hl (partners N m) (by
      intro t ht
      obtain ⟨ht,hm'⟩ := mem_filter.mp ht
      refine ⟨(mem_filter.mp (mem_filter.mp ht).1).2,(le_div_iff₀ hm0).mpr ?_⟩
      rw [mul_comm]
      exact_mod_cast hm')
  have h := (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) (partners N m).card)).trans hp
  rw [div_eq_mul_inv (N:ℝ)] at h
  linarith only [h]

private theorem band_mass (hn : threshold ≤ N) (hi : 300 ≤ i) :
    (∑ r ∈ band N i, (r:ℝ)⁻¹) ≤ 1.00000001 / i := by
  have hv : (300:ℝ) ≤ i := by exact_mod_cast hi
  have hm := C86N10.harm (S:=band N i) (a:=floorX i) (b:=ceilX i) hn
    (by unfold floorX; linarith only [hv]) (by unfold floorX ceilX; linarith) (by
      intro r hr
      obtain ⟨pr,h1,h2⟩ := Article169.A85N10.pos_interval hn hr
      exact ⟨pr,h1,h2.le⟩)
  refine hm.trans ?_
  unfold floorX ceilX
  rw [div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem volume (hn : threshold ≤ N) (hg : grid i j) :
    (∑ m ∈ products N i j, (m:ℝ)⁻¹) ≤ (1.00000001 / i) * (1.00000001 / j) := by
  let T := band N i ×ˢ band N j
  let f : ℕ × ℕ → ℕ := fun t => t.1*t.2
  let g : ℕ → ℝ := fun m => (m:ℝ)⁻¹
  have hs : products N i j ⊆ T.image f := filter_subset _ _
  refine (sum_le_sum_of_subset_of_nonneg hs (f:=g) (fun m _ _ => by unfold g; positivity)).trans ?_
  refine (sum_image_le_of_nonneg (s:=T) (g:=f) (f:=g) (fun m _ => by unfold g; positivity)).trans ?_
  unfold T f g
  rw [sum_product]
  simp only [Nat.cast_mul,mul_inv]
  rw [← sum_mul_sum]
  exact mul_le_mul (band_mass hn hg.1) (band_mass hn (limits hg).1)
    (sum_nonneg fun _ _ => by positivity) (by positivity)

private theorem index_pos (hg : grid i j) :
    0 < i ∧ 0 < j ∧ 0 < span i j := by
  have h := limits hg
  have := hg.1
  omega

private theorem main (hn : threshold ≤ N) (hg : grid i j) :
    8.001618 * CN N / log N * (region N (products N i j)).card ≤
      8.002 * 1800 / ((i:ℝ)*j*span i j) * H N := by
  let S := products N i j
  have eq : ((region N S).card:ℝ) = ∑ r ∈ S, ((partners N r).card:ℝ) := by
    rw [region,← sum_boole,sum_product]
    exact sum_congr rfl fun r _ => by rw [sum_boole]; rfl
  have h := sum_le_sum (s:=S) (fun r hr => partners_bound hn hg hr)
  rw [← sum_mul,← sum_mul,← mul_sum,← eq] at h
  have hv := h.trans (mul_le_mul_of_nonneg_left (volume hn hg) (by positivity))
  obtain ⟨hi,hj,hs⟩ := index_pos hg
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hh : 0 ≤ H N := (P13.hpos (above hn)).le
  have hk := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 8.001618 * CN N / (log N ^ 2 * (span i j:ℝ)) by positivity)
  refine le_trans (le_of_eq ?_) (hk.trans ?_)
  · unfold S
    field_simp
  refine le_trans (b:=(8.001618 * 1.00002 * 1.00000001^2 * 1800) /
    ((i:ℝ)*j*span i j) * H N) (le_of_eq ?_) ?_
  · unfold H
    ring
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hh

def points (N i j : ℕ) := range (z N+1) ∪
  (largeSurvivors N (products N i j)).image (fun t => N-t.1*t.2)

theorem count (hn : threshold ≤ N) (he : Even N) (hg : grid i j) :
    ((points N i j).card:ℝ) ≤
      8.002 * 1800 / ((i:ℝ)*j*span i j) * H N + H N / 10^12 := by
  let S := products N i j
  have e : ((largeSurvivors N S).card:ℝ) =
      ∑ t ∈ largeSurvivors N S, payment N (weight N) t := by
    unfold largeSurvivors
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun t ht =>
      C86N10.prime_eq hn (mem_filter.mp ht).1 (mem_filter.mp ht).2)]
    simp
  have h := sum_le_sum_of_subset_of_nonneg
    (f:=payment N (weight N))
    (show largeSurvivors N S ⊆ region N S from fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1)
    (fun t ht _ => le_trans (by unfold siftInd; split <;> norm_num) (C86N10.dominates hn ht))
  have huv : (points N i j).card ≤ z N+1+(largeSurvivors N S).card :=
    (card_union_le _ _).trans (Nat.add_le_add (card_range _).le card_image_le)
  have h' := Nat.cast_le (α:=ℝ) |>.mpr huv
  push_cast at h'
  have hh := h.trans (C86N10.switch_bound hn he (good hn hg))
  unfold S at *
  linarith only [h',e,hh,Product86.cutoff_small hn,main hn hg,P13.hpos (above hn)]

def rate (i j : ℕ) : ℝ := (hat i j:ℝ)/(2000*1800)
theorem round_up (hg : grid i j) :
    rate i j * (8.002 * 1800 / ((i:ℝ)*j*span i j)) + 1/10^12 ≤
      (quote i j:ℝ) / 10^10 := by
  obtain ⟨hi,hj,hs⟩ := index_pos hg
  have h : (40010000*hat i j:ℕ) < (40010000*hat i j)/(i*j*span i j) * (i*j*span i j) + i*j*span i j :=
    Nat.lt_div_mul_add (by positivity)
  have h' := Nat.cast_lt (α:=ℝ) |>.mpr h
  have hc : 40010000 * (hat i j:ℝ) / ((i:ℝ)*j*span i j) ≤
      ((↑(40010000*hat i j/(i*j*span i j):ℕ)):ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    rw [add_mul,one_mul]
    exact_mod_cast h.le
  unfold quote
  rw [Nat.cast_add,Nat.cast_ofNat]
  change _ ≤ (2 + ((↑(40010000*hat i j/(i*j*span i j):ℕ)):ℝ))/10^10
  unfold rate
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc]

def tile (N i j : ℕ) := (points N i j).filter fun p => adjusted N p ≤ rate i j

theorem tile_price (hn : threshold ≤ N) (he : Even N) (hg : grid i j) :
    ∑ p ∈ tile N i j, max (adjusted N p) 0 ≤
      (quote i j:ℝ) / 10^10 * H N := by
  have hm : 0 ≤ rate i j := by unfold rate; positivity
  have hh : 0 ≤ H N := (P13.hpos (above hn)).le
  have hr : rate i j ≤ 1 := by
    have hb : (hat i j:ℝ) ≤ 356*1800 := by exact_mod_cast (min_le_left (356*1800) _ : hat i j ≤ _)
    unfold rate
    linarith only [hb]
  have hc := (Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (show tile N i j ⊆ points N i j from filter_subset _ _))).trans (count hn he hg)
  refine (sum_le_sum (s:=tile N i j) fun p hp => max_le (mem_filter.mp hp).2 hm).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc hm).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (round_up hg) hh,mul_le_mul_of_nonneg_right hr hh]

#print axioms compute
#print axioms tile_price

open private Article169.C86N01.good from C86N01
open C86N01 (blank)
def index (N r : ℕ) := ⌊1800 * size N r⌋₊

private theorem floor_facts {r : ℕ} (hr : 0 ≤ size N r) :
    (index N r:ℝ) ≤ 1800 * size N r ∧ 1800 * size N r < (index N r:ℝ)+1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

private theorem row_price (hn : threshold ≤ N) (hp : p ∈ blank N)
    {r s : ℕ} (hr : r ∈ (N-p).primeFactors) (hs : s ∈ (N-p).primeFactors)
    (hne : r ≠ s) (hx : size N r < ceilX i) (hy : size N s < ceilX j) :
    adjusted N p ≤ rate i j := by
  have h := (Article169.C86N01.good hn hp).2.2.1
  unfold score at h
  have hsub : ({r,s} : Finset ℕ) ⊆ (N-p).primeFactors := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hr,hs⟩
  have hc : ∑ t ∈ ({r,s} : Finset ℕ), Base57.pay N t ≤ Base57.cost N p :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
  rw [sum_pair hne] at hc
  have hr0 : 0 ≤ pay N r := le_max_left _ _
  have hs0 : 0 ≤ pay N s := le_max_left _ _
  have hr1 : 0.2945 - size N r ≤ pay N r := le_max_right _ _
  have hs1 : 0.2945 - size N s ≤ pay N s := le_max_right _ _
  unfold rate hat
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2000*1800),Nat.cast_min,Nat.cast_min]
  unfold ceilX at hx hy
  refine le_min ?_ (le_min ?_ ?_)
  · push_cast
    linarith only [h,hc,hr0,hs0]
  · have hx' : 2000*((i:ℝ)+1) ≤ (↑(2000*(i+1)-233*1800:ℕ):ℝ) + 233*1800 := by
      exact_mod_cast (show 2000*(i+1) ≤ 2000*(i+1)-233*1800+233*1800 by omega)
    linarith only [h,hc,hr1,hs0,hx,hx']
  · have hy' : 2000*((i:ℝ)+j+2) ≤ (↑(2000*(i+j+2)-822*1800:ℕ):ℝ) + 822*1800 := by
      exact_mod_cast (show 2000*(i+j+2) ≤ 2000*(i+j+2)-822*1800+822*1800 by omega)
    linarith only [h,hc,hr1,hs1,hx,hy,hy']

theorem locate (hn : threshold ≤ N) (hp : p ∈ blank N) :
    ∃ i j, grid i j ∧ p ∈ tile N i j ∧
      ((∀ q ∈ (N-p).primeFactors, size N q < 0.55) → 808 ≤ i+j) ∧
      ∃ r ∈ (N-p).primeFactors, i = index N r ∧ ∀ t ∈ (N-p).primeFactors, size N r ≤ size N t := by
  have hcore : p ∈ core N 0.16675 := mem_filter.mpr
    ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1,fun t ht => ((C86N01.geometry hn hp).2 t ht).2.2⟩
  obtain ⟨r,s,q,pr,ps,pq,hr,hrs,hsq,hl,hu,heq,hmin,hrm,hsm,hne⟩ := C86N10.triple hn hcore
  let i := index N r
  let j := index N s
  obtain ⟨lr,ur⟩ := floor_facts (show 0 ≤ size N r by linarith only [hr])
  obtain ⟨ls,us⟩ := floor_facts (show 0 ≤ size N s by linarith only [hr,hrs])
  have g : grid i j := by
    have h1 : (299:ℝ) < i := by unfold i; linarith only [hr,ur]
    have h2 : (i:ℝ) < 600 := by unfold i; linarith only [lr,hu,hrs,hsq]
    have h3 : (i:ℝ) < j+1 := by unfold i j; linarith only [lr,us,hrs]
    have h4 : (i:ℝ)+2*j < 1800 := by unfold i j; linarith only [lr,ls,hu,hsq]
    have h1' : 299 < i := by exact_mod_cast h1
    have h2' : i < 600 := by exact_mod_cast h2
    have h3' : i < j+1 := by exact_mod_cast h3
    have h4' : i+2*j < 1800 := by exact_mod_cast h4
    unfold grid hi
    omega
  have ur' : size N r < ceilX i := by unfold ceilX i; linarith only [ur]
  have us' : size N s < ceilX j := by unfold ceilX j; linarith only [us]
  have hw : (∀ q ∈ (N-p).primeFactors, size N q < 0.55) → 808 ≤ i+j := by
    intro all
    have hm : q ∈ (N-p).primeFactors := by
      rw [← heq]
      exact Nat.mem_primeFactors.mpr ⟨pq,dvd_mul_left _ _,(Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pq.pos).ne'⟩
    have hh : (807:ℝ) < (i:ℝ)+j := by
      unfold i j
      linarith only [hl,all q hm,ur,us]
    have hva : 807 < i+j := by exact_mod_cast hh
    omega
  refine ⟨i,j,g,mem_filter.mpr ⟨?_,row_price hn hp hrm hsm hne ur' us'⟩,hw,r,hrm,rfl,hmin⟩
  by_cases hz : p ≤ z N
  · exact mem_union.mpr (Or.inl (mem_range.mpr (by omega)))
  obtain ⟨hm,pp⟩ := mem_filter.mp (C86N10.facts hn hcore).1
  have hil := mem_range.mp hm
  have hm' : r*s ≤ N := (Nat.le_mul_of_pos_right _ pq.pos).trans (heq.le.trans (Nat.sub_le _ _))
  have hq' : q < N := lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (Nat.mul_pos pr.pos ps.pos)).trans heq.le)
    (Nat.sub_lt (pp.pos.trans hil) pp.pos)
  have hq : q ∈ big N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hq',pq⟩,
    (lt_div_iff₀ (show 0 < log N by linarith only [Grid80.tall hn])).mp
      (show 0.33333329 < size N q by linarith only [hl,hrs,hsq])⟩
  have hm : r*s ∈ products N i j := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(r,s),mem_product.mpr ⟨?_,?_⟩,rfl⟩,hm'⟩
    · exact Article169.Next75A03.mem_interval hn pr (by unfold floorX i; linarith only [lr]) ur'
    · exact Article169.Next75A03.mem_interval hn ps (by unfold floorX j; linarith only [ls]) us'
  have eq : N-r*s*q = p := by omega
  refine mem_union.mpr (Or.inr (mem_image.mpr ⟨(r*s,q),?_,eq⟩))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hm,hq⟩,
    heq.le.trans (Nat.sub_le _ _)⟩,show (N-r*s*q).Prime by rwa [eq]⟩,
    show z N < N-r*s*q by omega⟩

private theorem over_union (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p)
    (I : Finset ℕ) (A : ℕ → Finset ℕ) :
    ∑ p ∈ I.biUnion A, f p ≤ ∑ i ∈ I, ∑ p ∈ A i, f p := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have h := sum_union_inter (s₁:=A i) (s₂:=I.biUnion A) (f:=f)
    exact (le_add_of_nonneg_right (sum_nonneg (s:=A i ∩ I.biUnion A)
      (f:=f) (fun p _ => hf p))).trans (h.le.trans (add_le_add le_rfl ih))

theorem mesh (hn : threshold ≤ N) (he : Even N) {a b : ℕ}
    (trim : Bool) (ht : trim = true → ∀ p ∈ S, ∀ q ∈ (N-p).primeFactors, size N q < 0.55)
    (ha : 300 ≤ a) (hb : b ≤ 600) (hab : a ≤ b) (hs : S ⊆ blank N)
    (hr : ∀ p ∈ S, ∀ r ∈ (N-p).primeFactors, (∀ t ∈ (N-p).primeFactors, size N r ≤ size N t) →
      a ≤ index N r ∧ index N r < b) :
    Cut87.bill N S ≤ (running (tab trim) a (b-a):ℝ) / 10^10 * H N := by
  let I := Ico a b
  let J := fun i => Ico (start trim i) (hi i)
  let rows := fun i => (J i).biUnion (tile N i)
  let f := fun p => max (adjusted N p) 0
  have hnn : ∀ p, 0 ≤ f p := fun _ => le_max_right _ _
  have sub : S ⊆ I.biUnion rows := by
    intro p hp
    obtain ⟨i,j,g,hij,hw,r,hri,hi',hm⟩ := locate hn (hs hp)
    have h := hr p hp r hri hm
    rw [← hi'] at h
    have hj : start trim i ≤ j := by
      unfold start
      split
      · rename_i heq
        have := hw (ht heq p hp)
        exact max_le g.2.2.1 (by omega)
      exact g.2.2.1
    exact mem_biUnion.mpr ⟨i,mem_Ico.mpr h,
      mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨hj,g.2.2.2⟩,hij⟩⟩
  refine (sum_le_sum (s:=S) fun p _ => le_max_left (adjusted N p) 0).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg sub (f:=f) fun p _ _ => hnn p).trans ?_
  refine (over_union f hnn I rows).trans ?_
  rw [running_eq,Nat.add_sub_of_le hab,Nat.cast_sum,sum_div,sum_mul]
  refine sum_le_sum fun i hi' => ?_
  obtain ⟨hil,hiu⟩ := mem_Ico.mp hi'
  have h' : start trim i ≤ hi i := by unfold hi start; split <;> omega
  rw [tab,running_eq,Nat.add_sub_of_le h',Nat.cast_sum,sum_div,sum_mul]
  refine (over_union f hnn (J i) (tile N i)).trans ?_
  refine sum_le_sum fun j hj => tile_price hn he ⟨ha.trans hil,hiu.trans_le hb,?_,(mem_Ico.mp hj).2⟩
  have h := (mem_Ico.mp hj).1
  unfold start at h
  split at h <;> omega

theorem bare (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (blank N) ≤ 0.4625138978 * H N := by
  have h := mesh (a:=300) (b:=600) hn he false (by simp) le_rfl le_rfl (by decide)
    (Subset.refl (blank N)) (by
      intro p hp r hr hm
      have hu := ((C86N01.geometry hn hp).2 r hr).2.2
      obtain ⟨i,j,g,_,_,s,hs,hsi,hmin⟩ := locate hn hp
      have eq : size N r = size N s := le_antisymm (hm _ hs) (hmin _ hr)
      rw [hsi] at g
      unfold index at g ⊢
      rw [eq]
      exact ⟨g.1,g.2.1⟩)
  change Cut87.bill N (blank N) ≤ (whole:ℝ)/10^10 * H N at h
  rw [compute] at h
  norm_num at h ⊢
  exact h

#print axioms locate
#print axioms mesh
#print axioms bare

open A81N07 (stage u)
open private Article169.A81N07.mid_cnt Article169.A81N07.cnt
  Article169.A81N07.free_sub from A81N07
open private Article169.C86N02.rate_nn from C86N02
open private Article169.C86N08.receipt_lower from C86N08

/-- Keep the actual late cost off the unmarked branch, and the entire
negative part of the unmarked branch. -/
def keep (N p : ℕ) :=
  if Base60.b N p = 0 ∧ u N p = 0 then max (-adjusted N p) 0
  else C86N02.latePay N p

def signedSaving (N : ℕ) :=
  (∑ p ∈ Unified77.free N, keep N p) + 0.0115 * Fine66.cube N 2 +
  0.356 * A78N17.plus00 N + Balance87.credit N +
  ∑ p ∈ stage N \ Unified77.free N, C86N02.debit N p

theorem signedSaving_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ signedSaving N := by
  have hk : ∀ p, 0 ≤ keep N p := by
    intro p
    unfold keep
    split
    · exact le_max_right _ _
    exact sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  unfold signedSaving
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (sum_nonneg fun p _ => hk p)
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _)))
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))) (Balance87.credit_nn hn he))
    (sum_nonneg fun _ _ => sum_nonneg fun _ h => Article169.C86N02.rate_nn hn (mem_filter.mp h).1)

def fee (N p : ℕ) : ℝ := 0.178 * (Base60.b N p).choose 2 +
    0.0115 * (countAt N p 2).choose 3
def cap (N p : ℕ) : ℝ := 0.178 * ((Base60.b N p:ℝ) -
    ((Base60.b N p).choose 2:ℝ) + ((Base60.b N p).choose 3:ℝ))

private theorem table : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 1 ≤ b →
    17800 + 5085*(b*t) + 17800*b.choose 2 ≤ 17800*b + 17800*b.choose 3 + 17800*t := by
  decide +kernel

private theorem cap_nn (hp : p ∈ V20.survivors N) : 0 ≤ cap N p := by
  have h := Clip76.cap hp
  have hv := Article169.BQ16.side_eq hp
  by_cases hb : Base60.b N p = 0
  · simp [cap,hb]
  have ht := Nat.cast_le (α:=ℝ) |>.mpr
    (table (Base60.b N p) (mem_range.mpr (by omega)) 0 (by decide) (by omega) (by omega))
  push_cast at ht
  unfold cap
  linarith only [ht]

theorem signed_row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    C86N02.row N p + fee N p + keep N p + 0.05085 * A81N07.hits N p ≤
      (if p ∈ blank N then adjusted N p else 0) + cap N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hv := Article169.BQ16.side_eq hs
  have hb : Base60.b N p + u N p ≤ 11 := by
    unfold u
    have := Clip76.cap hs
    omega
  have hblank : p ∈ blank N ↔ 0 < adjusted N p ∧ Base60.b N p = 0 ∧ u N p = 0 := by
    simp only [blank,B86N11.thin,A85N11.live,mem_filter,hf,true_and]
    constructor
    · rintro ⟨⟨h,_⟩,h'⟩
      exact ⟨h,h'⟩
    rintro ⟨h,h'⟩
    exact ⟨⟨h,by omega⟩,h'⟩
  simp only [hblank]
  by_cases hz : Base60.b N p = 0
  · by_cases hu : u N p = 0
    · have hm : (C86N02.marks N p).card = 0 := (Article169.A81N07.mid_cnt hn p).trans hu
      have hd : C86N02.debit N p = 0 := by
        rw [C86N02.debit,card_eq_zero.mp hm,sum_empty]
      have hy : countAt N p 2 = 0 := by omega
      have hx := A85N11.adjusted_eq hf hn
      rw [C86N02.raw_split hn hf] at hx
      simp [hd,A81N07.hits,hz,hu,hy] at hx
      simp [C86N02.row,fee,keep,cap,A81N07.hits,hz,hu,hy]
      split
      · rename_i h
        rw [max_eq_right (by linarith only [h])]
        linarith only [hx]
      · rename_i h
        rw [max_eq_left (by linarith only [h])]
        linarith only [hx]
    have ht : (1:ℝ) ≤ u N p := by exact_mod_cast (show 1 ≤ u N p by omega)
    simp [C86N02.row,fee,keep,cap,A81N07.hits,hz,hu]
    linarith only [ht]
  have ht := Nat.cast_le (α:=ℝ) |>.mpr
    (table (Base60.b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
      hb (by omega))
  push_cast at ht
  simp [C86N02.row,fee,keep,cap,A81N07.hits,hz]
  linarith only [ht]

private theorem paid (hn : threshold ≤ N) :
    Close87.left N + signedSaving N + 0.178 * A86N11.countPairs N +
      0.05085 * (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤
      Cut87.bill N (blank N) + ∑ p ∈ stage N, cap N p := by
  have hs : Unified77.free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have ht : Unified77.free N ⊆ V20.survivors N :=
    fun _ hf => (mem_inter.mp (Support77.clean hn hf)).1
  have hc := sum_le_sum_of_subset_of_nonneg hs (f:=cap N)
    (fun p hp _ => cap_nn (mem_filter.mp hp).1)
  have hb : (Unified77.free N).filter (fun p => p ∈ blank N) = blank N := by
    ext p
    rw [mem_filter,and_iff_right_of_imp]
    intro h
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have h := sum_le_sum fun p (hp : p ∈ Unified77.free N) => signed_row hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hb] at h
  have hp : (∑ p ∈ V20.survivors N \ Unified77.free N, (Balance78.fee N p + A85N11.pair N p +
      0.0221 * (Base60.b N p).choose 2)) =
        ∑ p ∈ V20.survivors N \ Unified77.free N, fee N p := by
    refine sum_congr rfl fun p h => ?_
    unfold fee
    linarith only [A85N11.paid_pair (mem_sdiff.mp h).1]
  have hx := C86N02.net_identity hn
  rw [C86N02.outside,hp,sum_sdiff_eq_sub ht] at hx
  have heq : (∑ p ∈ V20.survivors N, fee N p) =
      0.178 * A86N11.countPairs N + 0.0115 * Fine66.cube N 2 := by
    rw [A86N11.pair_count,Fine66.cube]
    simp only [fee,sum_add_distrib,← mul_sum]
  unfold Close87.left Panel87.credit signedSaving Cut87.bill
  linarith only [h,hc,hx,heq]

theorem side (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + signedSaving N ≤ Cut87.bill N (blank N) + 0.409878 * H N := by
  have h3 := (sum_le_sum_of_subset_of_nonneg (s:=stage N) (t:=V20.survivors N)
    (f:=fun p => ((Base60.b N p).choose 3:ℝ)) (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
    (C86N03.cube_upper hn he)
  have h := paid hn
  simp only [cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  have hu := C86N08.singles_upper hn he
  have hl := C86N08.stage_lower hn he
  unfold C86N08.singles at hu
  unfold C86N08.stagePairs at hl
  linarith only [h,hu,hl,h3,C86N08.pairs_lower hn he,A86N11.incidence hn he,P13.hpos (above hn)]

theorem left_price (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + signedSaving N ≤ 0.8723918978 * H N := by
  linarith only [side hn he,bare hn he]

theorem shift (hn : threshold ≤ N) (he : Even N) :
    Balance87.thinNet N ≤ Close87.left N + 0.08228827 * H N := by
  have h : C86N02.rest N + C86N02.bill N = B86N11.due N := sum_sdiff (filter_subset _ _)
  unfold Balance87.thinNet Close87.left Panel87.credit C86N02.credit B86N11.refund B86N11.spare
  linarith only [h,C86N02.joint_upper hn he,Article169.C86N08.receipt_lower hn,
    A86N11.incidence hn he,P13.hpos (above hn)]

theorem whole_price (hn : threshold ≤ N) (he : Even N) :
    Balance87.thinNet N + signedSaving N ≤ 0.9546801678 * H N := by
  linarith only [left_price hn he,shift hn he]

#print axioms signed_row
#print axioms side
#print axioms left_price
#print axioms whole_price

open Panel87 (remaining)
def inner (N : ℕ) := remaining N ∩ blank N

theorem inner_shape (hn : threshold ≤ N) (hp : p ∈ inner N) :
    (∀ q ∈ (N-p).primeFactors, size N q < 0.55) ∧
    (∀ r ∈ (N-p).primeFactors, (∀ t ∈ (N-p).primeFactors, size N r ≤ size N t) →
      304 ≤ index N r ∧ index N r < 531) := by
  obtain ⟨hp,hb⟩ := mem_inter.mp hp
  have hz := (mem_filter.mp hb).2.1
  obtain ⟨_,_,h⟩ := Panel87.shape hn hp
  obtain ⟨_,_,hmin,⟨q,hq,hu⟩,hl⟩ := h.resolve_right (fun h => by omega)
  refine ⟨hl,?_⟩
  intro r hr hleast
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hrm : (N-p).minFac ≤ r := Nat.minFac_le_of_dvd pr.two_le hd
  have hs : size N (N-p).minFac ≤ size N r :=
    div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _))
      (Nat.cast_le.mpr hrm)) (log_natCast_nonneg N)
  obtain ⟨h1,h2⟩ := floor_facts (show 0 ≤ size N r by linarith only [hmin,hs])
  have hlo : (303:ℝ) < index N r := by linarith only [hmin,hs,h2]
  have hup : (index N r:ℝ) < 531 := by linarith only [h1,hleast q hq,hu]
  have hv : 303 < index N r := by exact_mod_cast hlo
  exact ⟨by omega,by exact_mod_cast hup⟩

theorem inner_price (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (inner N) ≤ 0.4025738703 * H N := by
  have h := mesh (a:=304) (b:=531) (S:=inner N) hn he true
    (fun _ _ hp => (inner_shape hn hp).1) (by decide) (by decide) (by decide)
    inter_subset_right (fun _ hp => (inner_shape hn hp).2)
  change Cut87.bill N (inner N) ≤ (mid:ℝ)/10^10 * H N at h
  rw [computeMid] at h
  norm_num at h ⊢
  exact h

theorem marked (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (Cut87.plain N \ blank N) - Panel87.credit N + signedSaving N ≤
      0.409878 * H N := by
  have hs : blank N ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
    have := (mem_filter.mp h).2.2
    omega
  unfold Cut87.bill
  rw [sum_sdiff_eq_sub hs]
  have h := side hn he
  change Cut87.bill N (Cut87.plain N) - Panel87.credit N + signedSaving N ≤
    Cut87.bill N (blank N) + 0.409878 * H N at h
  unfold Cut87.bill at h
  linarith only [h]

def removed (N : ℕ) := (Cut87.plain N \ blank N) \ remaining N

theorem panel_split (N : ℕ) :
    Close87.net N + Cut87.bill N (removed N) =
      Cut87.bill N (Cut87.plain N \ blank N) - Panel87.credit N + Cut87.bill N (inner N) := by
  have hs : remaining N ⊆ Cut87.plain N :=
    fun _ h => (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1).1).1
  have ht : remaining N \ blank N ⊆ Cut87.plain N \ blank N :=
    fun _ h => mem_sdiff.mpr ⟨hs (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have eq : removed N = (Cut87.plain N \ blank N) \ (remaining N \ blank N) := by
    ext p
    simp only [removed,mem_sdiff]
    tauto
  have hde : remaining N \ blank N = remaining N \ inner N := by
    ext p
    simp only [inner,mem_sdiff,mem_inter]
    tauto
  unfold Close87.net Cut87.bill
  rw [eq,sum_sdiff_eq_sub ht,hde,sum_sdiff_eq_sub (show inner N ⊆ remaining N from inter_subset_left)]
  ring

theorem panel_price (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Cut87.bill N (removed N) + signedSaving N ≤ 0.8124518703 * H N := by
  linarith only [marked hn he,inner_price hn he,panel_split N]

#print axioms computeMid
#print axioms inner_price
#print axioms marked
#print axioms panel_price

/-- The signed row is positive on exactly the plain support. -/
theorem positive (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    max (C86N02.row N p) 0 = if p ∈ Cut87.plain N then adjusted N p else 0 := by
  have eq (hb : Base60.b N p ≤ 1) (hu : u N p = 0) : adjusted N p = C86N02.row N p := by
    have hd : C86N02.debit N p = 0 := by
      have hm : (C86N02.marks N p).card = 0 := (Article169.A81N07.mid_cnt hn p).trans hu
      rw [C86N02.debit,card_eq_zero.mp hm,sum_empty]
    rw [A85N11.adjusted_eq hf hn,C86N02.raw_split hn hf,C86N02.row,A81N07.hits,hu,hd,
      Nat.choose_eq_zero_of_lt (show Base60.b N p < 2 by omega)]
    push_cast
    ring
  by_cases hp : p ∈ Cut87.plain N
  · rw [ite_eq_left hp]
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hp
    obtain ⟨hl,hbu⟩ := mem_filter.mp ht
    have hz : u N p = 0 := by
      by_contra h
      exact hs (mem_filter.mpr ⟨ht,by omega,by omega⟩)
    have ha := (mem_filter.mp hl).2
    rw [← eq (by omega) hz,max_eq_left ha.le]
  rw [ite_eq_right hp]
  apply max_eq_right
  by_contra! h
  obtain ⟨hu,hb,_⟩ := (C86N02.row_pos_iff hn hf).mp h
  have ha : 0 < adjusted N p := (eq hb hu).symm ▸ h
  exact hp (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hf,ha⟩,by omega⟩,
    fun ht => by have := (mem_filter.mp ht).2.2; omega⟩)

theorem positive_sum (hn : threshold ≤ N) :
    ∑ p ∈ Unified77.free N, max (C86N02.row N p) 0 = C86N02.rest N := by
  rw [sum_congr rfl (fun p hp => positive hn hp),← sum_filter]
  have hs : (Unified77.free N).filter (fun p => p ∈ Cut87.plain N) = Cut87.plain N := by
    ext p
    rw [mem_filter,and_iff_right_of_imp]
    intro h
    exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp h).1).1).1
  rw [hs]
  rfl

open private Article169.C86N03.single_sub Article169.C86N03.poly
  Article169.C86N03.pnn Article169.C86N03.bound_b from C86N03
open private Article169.A81N07.small_price from A81N07

theorem one_side (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (C86N03.single N) ≤ 0.464386615141 * H N := by
  have h3 := (sum_le_sum_of_subset_of_nonneg (s:=stage N) (t:=V20.survivors N)
    (f:=fun p => ((Base60.b N p).choose 3:ℝ)) (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
    (C86N03.cube_upper hn he)
  have hu := C86N08.singles_upper hn he
  have hl := C86N08.stage_lower hn he
  unfold C86N08.singles at hu
  unfold C86N08.stagePairs at hl
  have hc : (∑ p ∈ stage N, Article169.C86N03.poly 0.237333 0.178 (Base60.b N p)) ≤
      0.464386615141 * H N := by
    simp only [Article169.C86N03.poly,sum_add_distrib,sum_sub_distrib,← mul_sum]
    linarith only [hu,hl,h3,P13.hpos (above hn)]
  refine le_trans ?_ hc
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Article169.C86N03.single_sub hn)
    (fun p hp _ => Article169.C86N03.pnn (by
      have h := Article169.C86N03.bound_b (mem_filter.mp hp).1
      omega)))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hb,hu'⟩ := C86N03.single_shape hp
  have hf := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  rw [A85N11.adjusted_eq hf hn,A81N07.hits,hb,hu']
  norm_num [Article169.C86N03.poly,Nat.choose]
  linarith only [Article169.A81N07.small_price hn hf,Nat.cast_nonneg (α:=ℝ) (u N p),
    Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]

theorem rest_price (hn : threshold ≤ N) (he : Even N) :
    C86N02.rest N ≤ 0.926900512941 * H N := by
  have h : Cut87.plain N \ blank N = C86N03.single N := by
    ext p
    simp only [Cut87.plain,blank,C86N03.single,C86N02.single,mem_sdiff,mem_filter]
    by_cases ht : p ∈ B86N11.thin N
    · have := (mem_filter.mp ht).2
      simp only [ht,true_and]
      omega
    simp [ht]
  have hh := Cut87.cut N (Cut87.plain N) (blank N) (filter_subset _ _)
  rw [h] at hh
  change Cut87.bill N (Cut87.plain N) ≤ _
  linarith only [hh,one_side hn he,bare hn he]

theorem positive_price (hn : threshold ≤ N) (he : Even N) :
    ∑ p ∈ Unified77.free N, max (C86N02.row N p) 0 ≤ 0.926900512941 * H N :=
  (positive_sum hn).le.trans (rest_price hn he)

theorem removed_nn (N : ℕ) : 0 ≤ Cut87.bill N (removed N) := by
  refine sum_nonneg fun p hp => ?_
  have ht : p ∈ B86N11.thin N := (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hp).1).1).1
  exact (mem_filter.mp (mem_filter.mp ht).1).2.le

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Balance87.thinNet N ≤ 0.9546801678 * H N ∧
    Close87.left N ≤ 0.8723918978 * H N ∧
    Close87.net N ≤ 0.8124518703 * H N := by
  have hs := signedSaving_nn hn he
  exact ⟨by linarith only [whole_price hn he,hs],by linarith only [left_price hn he,hs],
    by linarith only [panel_price hn he,hs,removed_nn N]⟩

#print axioms positive_price
#print axioms absolute
end Article169.A88N11
