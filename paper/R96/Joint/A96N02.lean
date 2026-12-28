import Pair95
import B95N02
import B95N14

/-! Joint truncation of the actual four-prime count.
The two strips of the ordered quadruples can overlap. Their images after
reversal and direct projection occupy disjoint rows in the wide sieve.
We keep the intersection credit and give two independent estimates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8500000
open scoped Classical
namespace Article169.A96N02
open Real Finset
open B95N17 (Quad actual left quads Four)
open B95N14 (right top priceAt)
open Square94 (part)
open A86N05 (primitive)
variable {N : ℕ} {c : ℝ}

def low (N : ℕ) := (actual N).filter fun x => (x.1.1:ℝ) ≤ (N:ℝ)^(0.18:ℝ)
def high (N : ℕ) (c : ℝ) := (actual N).filter fun x => (N:ℝ)^c < (x.2.1:ℝ)
def removed (N : ℕ) (c : ℝ) := low N ∪ high N c
def residual (N : ℕ) (c : ℝ) := actual N \ removed N c
def both (N : ℕ) (c : ℝ) := low N ∩ high N c

theorem residual_eq (N : ℕ) (c : ℝ) :
    residual N c = (actual N).filter fun x =>
      (N:ℝ)^(0.18:ℝ) < (x.1.1:ℝ) ∧ (x.2.1:ℝ) ≤ (N:ℝ)^c := by
  ext x
  by_cases h : x ∈ actual N <;> simp [residual,removed,low,high,h]

theorem partition (N : ℕ) (c : ℝ) :
    ((residual N c).card:ℝ) + (removed N c).card = (actual N).card := by
  exact_mod_cast (card_sdiff_add_card_eq_card
    (show removed N c ⊆ actual N from union_subset (filter_subset _ _) (filter_subset _ _)))

theorem joint (N : ℕ) (c : ℝ) :
    ((removed N c).card:ℝ) + (both N c).card = (low N).card + ((high N c).card:ℝ) := by
  exact_mod_cast card_union_add_card_inter (low N) (high N c)

theorem low_sub (N : ℕ) :
    (low N).image left ⊆ B95N02.low N 0.18 := by
  intro m hm
  obtain ⟨⟨⟨a,b⟩,r,q⟩,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  obtain ⟨hx,ho⟩ := mem_filter.mp hx
  have hf : Four N a b r q := (mem_filter.mp hx).2
  have ha : (a*b).minFac ≤ a := Nat.minFac_le_of_dvd hf.1.two_le (dvd_mul_right _ _)
  exact mem_filter.mpr ⟨(mem_filter.mp (B95N17.of_four hf ho)).1,
    (Nat.cast_le.mpr ha).trans hu⟩

theorem high_sub (N : ℕ) (c : ℝ) :
    (high N c).image left ⊆ right N c := by
  intro m hm
  obtain ⟨⟨⟨a,b⟩,r,q⟩,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  obtain ⟨hx,ho⟩ := mem_filter.mp hx
  have hf : Four N a b r q := (mem_filter.mp hx).2
  have hm := (mem_filter.mp (B95N17.of_four hf ho)).1
  obtain ⟨_,_,pr,pq,_,hrq,_,e,_⟩ := hf
  refine mem_filter.mpr ⟨(mem_filter.mp hm).1,?_⟩
  intro p hp hd
  change p ∣ N-a*b at hd
  rw [show N-a*b = r*q by omega] at hd
  rcases hp.dvd_mul.mp hd with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq hp pr).mp h]
    exact hu
  rw [(Nat.prime_dvd_prime_iff_eq hp pq).mp h]
  exact lt_trans hu (Nat.cast_lt.mpr hrq)

def extraL (N : ℕ) := B95N02.low N 0.18 \ (low N).image left
def extraR (N : ℕ) (c : ℝ) := right N c \ (high N c).image left
def returned (N : ℕ) (c : ℝ) : ℝ :=
  ((both N c).card:ℝ) + (extraL N).card + (extraR N c).card

theorem charge (N : ℕ) (c : ℝ) :
    ((removed N c).card:ℝ) + returned N c =
      (B95N02.low N 0.18).card + ((right N c).card:ℝ) := by
  have hl : low N ⊆ quads N := (filter_subset _ _).trans (filter_subset _ _)
  have hr : high N c ⊆ quads N := (filter_subset _ _).trans (filter_subset _ _)
  have h := card_sdiff_add_card_eq_card (low_sub N)
  have g := card_sdiff_add_card_eq_card (high_sub N c)
  rw [card_image_of_injOn ((B95N17.unique N).mono hl)] at h
  rw [card_image_of_injOn ((B95N17.unique N).mono hr)] at g
  unfold returned extraL extraR
  rw [← h,← g,Nat.cast_add,Nat.cast_add]
  linarith only [joint N c]

def directCredit (N : ℕ) (c : ℝ) :=
  B95N02.refund N Transfer95.a 0.18 + B95N14.refund N c

theorem direct (hn : threshold ≤ N) (he : Even N) (hc : 1/6 ≤ c) (ht : c ≤ top) :
    ((removed N c).card:ℝ) + returned N c + directCredit N c <
      (0.744723384528095631 + priceAt c) * H N := by
  rw [charge N]
  unfold directCredit
  linarith only [B95N02.low18 hn he,B95N14.right_integral hn he hc ht]

open Annulus94 (small support tall)
open A88N05 (region)
open C86N05 (rem)
open A94N19 (screened live back)
open Distinct94 (outputs accepted)
open B95N02 (above18 keep dropped)

def middle (N : ℕ) (c : ℝ) :=
  (above18 N).filter fun (p : ℕ) => (p:ℝ) ≤ (N:ℝ)^c
def box (N : ℕ) (c : ℝ) := region (middle N c) (tall N) N
def midComp (N : ℕ) (c : ℝ) := (box N c).filter (screened N)
def midPrime (N : ℕ) (c : ℝ) := (box N c).filter fun x => (rem N x).Prime
def midRows (N : ℕ) (c : ℝ) := midComp N c ∪ midPrime N c
def midCredit (N : ℕ) (c : ℝ) :=
  (∑ x ∈ box N c, back N x) + A95N11.rebate N (middle N c) (tall N)
open private Article169.A94N20.eps from A94N20
def width (c : ℝ) :=
  1.00000000000000000000000000000000001 *
    (primitive 0.41175 - primitive c + Article169.A94N20.eps * A86N05.kernel c)
def volume (c : ℝ) := 1.1596118308183662606 - width c

theorem midCredit_nn (N : ℕ) (c : ℝ) : 0 ≤ midCredit N c :=
  add_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (A95N11.rebate_nn _ _ _)

theorem box_sub (N : ℕ) (c : ℝ) : box N c ⊆ keep N :=
  filter_subset_filter _ (product_subset_product (filter_subset _ _) (Subset.refl _))

theorem outside (hn : threshold ≤ N) (c : ℝ) :
    keep N \ box N c ⊆ B95N02.box N c 0.41175 := by
  intro x hx
  obtain ⟨h,hx⟩ := mem_sdiff.mp hx
  obtain ⟨h,hp⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp h
  have hs := (mem_filter.mp ha).1
  have hr : (N:ℝ)^c < (x.1:ℝ) := lt_of_not_ge fun hu =>
    hx (mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨ha,hu⟩,hb⟩,hp⟩)
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hl := log_lt_log (rpow_pos_of_pos hn' _) hr
  rw [log_rpow hn'] at hl
  obtain ⟨hq,pq,hb'⟩ := mem_filter.mp hb
  have hu := log_lt_log (rpow_pos_of_pos hn' _) hb'
  rw [log_rpow hn'] at hu
  have pr := (Wide94.facts hn hs).1
  have hrN : x.1 < N := lt_of_lt_of_le
    (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left pq.one_lt pr.pos : x.1 < x.1*x.2) hp
  have hL := A95N10.logpos hn
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr hrN,pr⟩,(le_div_iff₀ hL).mpr hl.le,(mem_filter.mp hs).2⟩,
    mem_filter.mpr ⟨hq,pq,?_⟩⟩,hp⟩
  unfold Transfer95.a
  linarith only [hL,hu]

theorem scale (hn : threshold ≤ N) (hc : 1/6 ≤ c) (ht : c ≤ 0.41175) :
    volume c * H N < CN N / log N * (box N c).card := by
  have hL := A95N10.logpos hn
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hp := div_pos hcn hL
  have h := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (outside hn c))).trans
    (B95N02.box_bound hn ((by norm_num [Transfer95.a] : Transfer95.a ≤ 1/6).trans hc) ht
      (by norm_num))
  rw [mul_right_comm (1.00000000000000000000000000000000001:ℝ)] at h
  have hd := mul_le_mul_of_nonneg_left h hp.le
  change _ ≤ CN N / log N * (width c * ((N:ℝ)/log N)) at hd
  rw [show CN N / log N * (width c * ((N:ℝ)/log N)) = width c * H N by unfold H; ring] at hd
  have hz := B95N02.scale hn
  rw [← card_sdiff_add_card_eq_card (box_sub N c),Nat.cast_add,mul_add] at hz
  unfold volume
  linarith only [hz,hd]

theorem mid_live (hn : threshold ≤ N) (c : ℝ) :
    (∑ x ∈ box N c, live N x) ≤ ((midPrime N c).card:ℝ) + 2 := by
  have hi : ((box N c).filter fun x => rem N x ≤ 1).card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (Composite94.residue_injective hn).mono
      ((filter_subset _ _).trans ((box_sub N c).trans (B95N02.keep_sub N)))
  have hs : (box N c).filter (fun x => (rem N x).Prime ∨ rem N x ≤ 1) =
      midPrime N c ∪ ((box N c).filter fun x => rem N x ≤ 1) := by
    rw [midPrime,filter_or]
  unfold live
  rw [sum_boole,hs]
  have u := Nat.cast_le (α:=ℝ) |>.mpr ((card_union_le (midPrime N c) _).trans
    (Nat.add_le_add le_rfl hi))
  simpa using u

theorem middle_lower (hn : threshold ≤ N) (he : Even N) (hc : 1/6 ≤ c) (ht : c ≤ 0.41175) :
    A95N11.rate * volume c * H N + midCredit N c <
      ((midRows N c).card:ℝ) + 2 + H N / 10^98 := by
  have hs : middle N c ⊆ support N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
  have ht' := (Cover94.tall_sub hn).trans (Annulus94.outer_sub hn)
  have h := A95N11.grouped hn he hs ht' (A88N05.band_above hn (by norm_num))
  have dis : Disjoint (midComp N c) (midPrime N c) :=
    disjoint_left.mpr fun _ ha hb => (mem_filter.mp ha).2.2.1 (mem_filter.mp hb).2
  rw [midRows,card_union_of_disjoint dis,Nat.cast_add]
  have hl := mid_live hn c
  have hv := mul_lt_mul_of_pos_left (scale hn hc ht) (by norm_num [A95N11.rate] : 0 < A95N11.rate)
  unfold A95N11.net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold midComp midCredit
  unfold box at hl hv ⊢
  linarith only [hl,hv,h]

/-- The low rows have their product on the left of the quadruple.  We
count their opposite residues together with the middle rows. -/
def front (N : ℕ) (c : ℝ) := dropped N ∪ midRows N c

theorem front_sub (N : ℕ) (c : ℝ) : front N c ⊆ Distinct94.W N := by
  have h := (box_sub N c).trans (B95N02.keep_sub N)
  exact union_subset (fun _ hx => mem_union_left _ ((filter_subset_filter _ sdiff_subset) hx))
    (union_subset_union (filter_subset_filter _ h) (filter_subset_filter _ h))

theorem separate (N : ℕ) (c : ℝ) : Disjoint (dropped N) (midRows N c) := by
  have h : midRows N c ⊆ box N c := union_subset (filter_subset _ _) (filter_subset _ _)
  exact disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (mem_filter.mp hx).1).2 (box_sub N c (h hy))

theorem front_le (hn : threshold ≤ N) (hc : 0.18 ≤ c)
    {x : ℕ × ℕ} (hx : x ∈ front N c) : (x.1:ℝ) ≤ (N:ℝ)^c := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨hw,hnk⟩ := mem_sdiff.mp (mem_filter.mp h).1
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hw).1
    have hl : (x.1:ℝ) ≤ (N:ℝ)^(0.18:ℝ) := le_of_not_gt fun ht =>
      hnk (mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨ha,ht⟩,hb⟩,(mem_filter.mp hw).2⟩)
    exact hl.trans (rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ N by exact_mod_cast (show 1 < N from above hn).le) hc)
  have hs : midRows N c ⊆ box N c := union_subset (filter_subset _ _) (filter_subset _ _)
  exact (mem_filter.mp (mem_product.mp (mem_filter.mp (hs h)).1).1).2

theorem disjoint_right (hn : threshold ≤ N) (hc : 0.18 ≤ c) :
    Disjoint ((front N c).image (rem N)) (right N c) := by
  refine disjoint_left.mpr fun m hm hr => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  have hs := Distinct94.W_sub N (front_sub N c hx)
  have hp := (Wide94.facts hn (mem_product.mp (mem_filter.mp hs).1).1).1
  have h := (mem_filter.mp hr).2
  unfold rem at h
  rw [Nat.sub_sub_self (mem_filter.mp hs).2] at h
  exact (not_lt.mpr (front_le hn hc hx)) (h x.1 hp (dvd_mul_right _ _))

def outsideRows (N : ℕ) (c : ℝ) :=
  outputs N \ ((front N c).image (rem N) ∪ right N c)

theorem output_eq (hn : threshold ≤ N) (hc : 0.18 ≤ c) :
    (outsideRows N c).card + ((dropped N).card + (midRows N c).card + (right N c).card) =
    (outputs N).card := by
  have hs : (front N c).image (rem N) ∪ right N c ⊆ outputs N := by
    apply union_subset
    · exact image_subset_image (fun _ hx => mem_union_left _ (front_sub N c hx))
    intro m hm
    have h := (mem_filter.mp hm).1
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have h := card_sdiff_add_card_eq_card hs
  have hi := (Composite94.residue_injective hn).mono
    (show front N c ⊆ Extent94.box N from (front_sub N c).trans (Distinct94.W_sub N))
  rw [card_union_of_disjoint (disjoint_right hn hc),card_image_of_injOn hi,
    show (front N c).card = _ from card_union_of_disjoint (separate N c)] at h
  exact h

theorem reverse_le (hn : threshold ≤ N) (he : Even N) :
    ((B95N02.low N 0.18).card:ℝ) <
      (dropped N).card + 0.00000000000000000101 * H N := by
  have h : (B95N02.low N 0.18).card ≤ (dropped N).card +
      (B95N02.low N (1/6)).card + (A95N14.low N).card :=
    (card_le_card (B95N02.reverse hn)).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)) le_rfl))
  have hv := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hv
  linarith only [hv,B95N02.rounding hn he,A95N14.low_bound hn,P13.hpos (above hn)]

def recovered (N : ℕ) (c : ℝ) : ℝ :=
  midCredit N c + (outsideRows N c).card + B95N20.credit N +
    (A93N10.hits N).card + (A95N18.supplement N).card

theorem recovered_nn (hn : threshold ≤ N) (he : Even N) (c : ℝ) : 0 ≤ recovered N c := by
  have h := midCredit_nn N c
  have h' := B95N20.credit_nn hn he
  unfold recovered
  positivity

def balance (c : ℝ) :=
  A95N11.rate * volume c - 6.07496212075695534655734 -
    3439258/10^12 - 0.00000000000000000102

theorem reverse_margin (hn : threshold ≤ N) (he : Even N) (hc : 0.18 ≤ c) (ht : c ≤ 0.41175) :
    (3439258:ℝ)/10^12 * H N + balance c * H N + recovered N c + returned N c <
      (D b170 N:ℝ) + (residual N c).card := by
  have h := congrArg (Nat.cast (R:=ℝ)) (output_eq hn hc)
  have h' := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show accepted N ⊆ outputs N from filter_subset _ _))
  have h'' := congrArg (Nat.cast (R:=ℝ)) (show (Square94.simple N).card +
      (Square94.repeated N).card = (accepted N).card from card_filter_add_card_filter_not Squarefree)
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  have hr := Pair95.high hn he
  rw [B95N17.exact_count hn] at hr
  push_cast at h h' h'' hs hr
  unfold balance recovered
  linarith only [h,h',h'',hs,hr,Distinct94.tail hn,Square94.tiny hn,
    B95N17.bad_tiny hn,partition N c,charge N c,reverse_le hn he,
    middle_lower hn he ((by norm_num : (1:ℝ)/6 ≤ 0.18).trans hc) ht,
    A92N20.four_small hn,P13.hpos (above hn)]

/-- This branch keeps the whole original Pair95 credit, both sieve refunds,
and the credit for rows counted on both sides. -/
def originalBudget (N : ℕ) (c : ℝ) :=
  Pair95.quadLimit N - (0.744723384528095631 + priceAt c) * H N + directCredit N c

theorem original_margin (hn : threshold ≤ N) (he : Even N) (hc : 1/6 ≤ c) (ht : c ≤ top) :
    (3439258:ℝ)/10^12 * H N + originalBudget N c + returned N c <
      (D b170 N:ℝ) + (residual N c).card := by
  unfold originalBudget
  linarith only [Pair95.quadMargin hn he,partition N c,direct hn he hc ht]

/-- Use the better bound without summing competing wide-row credits. -/
def budget (N : ℕ) (c : ℝ) := returned N c +
  max (originalBudget N c) (balance c * H N + recovered N c)

theorem margin (hn : threshold ≤ N) (he : Even N) (hc : 0.18 ≤ c) (ht : c ≤ 0.41175) :
    (3439258:ℝ)/10^12 * H N + (budget N c - (residual N c).card) < (D b170 N:ℝ) := by
  have h := original_margin hn he ((by norm_num : (1:ℝ)/6 ≤ 0.18).trans hc)
    (ht.trans (by norm_num [top]))
  have r := reverse_margin hn he hc ht
  unfold budget
  rw [add_max]
  rcases le_total (returned N c + originalBudget N c)
    (returned N c + (balance c * H N + recovered N c)) with hx|hx
  · rw [max_eq_right hx]
    linarith only [r]
  rw [max_eq_left hx]
  linarith only [h]

theorem returned_nn (N : ℕ) (c : ℝ) : 0 ≤ returned N c := by
  unfold returned
  positivity

theorem directCredit_nn (hn : threshold ≤ N) (c : ℝ) : 0 ≤ directCredit N c :=
  add_nonneg (B95N02.refund_nn hn) (B95N14.refund_nn hn)

theorem price408 : priceAt 0.408 < 0.124493275152844777 := by
  have h := Real.sum_range_sub_log_div_le
    (x:=(top*(1-0.408)-(1-top)*0.408)/(top*(1-0.408)+(1-top)*0.408))
    (by norm_num [top]) 6
  unfold priceAt
  rw [B95N14.log_ratio (by norm_num) (by norm_num)]
  norm_num [top,B95N14.rate,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem union408 (hn : threshold ≤ N) (he : Even N) :
    ((removed N 0.408).card:ℝ) + returned N 0.408 + directCredit N 0.408 <
      0.869216659680940408 * H N := by
  linarith only [direct (c:=0.408) hn he (by norm_num) (by norm_num [top]),
    mul_lt_mul_of_pos_right price408 (P13.hpos (above hn))]

theorem preserved408 (hn : threshold ≤ N) :
    0.00259489309674631542988 * H N + Pair95.retained N + directCredit N 0.408 +
      returned N 0.408 ≤ budget N 0.408 := by
  refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
  unfold originalBudget Pair95.quadLimit Pair95.limit
  linarith only [mul_lt_mul_of_pos_right price408 (P13.hpos (above hn)),P13.hpos (above hn)]

private theorem log_width (hc : 0 < c) (ht : c < 1) :
    primitive 0.41175 - primitive c = log ((0.41175*(1-c))/((1-0.41175)*c)) := by
  unfold primitive
  have hp := sub_pos.mpr ht
  rw [log_div (by positivity : 0.41175*(1-c) ≠ 0)
    (mul_ne_zero (by norm_num) hc.ne'),log_mul (by norm_num) hp.ne',
    log_mul (by norm_num : (1:ℝ)-0.41175 ≠ 0) hc.ne']
  ring

private def arg (c : ℝ) := (0.41175*(1-c)-(1-0.41175)*c)/(0.41175*(1-c)+(1-0.41175)*c)

theorem price396324 : 0.00000877174900142904 < balance 0.396324 := by
  have h := Real.sum_range_sub_log_div_le (x:=arg 0.396324) (by norm_num [arg]) 9
  unfold balance volume width
  rw [log_width (by norm_num) (by norm_num)]
  norm_num [A95N11.rate,A86N05.kernel,Article169.A94N20.eps,sum_range_succ,arg] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem price400 : 0.0850743640173212367 < balance 0.4 := by
  have h := Real.sum_range_sub_log_div_le (x:=arg 0.4) (by norm_num [arg]) 8
  unfold balance volume width
  rw [log_width (by norm_num) (by norm_num)]
  norm_num [A95N11.rate,A86N05.kernel,Article169.A94N20.eps,sum_range_succ,arg] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

/-- Reuse the intersection credit on the opposite orientation.  The two
ordered products change sides, with the prime ordering left intact. -/
def flipStrip (N : ℕ) (c : ℝ) (x : Quad) : Prop :=
  (x.2.1:ℝ) ≤ (N:ℝ)^(0.18:ℝ) ∧ (N:ℝ)^c < (x.1.1:ℝ) ∧ (x.1.1:ℝ) ≤ (N:ℝ)^(0.41175:ℝ)
def crossed (N : ℕ) (c : ℝ) := (residual N c).filter (flipStrip N c)
def core (N : ℕ) (c : ℝ) := residual N c \ crossed N c
def tiny (N : ℕ) := Icc 1 ⌊(N:ℝ)^(0.99999:ℝ)⌋₊

theorem tiny_le (hn : threshold ≤ N) : ((tiny N).card:ℝ) ≤ H N / 10^150 := by
  rw [tiny,Nat.card_Icc,Nat.add_sub_cancel]
  refine (Nat.floor_le (by positivity)).trans (le_trans ?_ (Sector.tiny_bound hn))
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  rw [← log_le_log_iff (by positivity) ht,log_rpow hN]
  exact (mul_le_mul_of_nonneg_right (by norm_num) (log_natCast_nonneg N)).trans
    (D89N06.tiny_log_fine hn)

theorem flip (hn : threshold ≤ N) {x : Quad} (hx : x ∈ crossed N c) :
    x.swap ∈ both N c ∨ left x ∈ tiny N := by
  rcases x with ⟨⟨a,b⟩,r,q⟩
  obtain ⟨hx,hangle⟩ := mem_filter.mp hx
  change (r:ℝ) ≤ (N:ℝ)^(0.18:ℝ) ∧ (N:ℝ)^c < (a:ℝ) ∧
    (a:ℝ) ≤ (N:ℝ)^(0.41175:ℝ) at hangle
  obtain ⟨hr,ha,hu⟩ := hangle
  rw [residual_eq] at hx
  obtain ⟨hx,hlo,_⟩ := mem_filter.mp hx
  obtain ⟨hx,ho⟩ := mem_filter.mp hx
  have hf : Four N a b r q := (mem_filter.mp hx).2
  have hm := (mem_filter.mp (B95N17.of_four hf ho)).1
  obtain ⟨pa,pb,pr,pq,hab,hrq,nd,eq,_,hl,_⟩ := hf
  have hn1 : (1:ℝ) < N := by exact_mod_cast above hn
  have hN := zero_lt_one.trans hn1
  by_cases hb : (N:ℝ)^(0.58824:ℝ) < (b:ℝ)
  · left
    have habN : a*b ≤ N := by omega
    have hal : (N:ℝ)^((1:ℝ)/6) < (a:ℝ) :=
      lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn1.le
        (by norm_num : (1:ℝ)/6 ≤ 0.18)) hlo
    have has : a ∈ small N := by
      have hl' := log_le_log (Nat.cast_pos.mpr pa.pos) hu
      rw [log_rpow hN] at hl'
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_mul_of_pos_right a pb.pos).trans habN)),pa,hal⟩,
        (div_le_iff₀ (log_pos hn1)).mpr hl'⟩
    have hbt : b ∈ tall N := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_mul_of_pos_left b pa.pos).trans habN)),pb,hb⟩
    have hf' : Four N r q a b := by
      refine ⟨pr,pq,pa,pb,hrq,hab,?_,by omega,?_,hal,(Cover94.fits hn has hbt).2.1⟩
      · have perm : ([a,b] ++ [r,q]).Perm ([r,q] ++ [a,b]) := List.perm_append_comm
        exact perm.nodup_iff.mp nd
      exact (rpow_le_rpow_of_exponent_le hn1.le
        (by norm_num : (0.16666666666666666666:ℝ) ≤ 1/6)).trans hl.le
    have hrow : (a,b) ∈ Composite94.wide N := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨has,hbt⟩,habN⟩,A95N14.screen hn hm⟩
    have hout : r*q ∈ outputs N := mem_image.mpr ⟨(a,b),
      mem_union_left _ (mem_union_left _ hrow),show N-a*b = r*q by omega⟩
    have hact : ((r,q),(a,b)) ∈ actual N :=
      mem_filter.mpr ⟨B95N17.mem_quads hf',hout⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hact,hr⟩,mem_filter.mpr ⟨hact,ha⟩⟩
  right
  refine mem_Icc.mpr ⟨Nat.mul_pos pa.pos pb.pos,Nat.le_floor ?_⟩
  change ((a*b:ℕ):ℝ) ≤ _
  rw [Nat.cast_mul,show (0.99999:ℝ) = 0.41175+0.58824 by norm_num,rpow_add hN]
  exact mul_le_mul hu (le_of_not_gt hb) (Nat.cast_nonneg _) (by positivity)

theorem crossed_le (hn : threshold ≤ N) (c : ℝ) :
    ((crossed N c).card:ℝ) ≤ (both N c).card + H N / 10^150 := by
  let U := (crossed N c).filter fun x => x.swap ∈ both N c
  let V := (crossed N c).filter fun x => x.swap ∉ both N c
  have hu : U.card ≤ (both N c).card := by
    apply card_le_card_of_injOn Prod.swap
    · exact fun _ hx => (mem_filter.mp hx).2
    exact Prod.swap_injective.injOn
  have hv : V.card ≤ (tiny N).card := by
    apply card_le_card_of_injOn left
    · exact fun _ hx => (flip hn (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2
    exact (B95N17.unique N).mono (show V ⊆ quads N from fun _ hx =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1)
  have hs : U.card + V.card = (crossed N c).card :=
    card_filter_add_card_filter_not (fun (x : Quad) => x.swap ∈ both N c)
  have h := Nat.cast_le (α:=ℝ) |>.mpr (hs ▸ Nat.add_le_add hu hv :
    (crossed N c).card ≤ (both N c).card + (tiny N).card)
  rw [Nat.cast_add] at h
  exact h.trans (add_le_add le_rfl (tiny_le hn))

def free (N : ℕ) (c : ℝ) : ℝ := ((extraL N).card:ℝ) + (extraR N c).card

theorem core_margin (hn : threshold ≤ N) (he : Even N) (hc : 0.18 ≤ c) (ht : c ≤ 0.41175) :
    (3439258:ℝ)/10^12 * H N + (balance c * H N + recovered N c + free N c) <
      (D b170 N:ℝ) + (core N c).card + H N / 10^150 := by
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show crossed N c ⊆ residual N c from filter_subset _ _))
  rw [Nat.cast_add] at h
  have hs := reverse_margin hn he hc ht
  unfold returned at hs
  unfold core free
  linarith only [h,hs,crossed_le hn c]

theorem core396324 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.00000877174900142903 * H N +
      recovered N 0.396324 + free N 0.396324 <
      (D b170 N:ℝ) + (core N 0.396324).card := by
  have hp := P13.hpos (above hn)
  linarith only [core_margin (c:=0.396324) hn he (by norm_num) (by norm_num),
    mul_lt_mul_of_pos_right price396324 hp,hp]

theorem core400 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.0850743640173212366 * H N +
      recovered N 0.4 + free N 0.4 <
      (D b170 N:ℝ) + (core N 0.4).card := by
  have hp := P13.hpos (above hn)
  linarith only [core_margin (c:=0.4) hn he (by norm_num) (by norm_num),
    mul_lt_mul_of_pos_right price400 hp,hp]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ((core N 0.4).card:ℝ) ≤ 0.0850743640173212366 * H N + recovered N 0.4 + free N 0.4) :
    Statement312 := by
  intro N he hn
  linarith only [core400 hn he,h N he hn]

theorem core_iff {x : Quad} :
    x ∈ core N c ↔ x ∈ actual N ∧ (N:ℝ)^(0.18:ℝ) < (x.1.1:ℝ) ∧
      (x.2.1:ℝ) ≤ (N:ℝ)^c ∧ ¬ flipStrip N c x := by
  rw [core,crossed,mem_sdiff,mem_filter,residual_eq,mem_filter]
  tauto

/-- Three strips are removed together.  The intersection pays for the
third strip up to a vanishing loss, so it is not claimed again. -/
theorem removed408 (hn : threshold ≤ N) (he : Even N) :
    (((actual N \ core N 0.408).card:ℝ) + free N 0.408 + directCredit N 0.408) <
      0.8692166596809404080000001 * H N := by
  have hs : core N 0.408 ⊆ actual N := sdiff_subset.trans sdiff_subset
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  have e := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show crossed N 0.408 ⊆ residual N 0.408 from filter_subset _ _))
  rw [Nat.cast_add] at h e
  change ((core N 0.408).card:ℝ) + _ = _ at e
  have g := union408 hn he
  unfold returned at g
  unfold free
  linarith only [h,e,g,partition N 0.408,crossed_le hn 0.408,P13.hpos (above hn)]

theorem core408 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.00259489309674631542988 * H N +
      Pair95.retained N + directCredit N 0.408 + free N 0.408 <
      (D b170 N:ℝ) + (core N 0.408).card := by
  have hs : core N 0.408 ⊆ actual N := sdiff_subset.trans sdiff_subset
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at h
  have hp := Pair95.quadMargin hn he
  unfold Pair95.quadLimit Pair95.limit at hp
  linarith only [h,hp,removed408 hn he,P13.hpos (above hn)]

theorem forced (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    (0.00000877174900142903 * H N + recovered N 0.396324 + free N 0.396324 <
      ((core N 0.396324).card:ℝ) ∧
    0.0850743640173212366 * H N + recovered N 0.4 + free N 0.4 <
      ((core N 0.4).card:ℝ) ∧
    0.00259489309674631542988 * H N + Pair95.retained N + directCredit N 0.408 + free N 0.408 <
      ((core N 0.408).card:ℝ)) := by
  by_cases h : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ)
  · exact Or.inl h
  exact Or.inr ⟨by linarith only [h,core396324 hn he],by linarith only [h,core400 hn he],
    by linarith only [h,core408 hn he]⟩

#print axioms residual_eq
#print axioms direct
#print axioms output_eq
#print axioms union408
#print axioms preserved408
#print axioms margin
#print axioms recovered_nn
#print axioms flip
#print axioms crossed_le
#print axioms core_iff
#print axioms core396324
#print axioms core400
#print axioms article
#print axioms removed408
#print axioms core408
#print axioms forced
end Article169.A96N02
