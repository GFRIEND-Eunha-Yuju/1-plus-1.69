import High95
import A95N10
import A95N11
import A95N18
import A94N08

/-! R95/2 task 08. Retain the original two-factor support and lower-sieve
savings. Integrate the remaining logarithmic prime triangle before
charging the two-factor rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.B95N08
open Finset Real
open V04 (size)
open C86N05 (strip W rem)
open A88N05 (region)
open Square94 (part)
open A95N10 (d top P pairs prod S reciprocal u count term logpos)
open private Article169.A94N20.fall Article169.A94N20.eps Article169.A94N20.li
  Article169.A94N20.li_deriv Article169.A94N20.partialLog
  Article169.A94N20.partial_upper from A94N20
variable {N : ℕ}

section Triangle
local notation "Li" => Article169.A94N20.li
local notation "L" => Article169.A94N20.partialLog
private def f (x : ℝ) := (log ((1-d-x)/d) + 1/10^36) / x
private def F (k : ℕ) (x : ℝ) := 1.609437913 * log x - Li k (x/(1-d))
private def slope (k : ℕ) (x : ℝ) := (1.609437913 - L k (x/(1-d))) / x

private theorem left_log : log ((1-d)/d) + 1/10^36 ≤ 1.609437913 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*d) (by norm_num [d]) 29
  norm_num [sum_range_succ,d] at h ⊢
  linarith only [(abs_le.mp h).2]

private theorem right_log : log top - log d ≤ 1.386294362 := by
  rw [← log_div (by norm_num [top,d]) (by norm_num [d])]
  have h := Real.sum_range_sub_log_div_le (x:=(top-d)/(top+d)) (by norm_num [d,top]) 24
  norm_num [sum_range_succ,top,d] at h ⊢
  linarith only [(abs_le.mp h).2]

private theorem nonneg {x : ℝ} (_hx : d ≤ x) (hu : x ≤ top) :
    0 ≤ log ((1-d-x)/d) + 1/10^36 := by
  refine add_nonneg (log_nonneg ((one_le_div (by norm_num [d] : 0 < d)).mpr ?_)) (by norm_num)
  unfold top at hu
  linarith only [hu]

private theorem anti {x y : ℝ} (hx : d ≤ x) (hy : x ≤ y) (hu : y ≤ top) :
    f y ≤ f x := by
  have hd : 0 < d := by norm_num [d]
  have ht : 0 < 1-d-y := by unfold top at hu; linarith
  unfold f
  apply le_trans (div_le_div_of_nonneg_left (nonneg (hx.trans hy) hu) (hd.trans_le hx) hy)
  exact div_le_div_of_nonneg_right (add_le_add (log_le_log (div_pos ht hd)
    (div_le_div_of_nonneg_right (by linarith only [hy]) hd.le)) le_rfl) (hd.le.trans hx)

private theorem deriv (k : ℕ) {x : ℝ} (hx : d ≤ x) :
    HasDerivAt (F k) (slope k x) x := by
  have hp := (show 0 < d by norm_num [d]).trans_le hx
  have hd : 0 < 1-d := by norm_num [d]
  have h := (Article169.A94N20.li_deriv k (div_pos hp hd)).comp x
    ((hasDerivAt_id' x).div_const (1-d))
  have hu := ((Real.hasDerivAt_log hp.ne').const_mul 1.609437913).sub h
  unfold F slope
  convert hu using 1
  <;> first | rfl | field_simp

private theorem slope_le (k : ℕ) {x : ℝ} (hx : d ≤ x) (hu : x ≤ top) : f x ≤ slope k x := by
  have hd : 0 < d := by norm_num [d]
  have hp := hd.trans_le hx
  have hq : 0 < 1-d := by norm_num [d]
  have hr : x/(1-d) < 1 := (div_lt_one hq).mpr (by unfold top at hu; linarith)
  have hh := Article169.A94N20.partial_upper k (div_pos hp hq) hr
  unfold f slope
  apply div_le_div_of_nonneg_right _ hp.le
  rw [show (1-d-x)/d = (1-d)/d * (1-x/(1-d)) by field_simp,
    log_mul (div_pos hq hd).ne' (sub_pos.mpr hr).ne']
  linarith only [left_log,hh]

private theorem step (k : ℕ) (a b : ℝ) (ha : d ≤ a) (hab : a ≤ b) (hb : b ≤ top) :
    f b ≤ f a ∧ (b-a)*f b ≤ F k b-F k a := by
  refine ⟨anti ha hab hb,?_⟩
  rcases hab.eq_or_lt with rfl|h
  · simp
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (F k) (slope k) h
    (fun t ht ↦ (deriv k (ha.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ deriv k (ha.trans ht.1.le))
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr h)).mp ((anti (ha.trans ht.1.le) ht.2.le hb).trans
    ((slope_le k (ha.trans ht.1.le) (ht.2.le.trans hb)).trans hd.le))

private theorem numeric : F 32 top - F 32 d + Article169.A94N20.eps * f d ≤ 1.36736628 := by
  have he : f d ≤ 10 := by
    have ht := left_log
    have hh := log_le_log (show 0 < (1-d-d)/d by norm_num [d])
      (show (1-d-d)/d ≤ (1-d)/d by norm_num [d])
    rw [f,div_le_iff₀ (by norm_num [d] : 0 < d)]
    unfold d at *
    linarith only [hh,ht]
  have hh : Li 32 (d/(1-d)) - Li 32 (top/(1-d)) ≤ -0.86378842756 := by
    norm_num [Article169.A94N20.li,sum_range_succ,top,d]
  unfold F Article169.A94N20.eps
  linarith only [right_log,hh,he]


theorem double_sum (hn : threshold ≤ N) :
    (∑ x ∈ pairs N, (1:ℝ)/prod x) ≤ 1.36736628 := by
  have hd : 0 < d := by norm_num [d]
  have ht : d ≤ top := by norm_num [top,d]
  have hf := Article169.A94N20.fall hn (by norm_num [d] : 0.087 ≤ d) ht f (F 32)
    (div_nonneg (nonneg ht le_rfl) (hd.trans_le ht).le) (step 32)
  refine le_trans ?_ (hf.trans numeric)
  · unfold pairs
    rw [sum_filter,sum_product]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
    have hv : d ≤ 1-d-size N p := by unfold top at hb; linarith
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
    have hsz := hd.trans_le ha
    let R := (A95N10.P N).filter fun q ↦ p ≠ q ∧ size N p + size N q ≤ 1-d
    have hr : R ⊆ strip N d (1-d-size N p) := by
      intro q hq
      obtain ⟨hq,_,hu⟩ := mem_filter.mp hq
      obtain ⟨hq,hl,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq,hl,by linarith⟩
    have hu := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ ↦ (1:ℝ)/q) hr
      (fun _ _ _ ↦ by positivity)).trans (reciprocal hn hv)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 1/p)).trans_eq ?_)
    · rw [mul_sum]
      unfold R
      rw [sum_filter]
      refine sum_le_sum fun q _ ↦ ?_
      simp only [prod,Nat.cast_mul,one_div,mul_inv]
      exact le_rfl
    · unfold W f
      field_simp
theorem half (hn : threshold ≤ N) : (∑ s ∈ S N, (1:ℝ)/s) ≤ 0.68368314 := by
  have h : 2 * (∑ s ∈ S N, (1:ℝ)/s) ≤ ∑ x ∈ pairs N, (1:ℝ)/prod x := by
    rw [mul_sum,← sum_fiberwise_of_maps_to (g:=prod) (t:=S N)
      (fun x hx ↦ mem_image_of_mem prod hx) (fun x ↦ (1:ℝ)/prod x)]
    refine sum_le_sum fun s hs ↦ ?_
    obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨hy,hd,hu⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hy
    change a ≠ b at hd
    change size N a + size N b ≤ _ at hu
    have hy' : (b,a) ∈ pairs N := mem_filter.mpr
      ⟨mem_product.mpr ⟨hb,ha⟩,Ne.symm hd,by change size N b + size N a ≤ _; rwa [add_comm]⟩
    have hsub : {(a,b),(b,a)} ⊆ (pairs N).filter (fun x ↦ prod x = prod (a,b)) := by
      intro x he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact mem_filter.mpr ⟨hx,rfl⟩
      exact mem_filter.mpr ⟨hy',Nat.mul_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity))
    rw [sum_insert (by simp [hd]),sum_singleton,show prod (b,a) = prod (a,b) from Nat.mul_comm _ _,two_mul]
  linarith only [h,double_sum hn]

theorem cost (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region (S N) (A95N10.P N) N, term N x) ≤ 5.469465120000000012 * H N := by
  have hl := logpos hn
  have h := sum_le_sum (s:=S N) fun _ hs ↦ A95N10.row hn hs
  rw [← mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (half hn) (by positivity))) (A90N09.rate_nn N)
  rw [show A90N09.rate N * (1.00000000000000000000000000000000001 * (N:ℝ) /
      log N * 0.68368314) = 8.000000000000000016 * 1.00000000000000000000000000000000001 *
        0.68368314 * H N by unfold A90N09.rate H; ring] at hh
  linarith only [hh,A95N10.weighted hn he,P13.hpos (above hn)]

open A95N10 (cells used refund charge nn)
theorem collect (hn : threshold ≤ N) (he : Even N) :
    (∑ m ∈ part N 3, size N m) + refund N ≤ 5.469465120000000012 * H N := by
  have hd : (↑(part N 3) : Set ℕ).PairwiseDisjoint (cells N) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj ↦ hij ?_
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have hs : used N ⊆ region (S N) (A95N10.P N) N := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have h := sum_le_sum (s:=part N 3) fun _ hm ↦ charge hn hm
  rw [← sum_biUnion hd] at h
  refine le_trans (add_le_add h le_rfl) (le_trans (le_of_eq ?_) (cost hn he))
  rw [add_comm]
  exact sum_sdiff hs


theorem three (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + refund N < 5.469465120000000013 * H N := by
  linarith only [A95N10.lower hn,collect hn he,A95N10.refund_nn hn,P13.hpos (above hn)]

theorem high (hn : threshold ≤ N) (he : Even N) :
    ((Square94.rest N).card:ℝ) + refund N <
      6.20966204777401769281 * H N + (part N 2).card := by
  rw [Square94.pieces hn,show Icc (2:ℕ) 6 = {2,3,4,5,6} by decide]
  norm_num [sum_insert]
  linarith only [three hn he,High95.four hn he,High95.five hn he,High95.six hn he,
    P13.hpos (above hn)]

#print axioms double_sum
#print axioms three
#print axioms high
end Triangle

open Annulus94 (small tall)
open A94N19 (screened back)
open Composite94 (saved)
open A95N18 (low)
open B90N16 (spare)

/-- The new wide row estimate and the clean/spare supplements are compatible
because the latter have been proved disjoint from seen prime outputs. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.73711162576062431917 * H N +
      Composite94.credit N / 2 + A95N11.gain N + A95N10.refund N +
      (low N).card + (spare N).card < (D b170 N:ℝ) + (part N 2).card := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at hs
  unfold Composite94.credit
  linarith only [hs,A95N11.count hn he,A95N18.supplement_lower hn,high hn he,P13.hpos (above hn)]

#print axioms margin
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

/-! Negative payments of the lower sieve. These are odd prefixes,
independent of the even prefixes of the upper sieve. -/
section Negative
open A90N09.Joint (radius weight payment cutPrimes level_eq)
open B90N03.Lower (lw)
open A93N08 (factors)
open private Article169.A94N08.sorted_min Article169.A94N08.last_test from A94N08
variable {x : ℕ × ℕ} {p : ℕ} {T U : Finset ℕ} {R : ℝ}

lemma append_min (h : ∀ q ∈ T, p < q) :
    DMinus R (insert p T) ↔ DMinus R T ∧ (¬Even T.card → (∏ q ∈ T, (q:ℝ)) * p^3 < R) := by
  have hp : ((descPrimes T).map (fun q : ℕ ↦ (q:ℝ))).prod = ∏ q ∈ T, (q:ℝ) := by
    rw [prod_eq_multiset_prod,← sort_eq T (fun a b ↦ a ≥ b),Multiset.map_coe]
    rfl
  unfold DMinus
  rw [Article169.A94N08.sorted_min h,Article169.A94N08.last_test,hp,one_mul]
  simp [descPrimes]

def stopped (R : ℝ) (p : ℕ) (T : Finset ℕ) : Prop :=
  ¬Even T.card ∧ DMinus R T ∧ R ≤ (∏ q ∈ T, (q:ℝ)) * p^3

lemma toggle (h : ∀ q ∈ T, p < q) :
    (if DMinus R T then (-1:ℝ)^T.card else 0) +
    (if DMinus R (insert p T) then (-1:ℝ)^(insert p T).card else 0) =
    -(if stopped R p T then (1:ℝ) else 0) := by
  have hp : p ∉ T := fun hp ↦ (h p hp).false
  rw [card_insert_of_notMem hp,pow_succ]
  simp only [append_min h,stopped]
  by_cases ha : DMinus R T
  · by_cases he : Even T.card
    · simp [ha,he]
    rcases lt_or_ge ((∏ q ∈ T, (q:ℝ)) * p^3) R with hlt|hle
    · simp [ha,he,hlt,hlt.not_ge]
    · simp [ha,he,hle,hle.not_gt,(Nat.not_even_iff_odd.mp he).neg_one_pow]
  · simp [ha]

def stops (R : ℝ) (U : Finset ℕ) (p : ℕ) :=
  (U.erase p).powerset.filter (stopped R p)

lemma cancellation (hp : p ∈ U) (h : ∀ q ∈ U, p ≤ q) :
    (∑ T ∈ U.powerset with DMinus R T, (-1:ℝ)^T.card) = -((stops R U p).card:ℝ) := by
  unfold stops
  rw [sum_filter,← sum_boole,← sum_neg_distrib]
  conv_lhs => arg 1; rw [← insert_erase hp]
  rw [sum_powerset_insert (notMem_erase p U),← sum_add_distrib]
  refine sum_congr rfl fun T hT ↦ toggle fun q hq ↦ ?_
  obtain ⟨hne,hs⟩ := mem_erase.mp (mem_powerset.mp hT hq)
  exact lt_of_le_of_ne (h q hs) hne.symm

private theorem lower_expand (hn : threshold ≤ N) {S B : Finset ℕ} (hx : x ∈ region S B N) :
    payment N (lw N) x =
      (if (cutPrimes N).filter (· < Mertens52.start) ∩ factors N x = ∅ then (1:ℝ) else 0) *
      (∑ T ∈ (((cutPrimes N).filter (fun q ↦ ¬q < Mertens52.start)) ∩ factors N x).powerset
        with DMinus (radius N) T, (-1:ℝ)^T.card) := by
  let g := Nat.gcd (rem N x) (∏ q ∈ cutPrimes N, q)
  have hP : ∀ q ∈ cutPrimes N, q.Prime := Sift.is_prime N _
  have hz : g ≠ 0 := Nat.gcd_ne_zero_right (Bridge.prodP_ne_zero hP)
  have hsq : Core53.z N 0.16666666666666666666 ^ 2 ≤
      Kernel53.level N 0.16666666666666666666 (radius N) := by
    rw [level_eq hn,radius,Core53.z,sq,← rpow_add (A88N09.npos hn)]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from
      Nat.le_trans (by decide : 1 ≤ 2) (above hn))) (by norm_num)
  rw [B90N03.Lower.payment_eq _ _ hn hx,Bridge.wSum_eq_sum_divisors_gcd hP]
  simp only [lw,Kernel53.coeff,Bool.false_eq_true,ite_false,lamPreLowerGen,ite_eq_left hsq]
  change (∑ q ∈ g.divisors, riLam
    ((cutPrimes N).filter (· < Mertens52.start))
    ((cutPrimes N).filter (fun q ↦ ¬q < Mertens52.start))
    (DMinus (Kernel53.level N 0.16666666666666666666 (radius N))) q) = _
  rw [riLam_divSum (primeSplit_filter hP Mertens52.start) hz,
    sum_powerset_neg_one_real,level_eq hn]
  rfl

theorem lower_payment (hn : threshold ≤ N) {S B : Finset ℕ} (hx : x ∈ region S B N)
    (hp : p ∈ factors N x) (hmin : ∀ q ∈ factors N x, p ≤ q) (hw : Mertens52.start ≤ p) :
    payment N (lw N) x = -((stops (radius N) (factors N x) p).card:ℝ) := by
  have h0 : (cutPrimes N).filter (· < Mertens52.start) ∩ factors N x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact (hw.trans (hmin q (mem_inter.mp hq).2)).not_gt (mem_filter.mp (mem_inter.mp hq).1).2
  have h1 : (cutPrimes N).filter (fun q ↦ ¬q < Mertens52.start) ∩ factors N x =
      factors N x := inter_eq_right.mpr fun q hq ↦
        mem_filter.mpr ⟨A94N08.factors_sub N x hq,(hw.trans (hmin q hq)).not_gt⟩
  rw [lower_expand hn hx,h0,ite_eq_left rfl,one_mul,h1]
  exact cancellation hp hmin

def returns (N : ℕ) (x : ℕ × ℕ) : Finset (Finset ℕ) :=
  if h : (factors N x).Nonempty then
    let p := (factors N x).min' h
    if Mertens52.start ≤ p then stops (radius N) (factors N x) p else ∅
  else ∅

theorem returns_le (hn : threshold ≤ N) {S B : Finset ℕ} (hx : x ∈ region S B N) :
    ((returns N x).card:ℝ) ≤ back N x := by
  unfold returns back
  split
  · rename_i h
    dsimp only
    split
    · rename_i hw
      rw [lower_payment hn hx (min'_mem _ h) (fun q hq ↦ min'_le _ q hq) hw,neg_neg]
      exact le_max_right _ _
    · simp
  · simp

theorem returns_exact (hn : threshold ≤ N) {S B : Finset ℕ} (hx : x ∈ region S B N) :
    ((returns N x).card:ℝ) = back N x := by
  unfold returns back
  split
  · rename_i h
    dsimp only
    split
    · rename_i hw
      rw [lower_payment hn hx (min'_mem _ h) (fun q hq ↦ min'_le _ q hq) hw,
        neg_neg,max_eq_right (Nat.cast_nonneg _)]
    · rename_i hw
      have hm := min'_mem _ h
      have hu : ((cutPrimes N).filter (· < Mertens52.start) ∩ factors N x).Nonempty :=
        ⟨_,mem_inter.mpr ⟨mem_filter.mpr ⟨A94N08.factors_sub N x hm,lt_of_not_ge hw⟩,hm⟩⟩
      rw [lower_expand hn hx,ite_eq_right hu.ne_empty,zero_mul]
      simp
  · rename_i h
    rw [lower_expand hn hx,not_nonempty_iff_eq_empty.mp h]
    simp [sum_filter,DMinus,descPrimes,riCond]

theorem singleton_return {q : ℕ} (hq : q ∈ U)
    (hlt : p < q) (hr : R ≤ (q:ℝ)*p^3) : {q} ∈ stops R U p := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr
    (mem_erase.mpr ⟨hlt.ne',hq⟩)),?_,?_,?_⟩
  · rw [card_singleton]; decide
  · simp [DMinus,descPrimes,riCond]
  · simpa using hr

def vouchers (N : ℕ) : ℝ := ∑ x ∈ Extent94.box N, ((returns N x).card:ℝ)

theorem saved_lower (hn : threshold ≤ N) : vouchers N ≤ saved N :=
  sum_le_sum fun _ hx ↦ returns_le hn hx

#print axioms lower_payment
#print axioms saved_lower
theorem saved_exact (hn : threshold ≤ N) : vouchers N = saved N :=
  sum_congr rfl fun _ hx ↦ returns_exact hn hx

#print axioms singleton_return
#print axioms saved_exact
end Negative

open A94N19 (row)
def two (N : ℕ) (x : ℕ × ℕ) : Prop := screened N x ∧ rem N x ∈ part N 2
def rowTwo (N r : ℕ) : ℝ := ((region {r} (tall N) N).filter (two N)).card
def allowance (N r : ℕ) : ℝ :=
  A95N11.rate * (CN N / log N) * (region {r} (tall N) N).card -
    Clip94.choose N (tall N) r
def rowReturn (N r : ℕ) := row N (tall N) (fun x ↦ ((returns N x).card:ℝ)) r
def offset (N : ℕ) := ∑ r ∈ small N, max (rowReturn N r) (rowTwo N r - allowance N r)

/-- Each row may spend its negative lower weights or cancel the two-factor
charge above its allowance. Taking a maximum prevents reusing the weights. -/
theorem offset_le (hn : threshold ≤ N) :
    offset N ≤ saved N + A95N11.gain N := by
  have hg : A95N11.rebate N (small N) (tall N) ≤ A95N11.gain N := le_max_left _ _
  refine le_trans ?_ (add_le_add le_rfl hg)
  unfold saved Extent94.box
  rw [← A94N19.rows, A95N11.rebate, ← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ max_le ?_ ?_
  · have hu : rowReturn N r ≤ row N (tall N) (back N) r :=
      sum_le_sum (s:=region {r} (tall N) N) fun _ hx ↦ returns_le hn hx
    exact hu.trans (le_add_of_nonneg_right (le_max_left _ _))
  · have h := le_max_right (0:ℝ)
      (Clip94.choose N (tall N) r - row N (tall N) (A95N11.net N) r)
    have ht : rowTwo N r ≤ (((region {r} (tall N) N).filter (screened N)).card:ℝ) := by
      unfold rowTwo
      exact Nat.cast_le.mpr (card_le_card (fun _ hx ↦
        mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩))
    unfold allowance
    simp only [row,A95N11.net,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
      sum_boole] at h ⊢
    linarith only [h,ht]

theorem vouchers_le (N : ℕ) : vouchers N ≤ offset N := by
  unfold vouchers Extent94.box
  rw [← A94N19.rows]
  exact sum_le_sum fun _ _ ↦ le_max_left _ _

def outside (N : ℕ) := (part N 2) \ (((Extent94.box N).filter (two N)).image (rem N))
def residual (N : ℕ) : ℝ := (outside N).card +
  ∑ r ∈ small N, min (rowTwo N r - rowReturn N r) (allowance N r)

theorem residual_eq (hn : threshold ≤ N) :
    residual N + offset N = (part N 2).card := by
  have hs : ((Extent94.box N).filter (two N)).image (rem N) ⊆ part N 2 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2.2
  have hi : Set.InjOn (rem N) (↑((Extent94.box N).filter (two N)) : Set (ℕ × ℕ)) :=
    fun _ hx _ hy h ↦ Composite94.residue_injective hn (mem_filter.mp hx).1 (mem_filter.mp hy).1 h
  have hc := card_sdiff_add_card_eq_card hs
  rw [card_image_of_injOn hi] at hc
  have hr : ∑ r ∈ small N, rowTwo N r = (((Extent94.box N).filter (two N)).card:ℝ) := by
    simpa [rowTwo,Extent94.box] using
      Clip94.fibers N (small N) (tall N) (two N) (fun _ ↦ (1:ℝ))
  unfold residual offset
  rw [add_assoc,← sum_add_distrib,← hc,Nat.cast_add,← hr]
  refine congrArg ((outside N).card + · : ℝ → ℝ) (sum_congr rfl fun r _ ↦ ?_)
  rcases le_total (rowTwo N r - rowReturn N r) (allowance N r) with h|h
  · rw [min_eq_left h,max_eq_left (by linarith only [h])]
    ring
  · rw [min_eq_right h,max_eq_right (by linarith only [h])]
    ring

theorem residual_le (hn : threshold ≤ N) :
    residual N + saved N ≤ (part N 2).card := by
  rw [← saved_exact hn,← residual_eq hn]
  exact add_le_add le_rfl (vouchers_le N)

#print axioms residual_le
theorem cancelled (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.73711162576062431917 * H N +
      A94N19.gain N / 2 + (A93N10.hits N).card + A95N10.refund N +
      (low N).card + (spare N).card < (D b170 N:ℝ) + residual N := by
  have h := margin hn he
  unfold Composite94.credit at h
  linarith only [h,offset_le hn,residual_eq hn]

#print axioms offset_le
#print axioms vouchers_le
#print axioms residual_eq
#print axioms cancelled
end Article169.B95N08
