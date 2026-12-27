import Projection91

/-! Signed prefix costs at the actual difference of the two supports. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A92N10
open Finset Real
open Cut87 (bill)
open V04 (size)
open A85N11 (adjusted)
open A88N04 (three)
open Reduce88 (survivor)
open A90N14 (prefixCredit)
open Close86 (gap)
open private Article169.A88N15.identify from A88N15
variable {N p : ℕ}

def removed (N : ℕ) := three N \ survivor N

lemma mem_prefix (hp : p ∈ removed N) : p ∈ Prefix88.cut N 350000 := by
  obtain ⟨h,hn⟩ := mem_sdiff.mp hp
  exact of_not_not fun h' => hn (mem_sdiff.mpr ⟨h,h'⟩)

theorem cap (hn : threshold ≤ N) (hp : p ∈ Prefix88.cut N 350000) :
    adjusted N p < 0.1285 := by
  obtain ⟨ht,hk⟩ := mem_filter.mp hp
  obtain ⟨_,_,r,s,t,hr,hs,ht',hrs,hst,he,h1,_,_,_,hc⟩ := A88N15.factors hn ht
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht').2
  have h := (mem_filter.mp hk).2
  rw [show A88N15.firstTwo (N-p) = r*s from congrArg Prod.fst
       (Article169.A88N15.identify pr ps pt hrs hst he),size,Nat.cast_mul,
       log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne',add_div] at h
  change size N r + size N s < (↑(350000:ℕ):ℝ)/1000000 at h
  push_cast at h
  have ht0 : 0 ≤ Base57.pay N t := le_max_left _ _
  have hs0 : 0.2945-size N s ≤ Base57.pay N s := le_max_right _ _
  linarith only [h,h1,hc,ht0,hs0]

theorem exact_split (N : ℕ) :
    Bill88.net N (three N) = Bill88.net N (survivor N) + bill N (removed N) ∧
    ((three N).card:ℝ) = (survivor N).card + ((removed N).card:ℝ) := by
  have h : survivor N ⊆ three N := sdiff_subset
  have hs : bill N (removed N) + bill N (survivor N) = bill N (three N) := sum_sdiff h
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card h)
  rw [Nat.cast_add] at hc
  unfold Bill88.net
  constructor
  · linarith only [hs]
  unfold removed
  linarith only [hc]

theorem prefix_cap (hn : threshold ≤ N) :
    bill N (removed N) ≤ 0.1285 * (removed N).card := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hp => (cap hn (mem_prefix hp)).le

open B90N20

def coupled (s : Data) (t : Detail) : Prop :=
  s.three - s.surv ≤ 0.1285 * (t.big - t.small)

theorem project (hn : threshold ≤ N) : coupled (actual N) (observed N) := by
  change Bill88.net N (three N) - Bill88.net N (survivor N) ≤
    0.1285 * (((three N).card:ℝ) - (survivor N).card)
  obtain ⟨hs,hc⟩ := exact_split N
  linarith only [hs,hc,prefix_cap hn]

theorem exclude_witness : ¬ coupled witness sample := by
  norm_num [coupled,witness,sample]

theorem no_realization (hn : threshold ≤ N) :
    ¬ (actual N = witness ∧ observed N = sample) := by
  rintro ⟨hs,ht⟩
  have h := project hn
  rw [hs,ht] at h
  exact exclude_witness h

def debit (N : ℕ) := min (0.076860708455107932 * H N - prefixCredit N)
    (0.1285 * (removed N).card)

theorem survivor_joint (hn : threshold ≤ N) (he : Even N) :
    0.174370111722336771 * H N + A90N12.bonus N - debit N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  have h : bill N (removed N) ≤ debit N := by
    refine le_min ?_ (prefix_cap hn)
    have h1 := (exact_split N).1
    unfold Bill88.net at h1
    linarith only [h1,B90N10.prefix_cut hn he]
  have hl := A90N12.sharp hn he
  have h1 := (exact_split N).1
  unfold Bill88.net Bill88.reserve at h1 ⊢
  linarith only [h1,h,hl,A90N14.joint hn he,B90N10.Four.quartic hn he]


namespace Tail
open A88N10
open C86N05 (W strip)
open A86N09 (z)
open private Article169.C86N01.good from C86N01

def high (t : ℝ) := max (t - 0.15) 0

lemma high_nn (t : ℝ) : 0 ≤ high t := le_max_right _ _

theorem weighted (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ box N, high (price N i) * A88N10.actual N (prod i)) ≤
      (∑ i ∈ box N, high (price N i) * baseline N (prod i)) + H N / 10^241 := by
  let d (i : Idx) := A88N10.actual N (prod i) - baseline N (prod i)
  let S := (box N).filter fun i => 0 < d i
  have hs : S ⊆ box N := filter_subset _ _
  have h := A88N10.excess hn he (S:=S.image prod)
    (fun m hm => ready hn m (image_mono prod hs hm))
  rw [sum_image ((injective N).mono (show (↑S : Set Idx) ⊆ ↑(box N) from hs))] at h
  apply sub_le_iff_le_add'.mp
  rw [← sum_sub_distrib]
  refine le_trans ?_ h
  unfold S
  rw [sum_filter]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,_,_,_,h1,h2,h3,h4⟩ := data hi
  obtain ⟨h0,hp,_⟩ := bounds h1 h2 h3 h4
  rw [← mul_sub]
  change high (price N i) * d i ≤ if 0 < d i then d i else 0
  split
  · exact mul_le_of_le_one_left (by assumption : 0 < d i).le (max_le (by unfold price; linarith only [hp]) (by norm_num))
  · exact mul_nonpos_of_nonneg_of_nonpos (high_nn _) (le_of_not_gt (by assumption))

theorem charge (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ target N, high (adjusted N p)) ≤ (z N:ℝ)+1 +
      ((∑ i ∈ box N, high (price N i) * baseline N (prod i)) + H N / 10^241) := by
  let f (i : Idx) (p : ℕ) := if p ∈ out N i then high (price N i) else 0
  have hfn : ∀ i ∈ box N, ∀ p, 0 ≤ f i p :=
    fun _ hi _ => ite_nonneg (high_nn _) le_rfl
  have h : (∑ p ∈ target N, high (adjusted N p)) ≤
      ∑ p ∈ target N, ((if p ∈ range (z N+1) then (1:ℝ) else 0) +
        ∑ i ∈ box N, f i p) := by
    refine sum_le_sum fun p hp => ?_
    by_cases hz : z N < p
    · obtain ⟨i,hi,hp',q,hq,eq⟩ := cover hn hp hz
      refine le_add_of_nonneg_of_le (by split <;> norm_num) (le_trans ?_
        (single_le_sum (f:=fun i => f i p) (fun i hi => hfn i hi p) hi))
      unfold f
      rw [ite_eq_left (show p ∈ out N i from mem_image.mpr ⟨q,hq,eq⟩)]
      exact max_le_max (sub_le_sub_right hp' _) le_rfl
    rw [ite_eq_left (mem_range.mpr (by omega : p < z N+1))]
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg (fun i hi => hfn i hi p))
    obtain ⟨hm,hb⟩ := mem_filter.mp hp
    obtain ⟨hl,hu,_⟩ := Panel87.shape hn hm
    have hh : p ∈ C86N01.blank N := mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb,hu⟩
    have h0 := (Article169.C86N01.good hn hh).2.2.1
    have hn' : 0 ≤ Base57.cost N p := sum_nonneg fun _ _ => le_max_left _ _
    unfold Base57.score at h0
    exact max_le (by linarith only [h0,hn']) (by norm_num)
  refine h.trans ?_
  rw [sum_add_distrib,sum_boole,sum_comm]
  apply add_le_add
  · have h' := card_le_card (show ((target N).filter fun p => p ∈ range (z N+1)) ⊆
        range (z N+1) from fun _ hp => (mem_filter.mp hp).2)
    rw [card_range] at h'; exact_mod_cast h'
  refine le_trans ?_ (weighted hn he)
  refine sum_le_sum fun i hi => ?_
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card
    (show ((target N).filter fun p => p ∈ out N i) ⊆ out N i from
      fun _ hp => (mem_filter.mp hp).2)).trans card_image_le)) (high_nn _)

lemma pointwise (hn : threshold ≤ N) {i : Idx} (hi : i ∈ box N) :
    high (price N i) * baseline N (prod i) ≤
      (8.001618 * 1.00002) * H N * (W N i.1 * (W N i.2 * (high (price N i) / (size N i.1*size N i.2*(1-size N i.1-size N i.2))))) := by
  obtain ⟨pr,ps,_,_,h1,h2,h3,h4⟩ := data hi
  obtain ⟨_,_,h0,hx,hy⟩ := bounds h1 h2 h3 h4
  have hz : 0 < 1-size N i.1-size N i.2 := by linarith only [h0]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (per_row hn pr ps hz)
    (show 0 ≤ 8.001618 * CN N / log N by positivity)) (high_nn _)).trans_eq ?_
  rw [H,W,W,Nat.cast_mul]
  have hr : 0 < (i.1:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs : 0 < (i.2:ℝ) := Nat.cast_pos.mpr ps.pos
  field_simp

lemma kernel {x y : ℝ} (hx : 0.16935 ≤ x) (hb : x ≤ 0.2945)
    (hl : foot x ≤ y) (hu : y ≤ A88N10.top x) :
    high (A88N10.fee x y) / (x*y*(1-x-y)) ≤ 32 * max (x-0.2665) 0 := by
  obtain ⟨_,_,hz,hx0,hy0⟩ := bounds hx hb hl hu
  have hp : 0 < x*y*(1-x-y) := mul_pos (mul_pos hx0 hy0) (by linarith)
  have hxy := (le_max_left _ _).trans hl
  unfold A88N10.top at hu
  have hf : A88N10.fee x y ≤ x-0.1165 := min_le_left _ _
  by_cases ha : x ≤ 0.2665
  · rw [high,max_eq_right (by linarith only [hf,ha] : A88N10.fee x y - 0.15 ≤ 0),zero_div]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  have h1 : 0.121 ≤ y*(1-x-y) := by
    have h2 : 0 ≤ 1-x-y-x := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) h2,
      mul_nonneg (show 0.2945-x ≥ 0 by linarith) (show 2*x+2*0.2945-1 ≥ 0 by linarith)]
  have h2 : 1 ≤ 32*(x*y*(1-x-y)) := by
    linarith only [mul_le_mul (not_le.mp ha).le h1 (by norm_num) hx0.le]
  rw [max_eq_left (by linarith : 0 ≤ x-0.2665),div_le_iff₀ hp]
  apply max_le <;> linarith only [hf,not_le.mp ha,
    mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ x-0.2665)]

def flow (N r : ℕ) := W N r * max (size N r-0.2665) 0

lemma outer (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.16935 0.2945, flow N r) ≤ 0.000392000001 := by
  have h := rise hn (a:=0.2665) (b:=0.2945) (by norm_num) (by norm_num)
    (fun t => t-0.2665) (fun t => (t-0.2665)^2/2) (by norm_num)
    (by intro u v _ huv _; exact ⟨by linarith only [huv], by linarith only [sq_nonneg (v-u)]⟩)
  have heq : (∑ r ∈ strip N 0.16935 0.2945, flow N r) =
      ∑ r ∈ strip N 0.2665 0.2945, W N r * (size N r - 0.2665) := by
    have hs : strip N 0.2665 0.2945 ⊆ strip N 0.16935 0.2945 := by
      intro r hr
      obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hr,by linarith,h2⟩
    refine (sum_subset hs ?_).symm.trans (sum_congr rfl ?_)
    · intro r hr hh
      obtain ⟨hr,_,h2⟩ := mem_filter.mp hr
      have h1 : size N r ≤ 0.2665 := le_of_not_gt fun h => hh (mem_filter.mpr ⟨hr,h.le,h2⟩)
      rw [flow,max_eq_right (sub_nonpos.mpr h1),mul_zero]
    intro r hr
    rw [flow,max_eq_left (sub_nonneg.mpr (mem_filter.mp hr).2.1)]
  rw [heq]
  unfold A88N10.eps at h
  linarith only [h]

theorem zero_high (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ target N, high (adjusted N p)) ≤ 0.01007 * H N := by
  have hH := P13.hpos (above hn)
  have h := sum_le_sum (s:=A88N10.box N) (fun _ h => pointwise hn h)
  rw [← mul_sum] at h
  conv_rhs at h => rw [A88N10.box,sum_sigma]
  have hb : (∑ r ∈ strip N 0.16935 0.2945, ∑ s ∈ ys N r,
      W N r * (W N s * (high (A88N10.fee (size N r) (size N s)) /
      (size N r*size N s*(1-size N r-size N s))))) ≤
      ∑ r ∈ strip N 0.16935 0.2945, flow N r * (32*0.100251) := by
    refine sum_le_sum fun r hr => ?_
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hr
    refine le_trans (b:=∑ s ∈ ys N r, W N s * (flow N r * 32)) (sum_le_sum ?_) ?_
    · intro s hs
      obtain ⟨_,hl,hu⟩ := mem_filter.mp (mem_filter.mp hs).1
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (kernel ha hb hl hu) (W_nn _ _)) (W_nn _ _)).trans_eq ?_
      unfold flow
      ring
    rw [← sum_mul]
    by_cases hx : size N r ≤ 0.2665
    · simp [flow,max_eq_right (sub_nonpos.mpr hx)]
    have hf : foot (size N r) = size N r := max_eq_left (by linarith)
    have hm := mass hn (a:=foot (size N r)) (b:=A88N10.top (size N r))
      (by rw [hf]; linarith) (by rw [hf,A88N10.top]; linarith) (S:=ys N r) (filter_subset _ _)
    rw [hf,A88N10.top,A88N10.eps] at hm
    have h0 : 0 ≤ flow N r := mul_nonneg (W_nn _ _) (le_max_right _ _)
    linarith only [mul_le_mul_of_nonneg_left
      (show (∑ s ∈ ys N r, W N s) ≤ 0.100251 by linarith only [hm,not_le.mp hx]) h0]
  rw [← sum_mul] at hb
  have hm := h.trans (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_right (outer hn) (by norm_num))) (by positivity))
  linarith only [hm,hH,charge hn he,Product86.cutoff_small hn]

#print axioms zero_high
end Tail


open A88N10 (target)
open A88N15 (triples)
open A90N04.Ordered (excess triple_excess)

def paid (N : ℕ) := ∑ p ∈ removed N, excess N p

lemma paid_lower (N : ℕ) :
    max (bill N (removed N) - 0.109 * (removed N).card) 0 ≤ paid N := by
  refine max_le ?_ (sum_nonneg fun _ _ => le_max_right _ _)
  rw [mul_comm (0.109:ℝ),← nsmul_eq_mul,← sum_const,bill,← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_left _ _

theorem signed (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (survivor N) + Bill88.reserve N + 28/69 * paid N ≤
    0.15 * (survivor N).card + 0.06515 * H N := by
  let Z (p : ℕ) := Tail.high (adjusted N p)
  let S := triples N \ removed N
  have hsub : removed N ⊆ triples N := fun _ hp => (mem_filter.mp (mem_prefix hp)).1
  have ht : (∑ p ∈ S, excess N p) + paid N ≤ 0.135729706531665563 * H N := by
    unfold paid S
    rw [sum_sdiff hsub]
    exact triple_excess hn he
  have h : bill N (survivor N) ≤ ∑ p ∈ survivor N,
      ((0.15:ℝ) + (if p ∈ target N then Z p else 0) +
        28/69 * (if p ∈ S then excess N p else 0)) := by
    refine sum_le_sum fun p hp => ?_
    have hr : p ∈ Panel87.remaining N := (mem_filter.mp (mem_sdiff.mp hp).1).1
    by_cases hz : p ∈ target N
    · rw [ite_eq_left hz]
      have hnn : 0 ≤ (if p ∈ S then excess N p else 0) :=
        ite_nonneg (le_max_right _ _) le_rfl
      have hZ : adjusted N p - 0.15 ≤ Z p := le_max_left _ _
      linarith only [hZ,hnn]
    have hs : p ∈ S := by
      obtain ⟨hl,hu,h3,hb⟩ := Reduce88.shape hn hp
      have h1 := (hb.resolve_left fun h => hz (mem_filter.mpr ⟨hr,h.1⟩)).1
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,h1,h3⟩,
        fun h => (mem_sdiff.mp h).2 hp⟩
    rw [ite_eq_right hz,ite_eq_left hs]
    have hc : adjusted N p ≤ 0.178 := by
      simpa [bill] using Reduce88.subset_price hn (singleton_subset_iff.mpr hr)
    have h1 : adjusted N p - 0.109 ≤ excess N p := le_max_left _ _
    linarith only [hc,h1]
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,
    ← mul_sum,← sum_filter] at h
  have hz : (∑ p ∈ (survivor N).filter (fun p => p ∈ target N), Z p) ≤ 0.01007 * H N := by
    have hz' : (survivor N).filter (fun p => p ∈ target N) ⊆ target N :=
      fun _ hp => (mem_filter.mp hp).2
    refine (sum_le_sum_of_subset_of_nonneg hz' (fun _ _ _ => Tail.high_nn _)).trans ?_
    exact Tail.zero_high hn he
  have hs : (∑ p ∈ (survivor N).filter (fun p => p ∈ S), excess N p) ≤ ∑ p ∈ S, excess N p :=
    sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
      (fun _ _ _ => le_max_right _ _)
  unfold Bill88.net
  linarith only [h,hs,hz,ht,P13.hpos (above hn)]

theorem exclude_023 (hn : threshold ≤ N) (he : Even N)
    (hc : ((survivor N).card:ℝ) ≤ 3.1 * H N) (hr : 0.31 * H N ≤ Bill88.reserve N) :
    Bill88.net N (survivor N) ≤ 0.22015 * H N := by
  linarith only [signed hn he,hc,hr,(le_max_right _ _).trans (paid_lower N)]

theorem signed_three (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (three N) + Bill88.reserve N ≤
      0.15 * (survivor N).card + 0.06515 * H N + debit N -
        28/69 * max (debit N - 0.109 * (removed N).card) 0 := by
  have h : bill N (removed N) ≤ debit N := by
    refine le_min ?_ (prefix_cap hn)
    have h1 := (exact_split N).1
    unfold Bill88.net at h1
    linarith only [h1,B90N10.prefix_cut hn he]
  have h1 := (le_max_left _ _).trans (paid_lower N)
  have h2 := (le_max_right _ _).trans (paid_lower N)
  rcases max_choice (debit N - 0.109 * (removed N).card) 0 with h3|h3 <;>
    rw [h3] <;> linarith only [signed hn he,(exact_split N).1,h,h1,h2]

#print axioms paid_lower
#print axioms signed
#print axioms exclude_023
#print axioms signed_three


/- The decreasing harmonic density has an exact logarithmic primitive.
The finite strip discrepancy enters once at its left endpoint. -/
namespace Harmonic
open C86N05 (strip W)
open A88N04 (anchors block sectionCost volume base top anchor_prime runway K)
open private Article169.BG06.large from Route57.G06
open private Article169.A88N04.start_row Article169.A88N04.row0 Article169.A88N04.row1
  Article169.A88N04.row2 Article169.A88N04.row3 Article169.A88N04.row4
  Article169.A88N04.row5 Article169.A88N04.row6 from A88N04

variable {s u : ℝ}

theorem harmonic (hn : threshold ≤ N) (hs : 0.1 ≤ s) (hu : s ≤ u)
    {D : Finset ℕ} (hd : D ⊆ strip N s u) :
    (∑ r ∈ D, (r:ℝ)⁻¹) ≤ log (u/s) + A88N10.eps / s := by
  have hs0 : 0 < s := by linarith only [hs]
  have hu0 := hs0.trans_le hu
  have hf := A88N10.fall hn (a:=s) (by linarith only [hs]) hu (fun t => 1/t) log (by positivity) (by
    intro a b ha hab _
    have ha0 := hs0.trans_le ha
    have hb0 := ha0.trans_le hab
    refine ⟨one_div_le_one_div_of_le ha0 hab,?_⟩
    have h := log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [log_div ha0.ne' hb0.ne'] at h
    rw [show (b-a)*(1/b) = 1-a/b by field_simp]
    linarith only [h])
  rw [log_div hu0.ne' hs0.ne',show A88N10.eps/s = A88N10.eps*(1/s) by ring]
  have hsub : (∑ r ∈ D, W N r * (1/size N r)) ≤
      ∑ r ∈ strip N s u, W N r * (1/size N r) :=
    sum_le_sum_of_subset_of_nonneg hd (fun r hr _ =>
      mul_nonneg (A88N10.W_nn N r) (one_div_nonneg.mpr (hs0.le.trans (mem_filter.mp hr).2.1)))
  refine le_trans ?_ (hsub.trans hf)
  refine le_of_eq (sum_congr rfl fun r hr => ?_)
  have hx := hs0.trans_le (mem_filter.mp (hd hr)).2.1
  unfold W
  field_simp

private theorem step (hn : threshold ≤ N) {R T F a b L : ℝ} (hs : 0.1 ≤ s) (hu : s ≤ u)
    (hF : 0 ≤ F) (hh : ∀ r ∈ anchors N, a ≤ size N r → size N r ≤ b →
      runway N r 0.16675 ≤ K N r * F)
    (ha : a ≤ s) (hb : u ≤ b) (hL : 0 ≤ L)
    (hex : u/s ≤ ∑ i ∈ range 8, L^i / (i.factorial:ℝ))
    (hc : (L+A88N10.eps/s)*F+T ≤ R)
    (ht : block N u ≤ 1.00002 * ((N:ℝ)/log N) * T) :
    block N s ≤ 1.00002 * ((N:ℝ)/log N) * R := by
  let D := (anchors N).filter fun r => s ≤ size N r ∧ size N r < u
  have he : block N s = (∑ r ∈ D, sectionCost N r) + block N u := by
    have hd : Disjoint D ((anchors N).filter fun i => u ≤ size N i) :=
      disjoint_left.mpr fun i hi hj => (mem_filter.mp hi).2.2.not_ge (mem_filter.mp hj).2
    have eq : ((anchors N).filter fun i => s ≤ size N i) =
        D ∪ ((anchors N).filter fun i => u ≤ size N i) := by
      ext i
      simp only [mem_filter,mem_union,D]
      constructor
      · rintro ⟨hi,h⟩
        exact (lt_or_ge (size N i) u).imp (fun h' => ⟨hi,h,h'⟩) (fun h' => ⟨hi,h'⟩)
      rintro (⟨hi,h,_⟩|⟨hi,h⟩)
      · exact ⟨hi,h⟩
      exact ⟨hi,hu.trans h⟩
    rw [block,eq,sum_union hd]
    rfl
  have h0 : 0 < u := by linarith
  have hsub : D ⊆ strip N s u := by
    intro r hr
    obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
    have pr := anchor_prime hr
    have hl := log_pos (Article169.BG06.large hn)
    have hlt : r < N := by
      have h := Nat.le_floor_iff (by unfold A88N04.top; positivity : 0 ≤ top N) |>.mp
        (mem_Ioc.mp (mem_filter.mp hr).1).2
      have h1 := log_le_log (Nat.cast_pos.mpr pr.pos) h
      rw [A88N04.top,log_rpow (zero_lt_one.trans (Article169.BG06.large hn))] at h1
      exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr pr.pos) (zero_lt_one.trans
        (Article169.BG06.large hn))).mp (by linarith only [h1,hl])
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,pr⟩,h1,h2.le⟩

  have hlog : log (u/s) ≤ L :=
    (log_le_iff_le_exp (div_pos h0 (by linarith only [hs]))).mpr
      (hex.trans (sum_le_exp_of_nonneg hL 8))
  have hw := (harmonic hn hs hu hsub).trans (add_le_add hlog le_rfl)
  have hl := log_natCast_nonneg N
  have hpos : 0 ≤ 1.00002 * ((N:ℝ)/log N) := by positivity
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hpos)
  rw [mul_add]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw hF) hpos)) ht
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
  rw [← mul_assoc]

  exact (Article169.A88N04.start_row hn hr).trans
    (hh r hr (ha.trans h1) (h2.le.trans hb))

set_option maxHeartbeats 14000000 in
theorem volume_bound (hn : threshold ≤ N) :
    volume N ≤ 1.00002 * ((N:ℝ)/log N) * 0.0092684048709561 := by
  have ha (r : ℕ) (hr : r ∈ anchors N) : 0.1049999 ≤ size N r ∧ size N r < 0.13450000001 := by
    have hL := log_pos (Article169.BG06.large hn)
    have h0 := zero_lt_one.trans (Article169.BG06.large hn)
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (anchor_prime hr).pos
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    have h1' := log_lt_log (by unfold A88N04.base; positivity : 0 < base N)
      ((Nat.floor_lt (by unfold A88N04.base; positivity)).mp h1)
    have h2' := log_le_log hr' ((Nat.le_floor_iff (by unfold A88N04.top; positivity)).mp h2)
    rw [A88N04.base,log_rpow h0] at h1'
    rw [A88N04.top,log_rpow h0] at h2'
    unfold size
    rw [le_div_iff₀ hL,div_lt_iff₀ hL]
    constructor <;> linarith only [h1',h2',hL]
  have he : ((anchors N).filter fun r => 0.13450000001 ≤ size N r) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun r hr =>
      (ha r (mem_filter.mp hr).1).2.not_ge (mem_filter.mp hr).2
  have hv : volume N = block N 0.1049999 := by
    rw [volume,A88N04.region,sum_filter,sum_product,block,filter_true_of_mem (fun r hr => (ha r hr).1)]
    simp only [sectionCost,sum_filter]
  rw [hv]
  refine step hn (s:=0.1049999) (u:=0.109213) (L:=0.039340706068140) (T:=0.0076934113837699)
    (by norm_num) (by norm_num) (by norm_num) (Article169.A88N04.row0 hn)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [A88N10.eps]) ?_
  refine step hn (s:=0.109213) (u:=0.113428) (L:=0.037868170551521) (T:=0.0062117032851075)
    (by norm_num) (by norm_num) (by norm_num) (Article169.A88N04.row1 hn)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [A88N10.eps]) ?_
  refine step hn (s:=0.113428) (u:=0.117643) (L:=0.036486340494981) (T:=0.0048172328483980)
    (by norm_num) (by norm_num) (by norm_num) (Article169.A88N04.row2 hn)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [A88N10.eps]) ?_
  refine step hn (s:=0.117643) (u:=0.121858) (L:=0.035201817518566) (T:=0.0035039213388636)
    (by norm_num) (by norm_num) (by norm_num) (Article169.A88N04.row3 hn)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [A88N10.eps]) ?_
  refine step hn (s:=0.121858) (u:=0.126073) (L:=0.034004671854419) (T:=0.0022663438552169)
    (by norm_num) (by norm_num) (by norm_num) (Article169.A88N04.row4 hn)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [A88N10.eps]) ?_
  refine step hn (s:=0.126073) (u:=0.130288) (L:=0.032886280461095) (T:=0.0010996084913572)
    (by norm_num) (by norm_num) (by norm_num) (Article169.A88N04.row5 hn)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [A88N10.eps]) ?_
  refine step hn (s:=0.130288) (u:=0.13450000001) (L:=0.031816814391478) (T:=0)
    (by norm_num) (by norm_num) (by norm_num) (Article169.A88N04.row6 hn)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [A88N10.eps]) ?_
  rw [block,he,sum_empty,mul_zero]

theorem quartic (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (C86N04.four N) ≤ 0.07416371406104881 * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (volume_bound hn)
    (by positivity : 0 ≤ 8.001617522 * CN N / log N)
  refine (A88N04.tail_bound hn he).trans ((add_le_add h le_rfl).trans ?_)
  have hp := (P13.hpos (above hn)).le
  unfold H at hp ⊢
  rw [show 8.001617522 * CN N / log N * (1.00002 * ((N:ℝ)/log N) * 0.0092684048709561) =
    (8.001617522 * 1.00002 * 0.0092684048709561) * (CN N * N / (log N)^2) by ring]
  linarith only [hp]


#print axioms harmonic
#print axioms volume_bound
#print axioms quartic
end Harmonic

theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.097513355905906729 * H N + A90N12.bonus N + prefixCredit N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  have hl := A90N12.sharp hn he
  unfold Bill88.net Bill88.reserve
  linarith only [hl,A90N14.joint hn he,Harmonic.quartic hn he,B90N10.prefix_cut hn he]

#print axioms improved

/-- Two lower estimates for the same bill, so retain their maximum. -/
def floorThree (N : ℕ) :=
  max (0.174374064361014661 * H N + A90N12.bonus N)
    (0.17436016371306210459 * H N + Tight89.extra N + A90N14.returned N)

theorem lower_three (hn : threshold ≤ N) (he : Even N) :
    floorThree N < Bill88.net N (three N) + 0.178 * gap N := by
  unfold floorThree Bill88.net Bill88.reserve
  rw [max_lt_iff]
  constructor
  · linarith only [A90N12.sharp hn he,A90N14.joint hn he,Harmonic.quartic hn he]
  linarith only [B90N10.lower_return hn he,A90N14.joint hn he,Harmonic.quartic hn he]

theorem strict_gain (N : ℕ) :
    B90N10.sufficientPrice N + 0.00000395263867789 * H N ≤ floorThree N - debit N := by
  have hd : debit N ≤ 0.076860708455107932 * H N - prefixCredit N := min_le_left _ _
  unfold B90N10.sufficientPrice floorThree
  rw [max_add,max_add,max_le_iff]
  constructor
  · linarith only [hd,le_max_left (0.174374064361014661 * H N + A90N12.bonus N)
      (0.17436016371306210459 * H N + Tight89.extra N + A90N14.returned N)]
  linarith only [hd,le_max_right (0.174374064361014661 * H N + A90N12.bonus N)
    (0.17436016371306210459 * H N + Tight89.extra N + A90N14.returned N)]

theorem survivor_sharp (hn : threshold ≤ N) (he : Even N) :
    floorThree N - debit N < Bill88.net N (survivor N) + 0.178 * gap N := by
  have h : bill N (removed N) ≤ debit N := by
    refine le_min ?_ (prefix_cap hn)
    have h1 := (exact_split N).1
    unfold Bill88.net at h1
    linarith only [h1,B90N10.prefix_cut hn he]
  linarith only [lower_three hn he,h,(exact_split N).1]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    floorThree N - debit N < Bill88.net N (survivor N) ∧
    floorThree N - debit N + Bill88.reserve N +
        28/69 * max (debit N - 0.109 * (removed N).card) 0 <
      0.15 * (survivor N).card + 0.06515 * H N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  exact ⟨by linarith only [hg,survivor_sharp hn he],
    by linarith only [hg,lower_three hn he,signed_three hn he]⟩

def Remaining (N : ℕ) : Prop :=
  Bill88.net N (survivor N) ≤ floorThree N - debit N ∨
  0.15 * (survivor N).card + 0.06515 * H N ≤
    floorThree N - debit N + Bill88.reserve N +
      28/69 * max (debit N - 0.109 * (removed N).card) 0 ∨
  Close91.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  obtain ⟨hs,hc⟩ := forced hn he hd
  rcases h with h|h|h
  · exact hs.not_ge h
  · exact hc.not_ge h
  exact (Close91.point hn he h).not_ge hd

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := point hn he h
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩

#print axioms lower_three
#print axioms strict_gain
#print axioms survivor_sharp
#print axioms forced
#print axioms point
#print axioms public_point

#print axioms cap
#print axioms exact_split
#print axioms project
#print axioms exclude_witness
#print axioms no_realization
#print axioms survivor_joint
end Article169.A92N10
