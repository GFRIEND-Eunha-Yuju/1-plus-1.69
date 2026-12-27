import Close90
import Anchor90
import A90N17

/-! A second use of the full marking support. The ten off-anchor bands
start at .105, excluding the joint cell (4,7). Preserve the entire excess
over the two-mark cap and the actual first moment at the moving cut. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.B90N17
open Finset Real Sift Charge55 Anchor57
open A90N18 (Y marksAt M core wing)
open A90N08 (pairAt pairs more pair_eq)
open BQ16 (countAt)
open Clip90 (saved)
open Tail90 (tailT)

open V04 (size)
open private Article169.Anchor90.occupancy from Anchor90
variable {N p : ℕ}

theorem support (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    100*(start N p).card + 120 * more N p ≤ 1148 := by
  let F := fun i : ℕ ↦ (J12a.band N (i+1)).filter fun q ↦ q ∣ N-p
  let S := (range 10).biUnion F
  have hd : Set.PairwiseDisjoint (↑(range 10)) F := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun q hi hj ↦ hij ?_
    exact Nat.add_right_cancel ((mem_filter.mp (mem_filter.mp hi).1).2.symm.trans
        (mem_filter.mp (mem_filter.mp hj).1).2)
  have hc : S.card = more N p := card_biUnion hd
  have hl : p < N := by have := (mem_filter.mp hp).2.1; omega
  have facts (q : ℕ) (hq : q ∈ S) :
      q ∈ (N-p).primeFactors ∧ 0.105 ≤ size N q := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
    obtain ⟨h,hq'⟩ := mem_filter.mp hi
    have pr := (Prime55.facts hn (mem_filter.mp h).1).1
    have hi' : 1 ≤ Tables.level N q := by rw [(mem_filter.mp h).2]; omega
    have hx := (V18.le_level_iff (N := N) (q := q) (j := 1) (by decide) (by decide)).mp hi'
    change (((21/200:ℚ):ℝ)) ≤ size N q at hx
    exact ⟨Nat.mem_primeFactors.mpr ⟨pr,hq',Nat.sub_ne_zero_of_lt hl⟩,by norm_num at hx; linarith only [hx]⟩
  have hdis : Disjoint (start N p) S := by
    refine disjoint_left.mpr fun q h g => ?_
    exact (BM19.start_size h).2.not_ge (facts q g).2
  have hs : start N p ∪ S ⊆ (N-p).primeFactors :=
    union_subset (BM19.start_subset hl) (fun q hq => (facts q hq).1)
  have hm : (∑ q ∈ start N p ∪ S, size N q) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hs fun q _ _ =>
      div_nonneg (log_natCast_nonneg q) (log_natCast_nonneg N)).trans
        (BG02.sum_size (above hn) (Nat.sub_le N p))
  rw [sum_union hdis] at hm
  have ha := sum_le_sum (s:=start N p) fun q hq => (BM19.start_size hq).1
  have hb := sum_le_sum (s:=S) fun q hq => (facts q hq).2
  simp only [sum_const,nsmul_eq_mul,ordinary,hc] at ha hb
  have h : 100*((start N p).card:ℝ) + 120*(more N p:ℝ) ≤ 1149 := by
    linarith only [ha,hb,hm,Nat.cast_nonneg (α:=ℝ) (more N p)]
  have h' : 100*(start N p).card + 120*more N p ≤ 1149 := by exact_mod_cast h
  omega

private theorem table : ∀ a ∈ range 12, ∀ b ∈ range 12, 100*a+120*b ≤ 1148 →
    2*a.choose 2 + a*b + (if a+b = 1 ∧ a ≠ 0 then 1 else 0) ≤
      a + 3*(a+b-2) + 8*a.choose 4 := by decide +kernel

theorem row_bound (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 8 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  obtain ⟨h1,h2⟩ := Article169.Anchor90.occupancy hn hp
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) (support hn hp)
  have hr : 2*(start N p).card.choose 2 + (start N p).card * more N p +
      (if p ∈ wing N Y then 1 else 0) ≤
      (start N p).card + 3 * Anchor90.excess N p + 8 * (start N p).card.choose 4 +
      (if p ∈ tailT N then 1 else 0) := by
    have hi : p ∈ tailT N ↔ p ∈ wing N Y ∧ (start N p).card = 0 := mem_filter
    have hx : p ∈ wing N Y → marksAt N p Y = 1 := fun h ↦ (mem_filter.mp h).2
    unfold Anchor90.excess
    by_cases hT : p ∈ wing N Y
    · have hm := hx hT
      by_cases hz : (start N p).card = 0
      · rw [ite_eq_left hT,ite_eq_left (hi.mpr ⟨hT,hz⟩)]
        split_ifs at ht <;> omega
      · rw [ite_eq_left hT,ite_eq_right (fun h ↦ hz (hi.mp h).2)]
        split_ifs at ht <;> omega
    · rw [ite_eq_right hT,ite_eq_right (fun h ↦ hT (hi.mp h).1)]
      split_ifs at ht <;> omega
  unfold pairAt
  have hr' := (Nat.cast_le (α:=ℝ)).mpr hr
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] using hr'

theorem combined (hn : threshold ≤ N) :
    A90N08.pairs N + ((wing N Y).card:ℝ) ≤ J12a.bandCount N 0 + 3 * saved N Y +
      8 * Quartic70.fourth N + ((tailT N).card:ℝ) := by
  have h := sum_le_sum fun p hp ↦ row_bound hn hp
  unfold Anchor90.excess at h
  unfold saved
  have hs : wing N Y ⊆ V20.survivors N := (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',← pair_eq,BM13.count] at h
  exact h


theorem weighted (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3 ≤
      2 * (D12 N:ℝ) + (2 * ((wing N Y).card:ℝ) + (tailT N).card)/3 +
      2 * ((core N Y).card:ℝ) + (8/3) * Quartic70.fourth N + 2 * H N / 10^107 := by
  linarith only [Clip90.chen_cut hn Y,Clip90.split N Y,combined hn]

def unused (N : ℕ) : ℝ := J12a.bandCount N 0 + 3 * saved N Y +
  8 * Quartic70.fourth N + (tailT N).card - (A90N08.pairs N + (wing N Y).card)

theorem unused_nn (hn : threshold ≤ N) : 0 ≤ unused N := sub_nonneg.mpr (combined hn)

def firstReturn (N : ℕ) :=
  1.47538068270753 * BE11.base N + 5.04e-13 * H N - M N Y

theorem firstReturn_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ firstReturn N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  exact sub_nonneg.mpr ((A90N18.transfer hn he A90N18.Y_lt.le).trans
    (add_le_add (mul_le_mul_of_nonneg_right (A90N18.grid hn) hb) le_rfl))

theorem first (hn : threshold ≤ N) (he : Even N) :
    6.76311160605557 * H N + 6.7631116060493 * (H N / log N) + firstReturn N <
      2 * ((V20.survivors N).card : ℝ) - M N Y := by
  have h := D89N01.root hn he
  unfold firstReturn
  unfold BE11.base at h ⊢
  have hp := P13.hpos (above hn)
  linarith only [h,D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.762261113997513871331 * H N + (unused N + 4 * A78N17.plus00 N + 3 * firstReturn N)/6 +
      3.38155580302465 * (H N / log N) < (D12 N:ℝ) := by
  unfold unused
  linarith only [first hn he,Clip90.chen_cut hn Y,Clip90.split N Y,A90N08.net hn he,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.762261113997513871331 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N,unused_nn hn,firstReturn_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


section Local
open Kernel53 Scheme53 Ideal53 Ux17 Duo55 GoldbachBelowTwo.Sieve
open private Article169.A80N17.expanded Article169.A80N17.included Article169.A80N17.degree from A80N17
open private Article169.A79N03.first from A79N03
open private Article169.C89N02.old_eq from C89N02

theorem single (hn : threshold ≤ N) (he : Even N) :
    B76N17.singleErr N ≤ 5.04e-13 * H N := by
  refine le_trans ?_ (C89N02.fullBV hn he)
  unfold B76N17.singleErr
  rw [← Article169.C89N02.old_eq hn]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro q hq
  obtain ⟨hp,hd,hl,hu⟩ := V04.mem_band.mp hq
  exact V04.mem_band.mpr ⟨hp,hd,hl,hu.trans (by norm_num)⟩

theorem wide (hn : threshold ≤ N) (he : Even N) :
    A80N17.wideErr N ≤ 0.000000000006033 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have info (t : Finset ℕ) (ht : t ∈ Article169.A80N17.expanded N) :
      (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    swap
    · exact (Article169.A80N17.included hn h).2
    rcases mem_union.mp h with h|h
    · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
    have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
    exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
  have hb : A80N17.wideErr N ≤ 1.00000000000001 * A85N12.fee a 2 :=
    A85N12.localized a (s:=Article169.A80N17.expanded N) (D:=BE07.radius N) (c:=ordinary) hn he
      (by norm_num [ordinary]) le_rfl (fun t ht => (info t ht).1)
      (fun _ ht => Article169.A80N17.degree hn ht) (fun t ht => (info t ht).2) false
  have hx (k : ℕ) : 0 ≤ A85N12.net a k := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at hb
  linarith only [hb,hx 1,hx 3,hx 4,ha,A85N12.split_net a,P13.hpos (above hn)]

theorem net (hn : threshold ≤ N) (he : Even N) :
    4 * A78N17.plus00 N - 0.733089611698603 * H N ≤ A90N08.pairs N - J12a.bandCount N 0 := by
  linarith only [A90N08.pair_price hn he,Article169.A79N03.first hn he,single hn he,wide hn he]
end Local

theorem signed_full (hn : threshold ≤ N) (he : Even N) :
    0.762354958994580037997 * H N + (unused N + 4 * A78N17.plus00 N + 3 * firstReturn N)/6 +
      3.38155580302465 * (H N / log N) < (D12 N:ℝ) := by
  unfold unused
  linarith only [first hn he,Clip90.chen_cut hn Y,Clip90.split N Y,net hn he,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen_full (hn : threshold ≤ N) (he : Even N) :
    0.762354958994580037997 * H N < (D12 N:ℝ) := by
  linarith only [signed_full hn he,A78N17.plus_nonneg N,unused_nn hn,firstReturn_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


#print axioms signed_full
#print axioms chen_full

section Micro
open C89N02 (term splitBand)
open private Article169.A90N18.Micro.node Article169.A90N18.Micro.factor
  Article169.A90N18.Micro.lines Article169.A90N18.Micro.bill Article169.A90N18.Micro.intc
  Article169.A90N18.Micro.slope Article169.A90N18.Micro.partial_cost from A90N18
open private Article169.R66A17.block Article169.R66A17.subset_block
  Article169.R66A17.bounds from R66A17
open Article169.A90N18.Micro

set_option maxHeartbeats 80000000 in
theorem anchor_grid (hn : threshold ≤ N) :
    (∑ q ∈ A90N18.marked N 0.105, term N q) ≤ 0.18853179436 := by
  have h0 : ordinary ≤ (Article169.A90N18.Micro.node 149:ℝ) := by norm_num [Article169.A90N18.Micro.node,ordinary]
  have h1 : (Article169.A90N18.Micro.node 149:ℝ) ≤ 0.105 := by norm_num [Article169.A90N18.Micro.node]
  have h2 : (0.105:ℝ) ≤ Article169.A90N18.Micro.node (149+1) := by norm_num [Article169.A90N18.Micro.node]
  have ha : 0.01 ≤ (Article169.A90N18.Micro.node 149:ℝ) := by norm_num [Article169.A90N18.Micro.node]
  have hc : (∑ i ∈ range 149, Article169.A90N18.Micro.bill i : ℚ) ≤ 0.18837962713165 := by decide +kernel
  have hh := (Article169.A90N18.Micro.partial_cost hn 149 (by decide)).trans ((Rat.cast_le (K:=ℝ)).mpr hc)
  push_cast at hh
  have hv : Article169.A90N18.Micro.intc 149 + Article169.A90N18.Micro.slope 149 * Article169.A90N18.Micro.node (149+1) ≤ (1.00590729418008:ℚ) := by decide +kernel
  have hv' := (Rat.cast_le (K:=ℝ)).mpr hv
  push_cast at hv'
  have hs : (0:ℝ) ≤ Article169.A90N18.Micro.slope 149 := by exact_mod_cast (Article169.A90N18.Micro.lines 149 (by decide)).1
  have hf : (∑ q ∈ V04.band N (Article169.A90N18.Micro.node 149) 0.105, term N q) ≤
        1.00590729418008 * ∑ q ∈ Article169.R66A17.block N (Article169.A90N18.Micro.node 149) 0.105, 1 / ((q:ℝ)-1) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun q hq => ?_) (sum_le_sum_of_subset_of_nonneg
      (Article169.R66A17.subset_block hn) ?_)
    · obtain ⟨hp,_,hl,hu⟩ := V04.mem_band.mp hq
      have pr := (mem_filter.mp hp).2
      have hb := (Article169.A90N18.Micro.factor hn (by decide : 149 < 1280) pr hl (hu.trans_le h2)).trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (hu.le.trans h2) hs)).trans hv')
      exact (div_le_div_of_nonneg_right hb
        (sub_nonneg.mpr (by exact_mod_cast pr.one_le) : 0 ≤ (q:ℝ)-1)).trans_eq (by ring)
    intro q hq _
    have hp := (Article169.R66A17.bounds hn hq).1
    have hq0 : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp.one_le)
    positivity
  have hu := A90N18.reciprocal_high hn ha h1
  have hu' : (∑ q ∈ Article169.R66A17.block N (Article169.A90N18.Micro.node 149) 0.105, 1 / ((q:ℝ)-1)) ≤
      0.000151273605 := hu.trans (by norm_num [Article169.A90N18.Micro.node])
  unfold A90N18.marked
  rw [splitBand h0 h1]
  linarith only [hh,hf,hu']

theorem anchor_first (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 0 ≤ 0.18853179436 * BE11.base N + 5.04e-13 * H N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (b:=M N 0.105) ?_ ((A90N18.transfer hn he (by norm_num : (0.105:ℝ) ≤ 1/3)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (anchor_grid hn) hb) le_rfl))
  rw [← BM13.count]
  refine sum_le_sum fun p hp => Nat.cast_le.mpr (card_le_card ?_)
  have hl : p < N := by have := (mem_filter.mp hp).2.1; omega
  exact fun q hq => mem_filter.mpr ⟨BM19.start_subset hl hq,(BM19.start_size hq).2⟩
end Micro
#print axioms anchor_first

def anchorReturn (N : ℕ) :=
  0.18853179436 * BE11.base N + 5.04e-13 * H N - J12a.bandCount N 0
def pairReturn (N : ℕ) :=
  A90N08.pairs N - (1.699979049981901 * H N + 4 * A78N17.plus00 N)

theorem anchorReturn_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ anchorReturn N :=
  sub_nonneg.mpr (anchor_first hn he)
theorem pairReturn_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ pairReturn N := by
  unfold pairReturn
  linarith only [A90N08.pair_price hn he,wide hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    5.95227790260206194 * H N + 5.95227790259678 * (H N / log N) +
      firstReturn N + anchorReturn N / 3 <
      2 * ((V20.survivors N).card : ℝ) - M N Y - J12a.bandCount N 0 / 3 := by
  have h := D89N01.root hn he
  unfold firstReturn anchorReturn
  unfold BE11.base at h ⊢
  have hp := P13.hpos (above hn)
  linarith only [h,D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

def credit (N : ℕ) := (unused N + 4 * A78N17.plus00 N + 3 * firstReturn N +
  anchorReturn N + pairReturn N)/6 + 2.97613895129839 * (H N / log N)

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N := by
  unfold credit
  linarith only [A78N17.plus_nonneg N,unused_nn hn,firstReturn_nn hn he,
    anchorReturn_nn hn he,pairReturn_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem joint_signed (hn : threshold ≤ N) (he : Even N) :
    0.76244955088124334 * H N + credit N < (D12 N:ℝ) := by
  unfold credit unused pairReturn
  linarith only [joint hn he,Clip90.chen_cut hn Y,Clip90.split N Y,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen_joint (hn : threshold ≤ N) (he : Even N) :
    0.76244955088124334 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (credit_nn hn he)) (joint_signed hn he)

#print axioms joint_signed
#print axioms chen_joint

theorem log_cut :
    log ((1-0.476191676293375782777)/0.476191676293375782777) ≤ 0.095305368483251283847 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476191676293375782777) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392581 * H N < (D 0.90909528302968 N:ℝ) := by
  have h := chen_joint hn he
  rw [P01.split 0.90909528302968, Nat.cast_add] at h
  have h' := Fine89.excluded hn he (b:=0.90909528302968) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.90909528302968 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p90909528302968 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90909528302968 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p90909528302968

/-- Only marks falling below the cap contribute to this increment. -/
def cappedStrip (N : ℕ) := Clip90.debit N (1/3) - Clip90.debit N Y

theorem strip_bounds (N : ℕ) :
    0 ≤ cappedStrip N ∧ cappedStrip N ≤ C89N03.M N - M N Y := by
  have hm (p : ℕ) : marksAt N p Y ≤ marksAt N p (1/3) := by
    refine card_le_card fun q hq => ?_
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.trans A90N18.Y_lt⟩
  have hs : saved N Y ≤ saved N (1/3) :=
    sum_le_sum fun p _ => Nat.cast_le.mpr (Nat.sub_le_sub_right (hm p) 2)
  unfold cappedStrip
  constructor
  · exact sub_nonneg.mpr (sum_le_sum fun p _ => Nat.cast_le.mpr (min_le_min (hm p) le_rfl))
  · change _ ≤ M N (1/3) - M N Y
    linarith only [Clip90.split N (1/3),Clip90.split N Y,hs]

/-- Full marks and the capped strip are kept exactly, with no double counting. -/
theorem full_surplus (N : ℕ) :
    firstReturn N + saved N Y = 1.47538068270753 * BE11.base N + 5.04e-13 * H N -
      C89N03.M N + A90N17.surplus N + cappedStrip N := by
  change firstReturn N + saved N Y = 1.47538068270753 * BE11.base N + 5.04e-13 * H N -
      M N (1/3) + saved N (1/3) + cappedStrip N
  unfold firstReturn cappedStrip
  linarith only [Clip90.split N (1/3),Clip90.split N Y]

def fullCredit (N : ℕ) :=
  (3 * (1.47538068270753 * BE11.base N + 5.04e-13 * H N - C89N03.M N +
    A90N17.surplus N + cappedStrip N) + 0.18853179436 * BE11.base N + 5.04e-13 * H N +
    8 * Quartic70.fourth N + (tailT N).card - (wing N Y).card - 1.699979049981901 * H N)/6 +
    2.97613895129839 * (H N / log N)

theorem credit_eq (N : ℕ) : credit N = fullCredit N := by
  unfold credit fullCredit unused anchorReturn pairReturn
  linarith only [full_surplus N]

open A90N09.Coupled (pairWave)

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    0.049093948709901014 * H N + credit N < (D b170 N:ℝ) + pairWave N 4 / 8 := by
  have hc := joint_signed hn he
  rw [P01.split b170,Nat.cast_add] at hc
  linarith only [hc,Ledger90.wave hn he]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.76244611162324334 * H N + credit N < (B b170 N:ℝ) ∧
    0.392724075615208112 * H N + 8 * fullCredit N < pairWave N 4 ∧
    ¬ Close90.Remaining N := by
  have hc := joint_signed hn he
  rw [P01.split b170,Nat.cast_add] at hc
  rw [← credit_eq]
  exact ⟨by linarith only [hc,hd],by linarith only [anchor hn he,hd],
    mt (Close90.point hn he) (not_lt.mpr hd)⟩

def Remaining (N : ℕ) : Prop :=
  pairWave N 4 ≤ 0.392724075615208112 * H N + 8 * credit N ∨
  (B b170 N:ℝ) ≤ 0.76244611162324334 * H N + fullCredit N ∨ Close90.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  obtain ⟨hb,hw,hr⟩ := obstruction hn he hd
  rw [← credit_eq] at hw
  unfold Remaining at h
  rw [← credit_eq] at h
  exact h.elim hw.not_ge (fun h' => h'.elim hb.not_ge hr)

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

#print axioms strip_bounds
#print axioms full_surplus
#print axioms credit_eq
#print axioms credit_nn
#print axioms anchor
#print axioms obstruction
#print axioms printed

/-- Substitute the two triple statistics for the whole excess; no pair count needed. -/
def mixedCredit (N : ℕ) :=
  (3 * (1.47538068270753 * BE11.base N + 5.04e-13 * H N - C89N03.M N +
    Base58.triples N + (0.16/0.6142)*A77N16.mixed N) +
    0.18853179436 * BE11.base N + 5.04e-13 * H N +
    2 * Quartic70.fourth N + (tailT N).card - (wing N Y).card - 1.699979049981901 * H N)/6 +
    2.97613895129839 * (H N / log N)

theorem mixed_le (N : ℕ) : mixedCredit N + cappedStrip N / 2 ≤ credit N := by
  rw [credit_eq]
  unfold mixedCredit fullCredit
  linarith only [(A90N17.mixed_surplus N).1]

theorem mixed_anchor (hn : threshold ≤ N) (he : Even N) :
    0.049093948709901014 * H N +
      max (2/3 * A78N17.plus00 N) (mixedCredit N + cappedStrip N / 2) <
      (D b170 N:ℝ) + pairWave N 4 / 8 := by
  refine lt_of_le_of_lt (add_le_add le_rfl (max_le ?_ (mixed_le N))) (anchor hn he)
  unfold credit
  linarith only [unused_nn hn,firstReturn_nn hn he,anchorReturn_nn hn he,pairReturn_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := point hn he h
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩

#print axioms mixed_anchor
#print axioms public_point
end Article169.B90N17
