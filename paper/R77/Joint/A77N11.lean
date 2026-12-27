import Close76
import B76N11
import Route56.F15

/-! A single side mark with no first-band anchor. Integrate each rectangle
using its own two first moments. The two orientations of a side pair
share a discrepancy. Keep the excess on rows with many early factors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.A77N11
open Finset Filter Sift BQ16 Anchor57 Charge55 Duo55
open private Article169.BF15.rectangle Article169.BF15.budget Article169.BF15.fee
  Article169.BF15.weight Article169.BF15.weight_nonneg Article169.BF15.point
  Article169.BF15.main from Route56.F15
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.apart
  Article169.BQ16.acts Article169.BQ16.cross_eq Article169.BQ16.diag_eq
  Article169.BQ16.early from Route60.Q16
open private Article169.Next75A17.tag Article169.Next75A17.digit
  Article169.Next75A17.same Article169.Next75A17.crossTag from Next75A17
open private Article169.A76N18.base_nn from A76N18
open private Article169.R70A15.budget from R70A15
variable {N i j p q : ℕ}
local notation "W" => Article169.BF15.weight
local notation "F" => Article169.BF15.fee
local notation "M" => Article169.BF15.main
local notation "keys11" => Article169.BQ16.keys
local notation "tag" => Article169.Next75A17.tag
local notation "dig" => Article169.Next75A17.digit
private def cost (i j : ℕ) := Article169.BF15.budget i j / F i j

private theorem positive : ∀ i ∈ range 3, ∀ j ∈ range 3, 0 < F i j := by decide +kernel

private theorem cell (hn : threshold ≤ N) (he : Even N)
    (hi : i < 3) (hj : j < 3) (hp : p ∈ J12a.band N i)
    (hq : q ∈ J12a.band N j) (hne : p ≠ q) :
    (F i j:ℝ) * M N {p,q} ≤ BE11.base N * W N (p,q) := by
  have h := Article169.BF15.point hn he (Article169.BQ16.early hi hp)
    (Article169.BQ16.early hj hq) hne
  rw [BF04.pair hne,(mem_filter.mp hp).2,(mem_filter.mp hq).2] at h
  simpa only [BE11.base,Article169.BF15.fee,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat] using h

private theorem integrate (hn : threshold ≤ N) (he : Even N)
    (hi : i < 3) (hj : j < 3) {s : ℝ}
    (h : (F i j:ℝ) * s ≤ BE11.base N *
      ∑ x ∈ J12a.band N i ×ˢ J12a.band N j, W N x) :
    s ≤ (cost i j:ℝ) * BE11.base N := by
  have hp : (0:ℝ) < F i j := by exact_mod_cast positive i (mem_range.mpr hi) j (mem_range.mpr hj)
  rw [cost,Rat.cast_div,div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm s,mul_comm _ (BE11.base N)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Article169.A76N18.base_nn N he))
  rw [sum_product,sum_comm]
  exact Article169.BF15.rectangle hn hi hj

private theorem mixedMain (hn : threshold ≤ N) (he : Even N)
    (hi : i < 3) (hj : j < 3) (hij : i ≠ j) :
    (∑ t ∈ keys11 N i j, M N t) ≤ (cost i j:ℝ) * BE11.base N := by
  apply integrate hn he hi hj
  rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hij N),mul_sum,mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  exact cell hn he hi hj hp hq (Article169.BQ16.apart hij hp hq)

private theorem sameMain (hn : threshold ≤ N) (he : Even N) (hi : i < 3) :
    2 * (∑ t ∈ (J12a.band N i).powersetCard 2, M N t) ≤ (cost i i:ℝ) * BE11.base N := by
  apply integrate hn he hi hi
  let S := J12a.band N i ×ˢ J12a.band N i
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  let f := fun z ↦ BE11.base N * W N z
  have hz : ∀ z ∈ S, 0 ≤ f z := by
    intro z hz
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    exact mul_nonneg (Article169.A76N18.base_nn N he) (Article169.BF15.weight_nonneg hn
      (mem_product.mpr ⟨Article169.BQ16.early hi hp,Article169.BQ16.early hi hq⟩))
  rw [mul_left_comm,mul_sum,mul_sum,mul_sum]
  refine le_trans (b := ∑ t ∈ (J12a.band N i).powersetCard 2,
    ∑ z ∈ S with g z = t, f z) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun z ↦ g z = {p,q}) := by
      intro z hz'
      rcases mem_insert.mp hz' with rfl | hz'
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hz']
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) sub
      (fun z h _ ↦ hz z (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]),two_mul]
    refine add_le_add (cell hn he hi hi hp hq hpq) ?_
    rw [pair_comm p q]
    exact cell hn he hi hi hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z h _ ↦ hz z h

private def loss (N : ℕ) (t : Finset ℕ) :=
  |Kernel53.test true N (modulus t) ordinary (BE07.radius N t) (Kernel53.realAP N) - M N t|
private def fee (N k : ℕ) := ∑ t ∈ duo N with tag N t = k, loss N t

private theorem priced (hn : threshold ≤ N) (he : Even N) {S : Finset (Finset ℕ)} {k : ℕ}
    (hs : S ⊆ duo N) (hf : ∀ t ∈ S, tag N t = k) :
    (∑ t ∈ S, Article169.BQ16.acts N t) ≤ (∑ t ∈ S, M N t) + fee N k := by
  have hl : (∑ t ∈ S, loss N t) ≤ fee N k :=
    sum_le_sum_of_subset_of_nonneg (fun t ht ↦ mem_filter.mpr ⟨hs ht,hf t ht⟩)
      (fun _ _ _ ↦ abs_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl hl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

private theorem mixedCost (hn : threshold ≤ N) (he : Even N)
    (hi : i < 3) (hj : j < 3) (hij : i ≠ j) :
    cross N i j ≤ (cost i j:ℝ) * BE11.base N + fee N (dig i + dig j) := by
  rw [Article169.BQ16.cross_eq hi hj hij N]
  refine (priced hn he ?_ (Article169.Next75A17.crossTag N hij)).trans
    (add_le_add (mixedMain hn he hi hj hij) le_rfl)
  intro t ht
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr ⟨p,q,Article169.BQ16.apart hij hp hq,rfl⟩⟩
  intro r hr
  rcases mem_insert.mp hr with h|h
  · rw [h]; exact Article169.BQ16.early hi hp
  · rw [mem_singleton.mp h]; exact Article169.BQ16.early hj hq

private theorem sameCost (hn : threshold ≤ N) (he : Even N) (hi : i < 3) :
    2 * diag N i ≤ (cost i i:ℝ) * BE11.base N + 2 * fee N (dig i + dig i) := by
  have hs : (J12a.band N i).powersetCard 2 ⊆ duo N := by
    intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hp ↦ Article169.BQ16.early hi (hs hp),hc⟩
  rw [Article169.BQ16.diag_eq N hi]
  linarith only [priced hn he hs (Article169.Next75A17.same N i),sameMain hn he hi]

private theorem shared (hn : threshold ≤ N) (he : Even N) :
    fee N 1 + fee N 4 + 2 * (fee N 2 + fee N 5 + fee N 8) ≤ 6 * totalErr N := by
  have h : (∑ k ∈ ({1,4,2,5,8} : Finset ℕ), fee N k) ≤ ∑ t ∈ duo N, loss N t := by
    unfold fee
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have herr : (∑ t ∈ duo N, loss N t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    exact BM17.mixed_abs_sum (D := BE07.radius N) hn (fun _ ht => BD08.fits_some hn ht)
      (fun _ ht => BE07.support hn ht) true (by norm_num)
      (fun _ _ => BL04.beta hn he _)
  have hf (k : ℕ) : 0 ≤ fee N k := sum_nonneg fun _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at h
  linarith only [h,herr,hf 1,hf 4]

private theorem numeric : cost 0 1 + cost 0 2 + cost 1 1 + 2 * cost 1 2 + cost 2 2 ≤
    (0.124878505134642:ℚ) := by decide +kernel

/-- The mixed pair is counted once, and the side-side pair twice. -/
theorem pairs (hn : threshold ≤ N) (he : Even N) :
    Base60.mixed N + 2 * Base60.sidePairs N ≤
      0.124878505134642 * BE11.base N + 6 * totalErr N := by
  have h01 := mixedCost hn he (by decide : 0 < 3) (by decide : 1 < 3) (by decide)
  have h02 := mixedCost hn he (by decide : 0 < 3) (by decide : 2 < 3) (by decide)
  have h12 := mixedCost hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide)
  have h11 := sameCost hn he (by decide : 1 < 3)
  have h22 := sameCost hn he (by decide : 2 < 3)
  norm_num [Article169.Next75A17.digit] at h01 h02 h12 h11 h22
  have hc := (Rat.cast_le (K:=ℝ)).mpr numeric
  push_cast at hc
  rw [BQ16.mixed_eq,BQ16.sidePairs_eq]
  linarith only [h01,h02,h12,h11,h22,shared hn he,
    mul_le_mul_of_nonneg_right hc (Article169.A76N18.base_nn N he)]

#print axioms pairs

/-- Excess measured in thirty-sixths. On one-anchor rows we keep the
full pair count on *both* side bands, even for non-clean survivors. -/
def extra (a b : ℕ) : ℕ :=
  if b = 0 then 36 * a.choose 4
  else if a = 0 then 36 * b * (b-2)
  else if a = 1 then 65 * b.choose 2
  else if a = 2 then 12*b + 58*b.choose 2
  else if a = 3 then 51 * b.choose 2
  else if a = 4 then 8 * b.choose 2
  else if 7 ≤ a then 12 * a.choose 3
  else 0

def refund (N : ℕ) : ℝ :=
  (∑ p ∈ V20.survivors N, (extra (Base60.a N p) (Base60.b N p) : ℝ)) / 36

def one (N : ℕ) := (V20.survivors N).filter fun p ↦ Base60.a N p = 0 ∧ Base60.b N p = 1

theorem refund_nonneg (N : ℕ) : 0 ≤ refund N :=
  div_nonneg (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by norm_num)

private theorem finite : ∀ a b : Fin 12, 100*a.val + 120*b.val ≤ 1148 →
    36*b.val + 24*(a.val.choose 2*b.val) + 7*(a.val*b.val.choose 2) + extra a.val b.val ≤
      36*(if a.val=0 ∧ b.val=1 then 1 else 0) + 36*(a.val*b.val) +
        72*b.val.choose 2 + 36*a.val.choose 4 := by decide +kernel

open private Article169.B76N18.mass_eq from B76N18

theorem isolate (N : ℕ) :
    B76N18.mass N + 2/3 * Base60.missed N + 7/36 * BQ14.sideTriples N + refund N ≤
      ((one N).card:ℝ) + Base60.mixed N + 2 * Base60.sidePairs N + Quartic70.fourth N := by
  have h : 36 * B76N18.mass N + 24*Base60.missed N + 7*BQ14.sideTriples N +
      (∑ p ∈ V20.survivors N, (extra (Base60.a N p) (Base60.b N p) : ℝ)) ≤
      36 * ((one N).card:ℝ) + 36*Base60.mixed N + 72*Base60.sidePairs N + 36*Quartic70.fourth N := by
    rw [Article169.B76N18.mass_eq,one,← sum_boole]
    simp only [Base60.missed,BQ14.sideTriples,Base60.mixed,Base60.sidePairs,Quartic70.fourth,
      Base60.a,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    have hb := Article169.R70A15.budget hp
    have h := finite ⟨(start N p).card, by omega⟩ ⟨Base60.b N p, by omega⟩ hb
    dsimp only at h
    have hr := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at hr
    exact hr
  unfold refund
  linarith only [h]

theorem side_balance (hn : threshold ≤ N) (he : Even N) :
    1.5466347913521368 * (H N + 0.999999999999 * (H N / Real.log N)) -
      12 * totalErr N + Base60.mixed N + 2 * Base60.sidePairs N ≤ B76N18.mass N := by
  have h : 12.9023389317 * (H N + 0.999999999999 * (H N / Real.log N)) ≤
    BE11.base N := R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  unfold B76N18.mass
  linarith only [h,pairs hn he,A76N18.label1 hn he,A76N18.label2 hn he,
    hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem one_lower (hn : threshold ≤ N) (he : Even N) :
    1.55346156770762881 * H N + 1.5552742929396399 * (H N / Real.log N) -
      1109/60 * totalErr N + refund N < ((one N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),isolate N,
    side_balance hn he,QuarticEnvelope74.bound hn he,B76N16.mixed12 hn he,
    B76N18.tri_le N,Next75A19.mixed_lower_log hn he]

private theorem cover (N : ℕ) :
    ((one N).card:ℝ) ≤ (A76N18.short N).card + ((B76N18.single N).card:ℝ) +
      ((V20.survivors N \ Base57.clean N).card:ℝ) := by
  have hs : one N ⊆ (A76N18.short N ∪ B76N18.single N) ∪
      (V20.survivors N \ Base57.clean N) := by
    intro p hp
    obtain ⟨hv,ha,hb⟩ := mem_filter.mp hp
    by_cases hc : p ∈ Base57.clean N
    · have h : p ∈ A76N18.clean N :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨hv,ha,hb.ge,by omega⟩,hc⟩
      refine mem_union_left _ ?_
      rcases lt_or_ge (N-p).primeFactorsList.length 3 with hl|hl
      · exact mem_union_left _ (mem_filter.mpr ⟨h,hl⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h,hl⟩,hb⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,hc⟩)
  exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem short_single (hn : threshold ≤ N) (he : Even N) :
    1.55346156770762880 * H N + 1.5552742929396399 * (H N / Real.log N) -
      1109/60 * totalErr N + refund N - (B76N18.single N).card < ((A76N18.short N).card:ℝ) := by
  linarith only [one_lower hn he,cover N,BN09.exceptional_card hn,P13.hpos (above hn)]

theorem single_count (hn : threshold ≤ N) (he : Even N) :
    2.18222507847882790 * H N + 2.1915330854461593 * (H N / Real.log N) -
      (3592432402273/119878800000 + 1649/60) * totalErr N +
      refund N - Close76.singleCost N < (D b170 N:ℝ) := by
  have ht : ((Band59.short N).card:ℝ) + (A76N18.short N).card ≤ D b170 N := by
    exact_mod_cast A76N18.lower_count hn (show A76N18.index ≤ b170 by norm_num [A76N18.index,b170])
  unfold Close76.singleCost
  linarith only [Fusion76.short hn he,short_single hn he,ht]

#print axioms single_count

/-! Subtract the isolated ordered carrier *before* estimating the
mixed moment. This cancels both mixed pair charges. Multiple anchors
pay the resulting deficit out of the part of the spill outside singles. -/

open private Article169.Incidence75.kept from Incidence75
open private Article169.R70A15.paid_rows from R70A15
open private Article169.B76N11.first from B76N11

private def useRow (a b : ℕ) := if 2 ≤ a then a*(a-2)+b else 0
private def spent (N p : ℕ) : ℝ := (useRow (Base60.a N p) (Base60.b N p):ℝ) +
  0.1034 * (((start N p).card.choose 2:ℝ) * Base60.b N p)

def repeated (a b : ℕ) := if a = 1 then (b-1)^2 else b*(b-2)
def saving (N : ℕ) := ∑ p ∈ V20.survivors N, (repeated (Base60.a N p) (Base60.b N p):ℝ)

private theorem table : ∀ a b : Fin 12, 100*a.val + 120*b.val ≤ 1148 →
    b.val + 2*a.val.choose 2 + (if a.val=1 ∧ b.val=0 then 1 else 0) +
      repeated a.val b.val ≤ (if a.val=0 ∧ b.val=1 then 1 else 0) +
      a.val + 2*b.val.choose 2 + useRow a.val b.val := by decide +kernel

private theorem multiple : ∀ a b : Fin 12, 100*a.val + 120*b.val ≤ 1148 →
    10000 * useRow a.val b.val + 1034*(a.val.choose 2*b.val) ≤ 6050000 ∧
    10000 * useRow a.val b.val + 1034*(a.val.choose 2*b.val) + 20000 * a.val ≤
      10000*(a.val*a.val) + 5653*(a.val*b.val) + (if a.val=1 then 10000 else 0) := by
  decide +kernel

private theorem use_bounds (hp : p ∈ V20.survivors N) :
    spent N p ≤ 605 ∧ ((start N p).card ≠ 1 →
    spent N p ≤ ((start N p).card:ℝ) * ((start N p).card - (2:ℝ) + 0.56537*Base60.b N p)) := by
  have hb := Article169.R70A15.budget hp
  obtain ⟨hl,hu⟩ := multiple ⟨(start N p).card,by omega⟩ ⟨Base60.b N p,by omega⟩ hb
  dsimp only at hl hu
  unfold spent Base60.a
  constructor
  · have h := (Nat.cast_le (α := ℝ)).mpr hl
    push_cast at h
    linarith only [h]
  · intro hne
    rw [ite_eq_right hne] at hu
    have h := (Nat.cast_le (α := ℝ)).mpr hu
    have hh := Nat.cast_nonneg (α := ℝ) ((start N p).card * Base60.b N p)
    push_cast at h hh
    linarith only [h,hh]

private theorem spend (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, spent N p) - 1210 * (H N / 10^150) ≤
      R70A15.outside N + 0.6 * Base58.triples N := by
  have hs : Base57.clean N \ Base59.single N ⊆ V20.survivors N :=
    sdiff_subset.trans inter_subset_left
  have h := Article169.Incidence75.kept hn (spent N) (fun _ hp ↦ (use_bounds hp).1)
    (fun p hp ↦ by simp [spent,Base60.a,(mem_filter.mp hp).2,useRow])
  have ht : (∑ p ∈ Base57.clean N \ Base59.single N,
      ((start N p).card.choose 3:ℝ)) ≤ Base58.triples N :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ Nat.cast_nonneg _
  refine h.trans (le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by norm_num))))
  rw [R70A15.outside,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hk : (start N p).card ≠ 1 :=
    fun h ↦ (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  have hu := sum_le_sum (s := start N p) fun r hr ↦
    sub_le_sub_left (Article169.R70A15.paid_rows (hs hp) hr) (1:ℝ)
  rw [← R66A11.net,sum_const,nsmul_eq_mul] at hu
  have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
  rw [Recovery67.extra,R66A11.slack]
  linarith only [(use_bounds (hs hp)).2 hk,hu,hi]

theorem exchange (hn : threshold ≤ N) :
    B76N18.mass N + 2*(∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) +
      ((B76N11.isolated N).card:ℝ) + saving N + 0.1034 * Base60.missed N ≤
      ((one N).card:ℝ) + J12a.bandCount N 0 + 2*Base60.sidePairs N +
        R70A15.outside N + 0.6 * Base58.triples N + 1210 * (H N / 10^150) := by
  have h : B76N18.mass N + 2*(∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) +
      ((B76N11.isolated N).card:ℝ) + saving N ≤
      ((one N).card:ℝ) + J12a.bandCount N 0 + 2*Base60.sidePairs N +
        (∑ p ∈ V20.survivors N, (useRow (Base60.a N p) (Base60.b N p):ℝ)) := by
    rw [Article169.B76N18.mass_eq,← BM13.count,one,B76N11.isolated,← sum_boole,← sum_boole]
    simp only [saving,Base60.sidePairs,Base60.a,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    have hb := Article169.R70A15.budget hp
    have hx := table ⟨(start N p).card,by omega⟩ ⟨Base60.b N p,by omega⟩ hb
    have hr := (Nat.cast_le (α := ℝ)).mpr hx
    push_cast at hr
    exact hr
  have hs := spend hn
  simp only [spent,sum_add_distrib,← mul_sum] at hs
  unfold Base60.missed Base60.a at *
  linarith only [h,hs]

theorem side_only (hn : threshold ≤ N) (he : Even N) :
    0.171597431801289 * BE11.base N - 12 * totalErr N + 2 * Base60.sidePairs N ≤
      B76N18.mass N := by
  have h12 := mixedCost hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide)
  have h11 := sameCost hn he (by decide : 1 < 3)
  have h22 := sameCost hn he (by decide : 2 < 3)
  norm_num [Article169.Next75A17.digit] at h12 h11 h22
  have h : cost 1 1 + 2 * cost 1 2 + cost 2 2 ≤ (0.073153508830469:ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hc
  have hf (k : ℕ) : 0 ≤ fee N k := sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [BQ16.sidePairs_eq,B76N18.mass]
  linarith only [h12,h11,h22,shared hn he,hf 1,hf 4,A76N18.label1 hn he,A76N18.label2 hn he,
    mul_le_mul_of_nonneg_right hc (Article169.A76N18.base_nn N he),
    Article169.A76N18.base_nn N he]

#print axioms exchange
#print axioms side_only

/-- Use the long nonanchored single exactly once. The isolated carrier
remains on the lower-bound side to absorb the ordered tail. -/
theorem together (hn : threshold ≤ N) (he : Even N) :
    0.8151191456194388 * H N + 3.2484321880978224 * (H N / Real.log N) -
      30.614 * totalErr N + saving N + ((B76N11.isolated N).card:ℝ) +
      0.00003 * Next75A15.singlePairs N - Close76.singleCost N < (D b170 N:ℝ) := by
  have ht : ((Band59.short N).card:ℝ) + (A76N18.short N).card ≤ D b170 N := by
    exact_mod_cast A76N18.lower_count hn (show A76N18.index ≤ b170 by norm_num [A76N18.index,b170])
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  have h : 12.9023389317 * (H N + 0.999999999999 * (H N / Real.log N)) ≤
    BE11.base N := R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  have herr : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Close76.singleCost Short76.cost Count75.cost Rank75.credit
  linarith only [ha,ht,exchange hn,cover N,BN09.exceptional_card hn,side_only hn he,h,
    Article169.B76N11.first hn he,R71A08.anchor_full_tight hn he,
    A76N16.single_refund hn,Side75A15.unused_refund N,B76N16.mixed12 hn he,
    Rank75.priced hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),herr]

open R70A01
open private Article169.Side75A11.ramp_sum from Side75A11
variable {x : ℕ × ℕ}

private theorem earlyPrice (hx : x ∈ B76N11.window N) (hs : ¬ 0.24 < V04.size N x.2) :
    Panel74.residue N x + 458/849 ≤ 1 := by
  obtain ⟨hm,hl⟩ := mem_filter.mp hx
  obtain ⟨hr,hu⟩ := BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
  unfold ordinary at hr
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hr]
  rw [← le_sub_iff_add_le,Panel74.residue,R70A01.fee,BN11.price,R70A04.price,
    ← sub_div, sub_sub, ← Article169.Side75A11.ramp_sum]
  refine max_le (by norm_num) ((div_le_iff₀ hd).mpr ?_)
  linarith only [hu,le_of_not_gt hs,le_max_right (0:ℝ) (589/1500 - V04.size N x.2)]

theorem panel_price (N : ℕ) :
    Panel74.tail N + 458/849 * B76N11.before N + B76N11.rebate N ≤
      Next75A01.joint N 0.1345 + ((B76N11.isolated N).card:ℝ) := by
  let w := fun x ↦ Panel74.residue N x * BP03.orderedActual N x
  let initial := (B76N11.window N).filter fun x ↦ ¬ 0.24 < V04.size N x.2
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + ∑ x ∈ B76N11.window N, w x := by
    unfold Panel74.tail Next75A01.joint
    rw [← sum_filter_add_sum_filter_not _ (fun x ↦ V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp only [B76N11.window,mem_filter,not_lt]
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have he : (B76N11.window N).filter (fun x ↦ 0.24 < V04.size N x.2) = B76N11.late N := by
    ext x
    simp only [B76N11.window,B76N11.late,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,by linarith only [h.2]⟩,h.2⟩⟩
  rw [← sum_filter_add_sum_filter_not (B76N11.window N) (fun x ↦ 0.24 < V04.size N x.2) w,he] at h
  change Panel74.tail N = Next75A01.joint N 0.1345 + (B76N11.mass N + ∑ x ∈ initial, w x) at h
  have hl : (∑ x ∈ initial, w x) + 458/849 * B76N11.before N ≤ B76N11.before N := by
    unfold B76N11.before initial
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x hx ↦ ?_
    unfold w
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right (earlyPrice (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      (Nat.cast_nonneg _)).trans_eq (one_mul _)
  linarith only [h,hl,B76N11.decomposition N,B76N11.count_le N]

/-- No ordered residual remains. The original positive base bill and
the long single remain actual. The late rebate is evaluated separately. -/
def remaining (N : ℕ) : ℝ :=
  R66A12.bill N (R70A04.price N) + ((B76N18.single N).card:ℝ) - Rank75.credit N -
    0.106 * Next75A15.singlePairs N - saving N - Next75A01.missed N 0.1345 -
    458/849 * B76N11.before N - B76N11.rebate N

theorem reduced_count (hn : threshold ≤ N) (he : Even N) :
    0.8039671056194388 * H N + 3.2484321880978224 * (H N / Real.log N) -
      (30.614 + 104/283) * totalErr N - remaining N < (D b170 N:ℝ) := by
  have h := together hn he
  unfold Close76.singleCost Short76.cost Count75.cost Reduction74.cost at h
  unfold remaining
  linarith only [h,panel_price N,Next75A01.joint_saved hn he]

#print axioms together
#print axioms panel_price
#print axioms reduced_count

open private Article169.R66A12.row Article169.R66A12.row_sum from R66A12

/-- Keep only the base rows actually used on ranks three and four.
The rebate on the ordered triples uses the true smaller side. -/
def activeBill (N : ℕ) :=
  ∑ p ∈ R66A13.both N, Article169.R66A12.row N p (R70A04.price N)

theorem active_eq (N : ℕ) :
    activeBill N + Panel74.unused N = R66A12.bill N (R70A04.price N) := by
  have hs : R66A13.both N ⊆ V20.survivors N := by
    intro p hp
    have ha : p ∈ BQ19.positive N := (mem_union.mp hp).elim
      R64A06.active_positive R64A06.active_positive
    exact (mem_inter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  rw [activeBill,Panel74.unused,add_comm,sum_sdiff hs,Article169.R66A12.row_sum]

def activeCost (N : ℕ) := activeBill N + ((B76N18.single N).card:ℝ) -
    Panel74.surplus N - 0.13074 * ((Side75A15.collisions N).card:ℝ) -
    0.106 * Next75A15.singlePairs N - saving N - Next75A01.missed N 0.1345 -
    458/849 * B76N11.before N - B76N11.rebate N

theorem active_count (hn : threshold ≤ N) (he : Even N) :
    0.801733949057797 * H N + 3.2461990315361 * (H N / Real.log N) +
      0.1034 * Base60.missed N - (30 + 249/566) * totalErr N -
      activeCost N < (D b170 N:ℝ) := by
  have ht : ((Band59.short N).card:ℝ) + (A76N18.short N).card ≤ D b170 N := by
    exact_mod_cast A76N18.lower_count hn (show A76N18.index ≤ b170 by norm_num [A76N18.index,b170])
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  have h : 12.9023389317 * (H N + 0.999999999999 * (H N / Real.log N)) ≤
    BE11.base N := R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  have hr := Rank75.priced hn he
  unfold Reduction74.cost at hr
  unfold activeCost
  linarith only [ha,ht,exchange hn,cover N,BN09.exceptional_card hn,side_only hn he,h,
    Article169.B76N11.first hn he,R71A08.anchor_full_tight hn he,
    A76N16.single_refund hn,active_eq N,hr,panel_price N,Next75A01.joint_saved hn he,
    hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

/-- A direct comparison on the old cost: the refund dominates 65/36
times the old singleton pair count, including its multiplicities. -/
theorem pair_refund (N : ℕ) : 65/36 * Next75A15.singlePairs N ≤ refund N := by
  have hs : Base59.single N ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (mem_filter.mp hp).1).1
  have he : 65 * Next75A15.singlePairs N ≤
      (∑ p ∈ V20.survivors N, (extra (Base60.a N p) (Base60.b N p):ℝ)) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ Nat.cast_nonneg _)
    rw [Next75A15.singlePairs,mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    have ha : Base60.a N p = 1 := (mem_filter.mp hp).2
    have h := Nat.choose_le_choose 2 (Next75A15.one_le_side (hs hp))
    rw [ha]
    by_cases hb : Base60.b N p = 0
    · rw [hb] at h ⊢
      have h0 : (countAt N p 1).choose 2 = 0 := Nat.eq_zero_of_le_zero
        (h.trans_eq (Nat.choose_eq_zero_of_lt (by decide)))
      norm_num [extra,h0,Nat.choose]
    · simp only [extra,hb,ite_false,ite_true,one_ne_zero]
      exact_mod_cast Nat.mul_le_mul_left 65 h
  unfold refund
  linarith only [he]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    2.18222507847882789 * H N + refund N - Close76.singleCost N < (D b170 N:ℝ) ∧
    0.8039671056194387 * H N - remaining N < (D b170 N:ℝ) ∧
    0.803013332243658 * H N - activeCost N < (D b170 N:ℝ) := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N h hn he
  change totalErr N ≤ H N / 10^149 at h
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  refine ⟨?_,?_,?_⟩
  · linarith only [hp,hq,h,single_count hn he]
  · linarith only [hp,hq,h,reduced_count hn he]
  · linarith only [hp,hq,h,active_count hn he,B76N16.mixed12 hn he]

#print axioms active_count
#print axioms pair_refund
#print axioms eventual
end Article169.A77N11
