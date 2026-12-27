import Fusion76

/-!
For a survivor with k anchors the payment of each outside divisor may be
recovered with weight k - choose(k,2). The weight is one for k = 1 and 2,
and at most zero for k ≥ 3. Average the pair minorant and the singleton
minorant *before* taking the tangent for the exact payment. This avoids
charging pure triples to the outside rows and retains the anchor gap.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000
open scoped Classical
namespace Article169.A77N04
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p q i : ℕ}
open private Article169.BQ11.product_eq Article169.BQ11.orientation from Route60.Q11
open private Article169.BQ16.hits Article169.BQ16.side_eq from Route60.Q16
open private Article169.Next75A18.limits from Next75A18
open private Article169.B76N04.no_anchor from B76N04
open private Article169.R66A14.ids Article169.R66A14.idx Article169.R66A14.small
  Article169.R66A14.lo Article169.R66A14.avg Article169.R66A14.gap
  Article169.R66A14.wt Article169.R66A14.X Article169.R66A14.ap
  Article169.R66A14.x0 Article169.R66A14.mass Article169.R66A14.range_gap
  Article169.R66A14.A Article169.R66A14.B Article169.R66A14.E1 Article169.R66A14.F1
  Article169.R66A14.pf Article169.R66A14.intercept Article169.R66A14.slope
  Article169.R66A14.floorPay Article169.R66A14.width Article169.R66A14.payment
  Article169.R66A14.pairsAt Article169.R66A14.triplesAt Article169.R66A14.lossAt
  Article169.R66A14.errAt Article169.R66A14.pair_integral Article169.R66A14.comparison
  Article169.R66A14.errors Article169.R66A14.triple_level Article169.R66A14.valid
  Article169.R66A14.hit Article169.R66A14.value from R66A14

def outside (N p : ℕ) := ∑ i ∈ Article169.R66A14.ids, Article169.R66A14.value N p i
def bonus (N p : ℕ) := if countAt N p 0 = 0 then 0 else outside N p
def gain (N : ℕ) := ∑ p ∈ V20.survivors N, bonus N p

section Analysis
open R66A14 Base60

private def c (i : ℕ) := (Article169.R66A14.intercept i + (Article169.R66A14.A i + Article169.R66A14.B i * Article169.R66A14.avg 0)) / 2
private def d (i : ℕ) := (Article169.R66A14.slope i + (Article169.R66A14.E1 i - Article169.R66A14.F1 i * Article169.R66A14.avg 0)) / 2
private def mu (i : ℕ) := (Article169.R66A14.floorPay i + Article169.R66A14.avg i) * (c i + d i * Article169.R66A14.avg i)
private def factor (i : ℕ) := 12.9023389317 * Article169.R66A14.lo 0 * Article169.R66A14.lo i * mu i
private def netRow (N i : ℕ) := ∑ q ∈ J12a.band N i,
  pay N q * (Article169.R66A14.pairsAt N q - Article169.R66A14.triplesAt N q)
private def rowErr (N i : ℕ) := ∑ q ∈ J12a.band N i, (Article169.R66A14.lossAt N q + Article169.R66A14.errAt N q)

private theorem sign (hi : i ∈ Article169.R66A14.ids) :
    0 ≤ (d i : ℝ) ∧ 0 ≤ (mu i : ℝ) ∧
    0 ≤ (c i : ℝ) + (d i : ℝ) * (Article169.R66A14.floorPay i + 2 * (Article169.R66A14.avg i : ℝ)) ∧
    (Article169.R66A14.floorPay i : ℝ) + Article169.R66A14.width i ≤ 0.16 := by
  have ht : ∀ j ∈ Article169.R66A14.ids, 0 ≤ d j ∧ 0 ≤ mu j ∧
      0 ≤ c j + d j * (Article169.R66A14.floorPay j + 2 * Article169.R66A14.avg j) ∧ Article169.R66A14.floorPay j + Article169.R66A14.width j ≤ 0.16 := by
    decide +kernel
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (ht i hi).1
  · exact_mod_cast (ht i hi).2.1
  · exact_mod_cast (ht i hi).2.2.1
  · have h := (Rat.cast_le (K := ℝ)).mpr (ht i hi).2.2.2
    push_cast at h
    norm_num at h ⊢
    exact h

private theorem numeric : 0.0622087562266179 ≤ ∑ i ∈ Article169.R66A14.ids, factor i := by decide +kernel

private theorem affine (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.R66A14.X N * Article169.R66A14.wt N 0 * Z13.a q * ((c i : ℝ) + (d i : ℝ) * Article169.R66A14.gap N i q) ≤
      (Article169.R66A14.pairsAt N q - Article169.R66A14.triplesAt N q) + (Article169.R66A14.lossAt N q + Article169.R66A14.errAt N q) := by
  have h := Article169.R66A14.pair_integral hn he hi hq
  unfold Article169.R66A14.pf at h
  unfold c d
  push_cast
  linarith only [h,Article169.R66A14.comparison hn he hi hq]

private theorem tangent (hn : threshold ≤ N) (hi : i ∈ Article169.R66A14.ids) :
    (Article169.R66A14.lo i : ℝ) * (mu i : ℝ) ≤ ∑ q ∈ J12a.band N i,
      pay N q * ((c i : ℝ) + (d i : ℝ) * Article169.R66A14.gap N i q) * Z13.a q := by
  obtain ⟨_,hl,_,hm⟩ := Article169.R66A14.mass hn (Article169.R66A14.idx hi).2
  obtain ⟨hs,hv,ht,_⟩ := sign hi
  let m := (c i : ℝ) + (d i : ℝ) * (Article169.R66A14.floorPay i + 2 * (Article169.R66A14.avg i : ℝ))
  have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ m from ht)
  have hd : Article169.R66A14.wt N i * (mu i : ℝ) ≤ ∑ q ∈ J12a.band N i,
      ((mu i : ℝ) + m * (Article169.R66A14.gap N i q - Article169.R66A14.avg i)) * Z13.a q := by
    simp only [add_mul,mul_assoc,sub_mul,sum_add_distrib,sum_sub_distrib,← mul_sum]
    unfold Article169.R66A14.wt at *
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right hl hv).trans (hd.trans (sum_le_sum fun q hq ↦ ?_))
  apply mul_le_mul_of_nonneg_right _ (Article169.R66A14.ap hq)
  rw [(Article169.R66A14.payment hi hq).1]
  unfold m mu
  push_cast
  linarith only [mul_nonneg hs (sq_nonneg (Article169.R66A14.gap N i q - (Article169.R66A14.avg i : ℝ)))]

private theorem row (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids) :
    (factor i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - 0.16 * rowErr N i ≤
      netRow N i := by
  have hm := Article169.R66A14.mass hn (by decide : 0 < 8)
  have ha := Article169.R66A14.mass hn (Article169.R66A14.idx hi).2
  have hv := (sign hi).2.1
  have h₀ : 0 ≤ Article169.R66A14.wt N 0 := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (Article169.R66A14.x0 he))
    (tangent hn hi) (mul_nonneg ha.1 hv) (mul_nonneg (Article169.R66A14.x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (0.16 * rowErr N i))) ?_
  · unfold factor
    push_cast
    ring
  rw [sub_le_iff_le_add,netRow,rowErr,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (affine hn he hi hq) (BG01.pay_nonneg N q)
  have h₁ : 0 ≤ Article169.R66A14.lossAt N q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₂ : 0 ≤ Article169.R66A14.errAt N q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk : pay N q ≤ 0.16 := by
    rw [(Article169.R66A14.payment hi hq).1]
    exact (add_le_add le_rfl (Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq).2).trans (sign hi).2.2.2
  unfold Article169.R66A14.X at h
  linarith only [h,mul_le_mul_of_nonneg_right hk (add_nonneg h₁ h₂)]

private theorem covered (k : ℕ) :
    (k:ℝ) - (k.choose 2 : ℝ) ≤ if k = 0 then 0 else 1 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, ite_eq_right (Nat.succ_ne_zero _)]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (k.choose 2)]

private theorem transpose_row (hi : i ∈ Article169.R66A14.ids) (hq : q ∈ J12a.band N i) :
    Article169.R66A14.pairsAt N q - Article169.R66A14.triplesAt N q ≤
      ∑ p ∈ V20.survivors N, if a N p = 0 then 0 else if q ∣ N-p then (1 : ℝ) else 0 := by
  have hp (r : ℕ) (hr : r ∈ J12a.band N 0) : (r,q) ∈ pairs N i := by
    rw [Article169.BQ11.product_eq N (by have := Article169.R66A14.idx hi; omega)]
    exact mem_product.mpr ⟨hr,hq⟩
  have pair : Article169.R66A14.pairsAt N q = ∑ p ∈ V20.survivors N, if q ∣ N-p then (a N p : ℝ) else 0 := by
    rw [Article169.R66A14.pairsAt,sum_congr rfl (fun r hr ↦ BM13.actual_of_pair (hp r hr)),sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases hd : q ∣ N-p <;> simp [hd,a,start]
  have triple (p : ℕ) :
      ((J12a.band N 0).powersetCard 2).filter (fun t ↦ modulus (insert q t) ∣ N-p) =
        if q ∣ N-p then (start N p).powersetCard 2 else ∅ := by
    ext t
    rw [mem_filter]
    have hf (ht : t ∈ (J12a.band N 0).powersetCard 2) :
        modulus (insert q t) ∣ N-p ↔ q ∣ N-p ∧ ∀ r ∈ t, r ∣ N-p := by
      have hall : ∀ r ∈ insert q t, r.Prime := by
        intro r hr
        rcases mem_insert.mp hr with rfl|hr
        · exact (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        exact (F18.mem_late.mp (mem_filter.mp
          (mem_filter.mp ((mem_powersetCard.mp ht).1 hr)).1).1).1
      exact (Q10.forall_dvd_iff_prod_dvd _ _ hall).symm.trans (by simp)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd]
      conv_rhs => rw [mem_powersetCard]
      constructor
      · rintro ⟨ht,h⟩
        exact ⟨fun r hr ↦ mem_filter.mpr ⟨(mem_powersetCard.mp ht).1 hr,
          ((hf ht).mp h).2 r hr⟩,(mem_powersetCard.mp ht).2⟩
      · rintro ⟨hs,hc⟩
        have ht : t ∈ (J12a.band N 0).powersetCard 2 :=
          mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _),hc⟩
        exact ⟨ht,(hf ht).mpr ⟨hd,fun _ hr ↦ (mem_filter.mp (hs hr)).2⟩⟩
    · rw [ite_eq_right hd,iff_false_intro (notMem_empty _),iff_false]
      exact fun h ↦ hd ((hf h.1).mp h.2).1
  have tr : Article169.R66A14.triplesAt N q = ∑ p ∈ V20.survivors N,
      if q ∣ N-p then ((a N p).choose 2 : ℝ) else 0 := by
    simp only [Article169.R66A14.triplesAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_boole,triple]
    split <;> simp [a]
  rw [pair,tr,← sum_sub_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  by_cases hd : q ∣ N-p
  · simpa only [ite_eq_left hd] using covered (a N p)
  · simp [hd]

theorem collect (N : ℕ) : ∑ i ∈ Article169.R66A14.ids, netRow N i ≤ gain N := by
  unfold gain bonus outside
  have split (p : ℕ) :
      (if countAt N p 0 = 0 then 0 else ∑ i ∈ Article169.R66A14.ids, Article169.R66A14.value N p i) =
        ∑ i ∈ Article169.R66A14.ids, if countAt N p 0 = 0 then 0 else Article169.R66A14.value N p i := by
    by_cases h : countAt N p 0 = 0 <;> simp [h]
  simp_rw [split]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i hi ↦ ?_
  refine le_trans (sum_le_sum (s := J12a.band N i) fun q hq ↦
    mul_le_mul_of_nonneg_left (transpose_row hi hq) (BG01.pay_nonneg N q)) ?_
  simp only [mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun p _ ↦ ?_
  change _ ≤ if a N p = 0 then 0 else Article169.R66A14.value N p i
  by_cases ha : a N p = 0 <;> simp [ha,Article169.R66A14.value,Article169.R66A14.hit,sum_filter]
end Analysis

open B76N04 (anchorExtra extra)
theorem payment (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    0.1895 * countAt N p 0 + 0.175 * countAt N p 1 +
      0.16 * countAt N p 2 + outside N p + extra N p ≤ Base57.cost N p := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i with q ∣ N-p, pay N q
  have hrows : (∑ i ∈ range 16, row i) = Base57.cost N p := by
    rw [BG01.cost_eq hn hp]
    simp only [row,J12a.band,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q hq ↦ ?_
    have hlev : Tables.level N q < 16 :=
      (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
        (F18.mem_late.mp (mem_filter.mp hq).1).2.2
    simp [hlev]
  have get (i : ℕ) (hi : i < 16) (c : ℝ) (hc : c ≤ 0.2945 - Range52.edge (i+1)) :
      c * (countAt N p i:ℝ) ≤ row i := by
    rw [countAt,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq ↦ le_trans ?_ (le_max_right _ _)
    have h := (Article169.Next75A18.limits hn hi (mem_filter.mp hq).1).2
    unfold y
    linarith only [hc,h]
  rw [← hrows]
  refine le_trans (b := ∑ i ∈ range 8, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 8 ≤ 16))
      fun _ _ _ ↦ sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _)
  change _ ≤ (∑ i ∈ range 8, row i)
  have hs : outside N p = ∑ i ∈ Ico 3 8, row i := rfl
  rw [hs, ← sum_range_add_sum_Ico row (by decide : 3 ≤ 8)]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  have h0 : 0.1895 * countAt N p 0 + extra N p = row 0 := B76N04.row_exact N p
  have h1 := get 1 (by decide) 0.175 (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h2 := get 2 (by decide) 0.16 (by norm_num [Range52.edge,Tables.edges,List.getD])
  linarith only [h0,h1,h2]

theorem point (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (Clip76.poly (countAt N p 0) (countAt N p 1) (countAt N p 2) : ℝ) / 30000 +
      extra N p + bonus N p ≤ max 0 (-score N p) := by
  have hb := Clip76.cap hp
  have hx := Clip76.check ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
    ⟨countAt N p 2,by omega⟩ (by dsimp; omega)
  have h := (Int.cast_le (R := ℝ)).mpr hx
  dsimp only at h
  rw [Int.cast_max] at h
  push_cast at h
  have hu := payment hn hp

  have ht : 0 ≤ outside N p :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _
  have hm := le_max_left (0:ℝ) (-score N p)
  have hs := le_max_right (0:ℝ) (-score N p)
  unfold score at hs hm ⊢
  unfold bonus
  rcases le_max_iff.mp h with h|h
  · split
    · rename_i hz
      linarith only [h,hm,Article169.B76N04.no_anchor hz]
    · rename_i hne
      have hk : 1 ≤ (countAt N p 0:ℝ) := by exact_mod_cast (show 1 ≤ countAt N p 0 by omega)
      linarith only [h,hs,hu,hk,Nat.cast_nonneg (α := ℝ) (countAt N p 1),
        Nat.cast_nonneg (α := ℝ) (countAt N p 2)]
  · split <;> linarith only [h,hs,hu,ht]

theorem moments (hn : threshold ≤ N) :
    (345 * J12a.bandCount N 0 +
      5340 * (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) +
      5250 * cross N 0 1 + 4800 * cross N 0 2 + 5160 * diag N 1 + 3880 * cross N 1 2 +
      3730 * diag N 2 -
      2130 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3:ℝ)) -
      1750 * BQ14.sideTriples N - 3210 * Base58.triples N -
      1280 * Fine66.tri N 0 1 - 3120 * Fine66.tri N 1 0 - 2940 * Fine66.cube N 1 -
      2670 * Fine66.tri N 2 0 - 830 * Fine66.tri N 2 1) / 30000 +
    anchorExtra N + gain N ≤ Clip76.refund N := by
  have he : J12a.bandCount N 0 = ∑ p ∈ V20.survivors N, ((start N p).card:ℝ) := by
    have h := BM01.start_sum N
    simp only [sum_const,nsmul_eq_mul,← sum_mul] at h
    linarith only [h]
  rw [he]
  simp only [BQ16.diag,BQ16.cross,Base58.triples,Fine66.tri,Fine66.cube,BQ14.sideTriples,
    anchorExtra,gain,Clip76.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have h := point hn hp
  rw [Article169.BQ16.side_eq hp, Article169.BQ16.hits,
    ← BN01.band_card hp (by decide : 0 < 16), ← BN01.band_card hp (by decide : 1 < 16),
    ← BN01.band_card hp (by decide : 2 < 16)]
  unfold Clip76.poly at h
  push_cast at h
  simp only [Base60.a,start,countAt,Nat.add_assoc] at h ⊢
  linarith only [h]


section Error
open Duo55 Kernel53 Scheme53 Ideal53
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.BG17.fits from Route57.G17
open private Article169.Next75A17.mixed_abs_sum from Next75A17
variable {t : Finset ℕ}
local notation "labels" => Article169.R66A14.ids

private def mixed (N i : ℕ) :=
  (Article169.BQ14.rows (J12a.band N i) (J12a.band N 0)).image Article169.BQ14.pack
private def cell (N i : ℕ) := bag N i ∪ mixed N i
private def innerRows (N : ℕ) := duo N ∪ (early N).powersetCard 3
private def up (t : Finset ℕ) := decide (t.card = 3)
private def levy (N : ℕ) (t : Finset ℕ) :=
  |test (up t) N (modulus t) ordinary (BE07.radius N t) (realAP N) -
      price (up t) N (modulus t) ordinary (BE07.radius N t) (T09.X N)|
private def coreFee (N : ℕ) := ∑ t ∈ duo N, BG08.loss N (BE07.radius N) t
private def tailFee (N : ℕ) := ∑ i ∈ labels, rowErr N i

private theorem two (h : t ∈ bag N i) : t.card = 2 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact card_eq_two.mpr ⟨_,_,(mem_filter.mp hx).2,rfl⟩

private theorem three (hi : i ∈ labels) (h : t ∈ mixed N i) : t.card = 3 := by
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  have h := Article169.R66A14.idx hi
  have hn : q ∉ u := fun he ↦ disjoint_left.mp
    (Article169.BQ13.bands_disjoint (by omega : i ≠ 0)) hq ((mem_powersetCard.mp hu).1 he)
  change (insert q u).card = 3
  rw [card_insert_of_notMem hn,(mem_powersetCard.mp hu).2]

private theorem cell_key (h : t ∈ cell N i) :
    (∃ q ∈ t, Tables.level N q = i) ∧ ∀ p ∈ t, Tables.level N p = 0 ∨ Tables.level N p = i := by
  rcases mem_union.mp h with h|h
  · obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hx).1
    refine ⟨⟨q,mem_insert_of_mem (mem_singleton_self _),(mem_filter.mp hq).2⟩,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact Or.inl (mem_filter.mp hp).2
    · exact Or.inr ((mem_singleton.mp hr).symm ▸ (mem_filter.mp hq).2)
  · obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    refine ⟨⟨q,mem_insert_self _ _,(mem_filter.mp hq).2⟩,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact Or.inr (mem_filter.mp hq).2
    exact Or.inl (mem_filter.mp ((mem_powersetCard.mp hu).1 hr)).2

private theorem cell_sum (N : ℕ) (hi : i ∈ labels) :
    (∑ t ∈ cell N i, levy N t) = rowErr N i := by
  have hl := Article169.R66A14.idx hi
  have hd : Disjoint (bag N i) (mixed N i) := disjoint_left.mpr fun _ ha hb ↦ by
    have := two ha
    have := three hi hb
    omega
  have hd' : Disjoint (J12a.band N i) (J12a.band N 0) :=
    Article169.BQ13.bands_disjoint (by omega)
  rw [cell,sum_union hd,rowErr,sum_add_distrib]
  congr 1
  · trans ∑ t ∈ bag N i, BG08.loss N (BE07.radius N) t
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [levy,show up t = false by simp [up,two ht]]
      rfl
    rw [bag,sum_image (fun _ hx _ hy h ↦
      Article169.BQ11.orientation (by omega : 1 ≤ i) hx hy h),
      Article169.BQ11.product_eq N (by omega : 1 ≤ i),sum_product,sum_comm]
    rfl
  · trans ∑ t ∈ mixed N i, BG17.err N t
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [levy,show up t = true by simp [up,three hi ht]]
      rfl
    rw [mixed,sum_image (Article169.BQ14.unique hd'),Article169.BQ14.rows,sum_product]
    rfl

private theorem support (hn : threshold ≤ N) (hi : i ∈ labels) (ht : t ∈ cell N i) :
    0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
    (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hi' := Article169.R66A14.small hi
  rcases mem_union.mp ht with h|h
  · exact ⟨by rw [two h]; decide,⟨[0,i],BM06.eligible hn hi' h⟩, BM15.support hn hi' h⟩
  refine ⟨by rw [three hi h]; decide,?_,?_⟩
  · obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    refine Article169.R66A14.valid hn fun a ha ↦ ?_
    change a ∈ insert q u at ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨(mem_filter.mp hq).1,((mem_filter.mp hq).2.trans_lt hi')⟩
    have h := mem_filter.mp ((mem_powersetCard.mp hu).1 ha)
    exact ⟨h.1,h.2.trans_lt (by decide)⟩
  · obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    obtain ⟨hu',hc⟩ := mem_powersetCard.mp hu
    change u.card = 2 at hc
    obtain ⟨p,r,hpr,rfl⟩ := card_eq_two.mp hc
    exact (Article169.R66A14.triple_level hn hi hq (hu' (mem_insert_self _ _))
      (hu' (mem_insert_of_mem (mem_singleton_self _))) hpr).1

/-- Early and outside rows each pay on a disjoint set of large-prime supports. -/
private theorem joint (hn : threshold ≤ N) (he : Even N) :
    coreFee N + Next75A17.tripleErr N + tailFee N ≤ 1.00000000000001 * R70A12.markedErr N := by
  let U := innerRows N ∪ (labels).biUnion (cell N)
  have hd : Disjoint (innerRows N) ((labels).biUnion (cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (cell_key ht).1
    have hsub : t ⊆ early N := by
      rcases mem_union.mp ha with h|h <;> exact (mem_powersetCard.mp h).1
    exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp (hsub hq)).2)
  have hp : (↑labels : Set ℕ).PairwiseDisjoint (cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (cell_key ha).1
    have h := (cell_key hb).2 q hq
    have hi' := Article169.R66A14.idx hi
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · rcases mem_union.mp h with h|h
      · exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    exact support hn hi hit
  have hb (t : Finset ℕ) (_ : t ∈ U) :
      |T04.beta (up t) N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := Article169.Next75A17.mixed_abs_sum (s := U) (D := BE07.radius N) hn (fun t ht ↦ (info t ht).1)
    (fun t ht ↦ (info t ht).2.1) (fun t ht ↦ (info t ht).2.2) up (by norm_num) hb
  change (∑ t ∈ U, levy N t) ≤ _ at h
  have h23 : Disjoint (duo N) ((early N).powersetCard 3) :=
    disjoint_left.mpr fun t h₂ h₃ ↦ by
      have := (mem_powersetCard.mp h₂).2
      have := (mem_powersetCard.mp h₃).2
      omega
  unfold U at h
  rw [sum_union hd,sum_biUnion hp,innerRows,sum_union h23] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [levy,show up t = false by simp [up,(mem_powersetCard.mp ht).2]]
      rfl
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [levy,show up t = true by simp [up,(mem_powersetCard.mp ht).2]]
      rfl
    · exact sum_congr rfl fun _ hi ↦ (cell_sum N hi).symm
  · unfold R70A12.markedErr
    ring
end Error

theorem gain_rows (hn : threshold ≤ N) (he : Even N) :
    0.0622087562266179 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.16 * tailFee N ≤ gain N := by
  have h := sum_le_sum (s := Article169.R66A14.ids) fun i hi ↦ row hn he hi
  rw [sum_sub_distrib,← sum_mul,← mul_sum] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at ht
  have hc : (0.0622087562266179 : ℝ) ≤ ∑ i ∈ Article169.R66A14.ids, (factor i : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl).trans
    (h.trans (collect N))

private theorem tail_nn (N : ℕ) : 0 ≤ tailFee N :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ add_nonneg
    (sum_nonneg fun _ _ ↦ abs_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem gain_lower (hn : threshold ≤ N) (he : Even N) :
    0.0622087562266179 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.1600000000000016 * R70A12.markedErr N ≤ gain N := by
  have hp : 0 ≤ coreFee N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [gain_rows hn he,joint hn he,hp,ht]

open Next75A17 (tripleErr pureErr)
open private Article169.Next75A17.fee Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.pair01 Article169.Next75A17.pair02 Article169.Next75A17.price00
  Article169.Next75A17.pair11 Article169.Next75A17.pair12 Article169.Next75A17.pair22
  Article169.Next75A17.full Article169.Next75A17.tag Article169.Next75A17.digit from Next75A17
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
open private Article169.Shared76.triples from Shared76
local notation "f" => Article169.Next75A17.fee

private theorem early_pairs (N : ℕ) :
    (5340 * f N 0 + 5250 * f N 1 + 4800 * f N 4 + 5160 * f N 2 +
      3880 * f N 5 + 3730 * f N 8) / 30000 ≤ 0.178 * coreFee N := by
  have hf (k : ℕ) : 0 ≤ Article169.Next75A17.fee N k := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h : (∑ k ∈ ({0,1,4,2,5,8} : Finset ℕ), f N k) ≤ coreFee N := by
    unfold Article169.Next75A17.fee coreFee
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
    intro t ht
    obtain ⟨ht,hk⟩ := mem_filter.mp ht
    rcases mem_union.mp ht with h|h
    · exact h
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp h
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hx).1
    have hl := (mem_Ico.mp hi).1
    change Article169.Next75A17.tag N {p,q} ∈ _ at hk
    rw [Article169.Next75A17.tag,sum_pair (mem_filter.mp hx).2,(mem_filter.mp hp).2,
      (mem_filter.mp hq).2] at hk
    simp [Article169.Next75A17.digit,show i ≠ 2 by omega,show ¬i < 2 by omega] at hk
    omega
  norm_num [sum_insert] at h
  linarith only [h,hf 1,hf 4,hf 2,hf 5,hf 8]

theorem common (hn : threshold ≤ N) (he : Even N) :
    0.242388583239187 * H N + 0.242388583238944 * (H N / Real.log N) -
    0.207467798085295 * R70A12.markedErr N -
    0.107 * Base58.triples N < Clip76.refund N := by
  have ht : 0 ≤ tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hu := (le_max_left _ _).trans (Next75A17.pure_bounds hn he).1
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hg := B76N04.anchor_gap hn he
  change _ < B76N04.anchorExtra N at hg
  have ha := B76N04.anchors hn he
  unfold BE11.base at ha
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      f N 0 ≤ ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) :=
    Article169.Next75A17.price00 hn he
  linarith only [hm,hg,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),moments hn,
    ha,R71A08.base_tight hn he,gain_rows hn he,h00,Article169.Next75A17.base_id N,
    Article169.Next75A17.pair01 hn he,Article169.Next75A17.pair02 hn he,
    Article169.Next75A17.pair11 hn he,Article169.Next75A17.pair12 hn he,
    Article169.Next75A17.pair22 hn he,Article169.Next75A17.full hn he,
    Article169.Side75A17.side_explicit_local hn he,Article169.Side75A17.tri01_local hn he,
    Article169.Side75A17.tri10_local hn he,Article169.Side75A17.cube1_local hn he,
    Article169.Side75A17.tri20_local hn he,Article169.Side75A17.tri21_local hn he,
    early_pairs N,Article169.Shared76.triples N,ht,hu,tail_nn N,joint hn he]

/-- Each single-prime test can only cost its actual Richert weight. -/
theorem marked (hn : threshold ≤ N) (he : Even N) :
    Base57.marked N ≤ 0.15709665055 * (T09.X N * Q11.density (small N ordinary)) +
      0.207467798085294 * R70A12.markedErr N := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hmain := mul_le_mul_of_nonneg_right (BG10.prime_mass hn) hm
  rw [sum_mul] at hmain
  have hexc := R70A12.excess_le (radii := BL18.radius N) hn he
    (fun _ hq ↦ Ux17.width_le hn (BD19.admissible hn _ hq))
  have hconst : (0.2945 - 100/1149:ℝ) * (1 + 2.9 / 10^10001) ≤ 0.207467798085294 := by
    have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2.9)
      (by positivity : (0:ℝ) < 10^16)
      (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001))
    rw [mul_add]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤
       0.2945 - 100/1149))).trans (by norm_num)
  have hpos : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have herr := (mul_le_mul_of_nonneg_left hexc
    (by norm_num : (0:ℝ) ≤ 0.2945 - 100/1149)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hconst hpos))
  refine le_trans ?_ (add_le_add hmain herr)
  rw [Base57.marked,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have hw : pay N q ≤ 0.2945 - 100/1149 := by
    have hr := (I17.late_range hn (mem_filter.mp hq).1).1
    unfold pay y V04.size
    exact max_le (by norm_num) (sub_le_sub le_rfl hr)
  refine (mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq (BL18.radius N))
    (BG01.pay_nonneg _ _)).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
  unfold Charge55.scalar BD19.multiplier
  ring

theorem weighted (hn : threshold ≤ N) (he : Even N) :
    2.874061110025273 * H N + 2.874061110022382 * (H N / Real.log N) -
      2.331099 * totalErr N - (107/178) * Base58.triples N < Clip76.mass N := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hid := Clip76.clean_sum hn
  rw [BG01.transpose hn,← J11a.rough_eq hn] at hid
  change 0.178 * Book52.sift N ordinary - Base57.marked N + Clip76.refund N ≤ _ at hid
  unfold Clip76.mass
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.178)]
  linarith only [common hn he,hid,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),ht,
    R70A12.marked_le N,marked hn he,R70A12.root_complement hn he,R71A08.base_tight hn he]

section Lower
open private Article169.Next75A17.mixed_abs_sum from Next75A17
open Kernel53 Scheme53 Ideal53
open private Article169.Dual69.early from Dual69
open private Article169.BG17.fits from Route57.G17
private theorem tiny (hn : threshold ≤ N) (he : Even N)
    {s : Finset (Finset ℕ)} (hne : ∀ t ∈ s, 0 < t.card)
    (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ))
    (b : Bool) :
    (∑ t ∈ s, |test b N (modulus t) ordinary (BE07.radius N t) (realAP N) -
      price b N (modulus t) ordinary (BE07.radius N t) (T09.X N)|) ≤
      1.00000000000001 * R70A12.markedErr N := by
  have hb (t : Finset ℕ) (_ : t ∈ s) :
      |T04.beta b N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  refine (Article169.Next75A17.mixed_abs_sum (s := s) (D := BE07.radius N) hn hne hs hu
    (fun _ ↦ b) (by norm_num) hb).trans_eq ?_
  unfold R70A12.markedErr
  ring

theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.00749985724539 * (H N + 0.99999999999 * (H N / Real.log N)) -
      1.00000000000001 * R70A12.markedErr N ≤ Base58.triples N := by
  have herr : (∑ t ∈ Triple67.window N, BG08.loss N (BE07.radius N) t) ≤
      1.00000000000001 * R70A12.markedErr N := by
    refine tiny hn he ?_ ?_ (fun _ ht ↦ BG17.support hn (Article169.Dual69.early ht)) false
    · intro t ht
      rw [(mem_powersetCard.mp (Article169.Dual69.early ht)).2]
      decide
    intro t ht
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (Article169.Dual69.early ht)
    exact ⟨l,hl⟩
  rw [Base58.triples,BM17.anchor_eq]
  refine le_trans (sub_le_sub (R71A13.main_with_log_finer hn he) herr) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _
end Lower

theorem joined (hn : threshold ≤ N) (he : Even N) :
    3.498316279643344 * H N + 3.505811561375818 * (H N / Real.log N) -
      34.69718 * totalErr N - Short76.cost N <
        Clip76.mass N + ((Band59.short N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hp,ht,div_nonneg hp.le (Real.log_natCast_nonneg N),
    weighted hn he,Fusion76.before hn he,triples hn he,R70A12.marked_le N]

theorem count (hn : threshold ≤ N) (he : Even N) :
    3.498316279643344 * H N + 3.505811561375818 * (H N / Real.log N) -
      34.69718 * totalErr N - Short76.cost N - Clip76.burden N < (D b170 N:ℝ) := by
  linarith only [joined hn he,Clip76.alone hn]

theorem combined_separate (hn : threshold ≤ N) (he : Even N) :
    5.265185014924241 * H N + 3.505811561375818 * (H N / Real.log N) -
      54.112911 * totalErr N - Short76.combined N < (D b170 N:ℝ) := by
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Short76.combined
  linarith only [joined hn he,Clip76.combine hn,A76N18.short_lower hn he,ht,P13.hpos (above hn)]

#print axioms gain_lower
#print axioms common
#print axioms weighted
#print axioms joined
#print axioms count
#print axioms combined_separate


/-! Couple the full negative part with the unanchored short class.
The same endpoint 0.16 works on labels 1 and 2. Charge the capped
unanchored term already at the polynomial step, before sieving. -/
private def jointPoly (k a b : ℕ) : ℤ :=
  23 * (k:ℤ) + 356 * k.choose 2 - 356 * k.choose 3 + 320 * ((a:ℤ) + b) +
  30 * (k:ℤ) * a - 30 * (a:ℤ) * k.choose 2 +
  24 * a.choose 2 - 24 * (k:ℤ) * a.choose 2 -
  6 * (a:ℤ) * b - 36 * b.choose 2 -
  338 * a.choose 3 - 308 * (b:ℤ) * a.choose 2 - 278 * (a:ℤ) * b.choose 2 -
  248 * b.choose 3

private theorem check : ∀ k a b : Fin 12, k.val + a.val + b.val ≤ 11 →
    jointPoly k.val a.val b.val ≤ max (0:ℤ)
      (379 * (k.val:ℤ) + 350 * a.val + 320 * b.val - 356) +
      (if k.val = 0 ∧ 1 ≤ a.val + b.val ∧ a.val + b.val ≤ 2 then 320 else 0) := by
  decide +kernel

private theorem joint_point (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (jointPoly (countAt N p 0) (countAt N p 1) (countAt N p 2) : ℝ) / 2000 +
      extra N p + bonus N p ≤ max 0 (-score N p) +
      (if Base60.a N p = 0 ∧ 1 ≤ Base60.b N p ∧ Base60.b N p ≤ 2 then 0.16 else 0) := by
  rw [Article169.BQ16.side_eq hp]
  change _ ≤ _ + (if countAt N p 0 = 0 ∧ 1 ≤ countAt N p 1 + countAt N p 2 ∧
    countAt N p 1 + countAt N p 2 ≤ 2 then 0.16 else 0)
  have hb := Clip76.cap hp
  have hx := check ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
    ⟨countAt N p 2,by omega⟩ (by dsimp; omega)
  have h := (Int.cast_le (R := ℝ)).mpr hx
  dsimp only at h
  rw [Int.cast_add,Int.cast_max] at h
  push_cast at h
  have hu := payment hn hp
  have ht : 0 ≤ outside N p :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _
  have hm := le_max_left (0:ℝ) (-score N p)
  have hs := le_max_right (0:ℝ) (-score N p)
  unfold score at hs hm ⊢
  have hmain : max 0 (379 * (countAt N p 0:ℝ) + 350 * countAt N p 1 +
      320 * countAt N p 2 - 356) / 2000 + extra N p + bonus N p ≤
      max 0 (-(0.178 - Base57.cost N p)) := by
    unfold bonus
    rcases le_max_iff.mp (le_refl (max (0:ℝ) (379 * (countAt N p 0:ℝ) +
        350 * countAt N p 1 + 320 * countAt N p 2 - 356))) with hk0|hk0
    · split
      · rename_i hz
        linarith only [hk0,hm,Article169.B76N04.no_anchor hz]
      · rename_i hne
        have hk : 1 ≤ (countAt N p 0:ℝ) := by exact_mod_cast (show 1 ≤ countAt N p 0 by omega)
        linarith only [hk0,hs,hu,hk,Nat.cast_nonneg (α := ℝ) (countAt N p 1),
          Nat.cast_nonneg (α := ℝ) (countAt N p 2)]
    · split <;> linarith only [hk0,hs,hu,ht]
  split_ifs at h ⊢ <;> linarith only [h,hmain]

open private Article169.A76N18.counts from A76N18

theorem joint_moments (hn : threshold ≤ N) :
    0.0115 * J12a.bandCount N 0 +
      0.178 * (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) -
      0.178 * Base58.triples N +
      0.16 * (J12a.bandCount N 1 + J12a.bandCount N 2) +
      0.015 * cross N 0 1 - 0.015 * Fine66.tri N 1 0 +
      0.012 * diag N 1 - 0.012 * Fine66.tri N 0 1 -
      0.003 * cross N 1 2 - 0.018 * diag N 2 -
      0.169 * Fine66.cube N 1 - 0.154 * Fine66.tri N 2 1 - 0.139 * Fine66.tri N 1 2 -
      0.124 * Fine66.cube N 2 + anchorExtra N + gain N ≤
    Clip76.refund N + 0.16 * ((A76N18.narrow N).card:ℝ) := by
  have hnarr : 0.16 * ((A76N18.narrow N).card:ℝ) =
      ∑ p ∈ V20.survivors N,
        if Base60.a N p = 0 ∧ 1 ≤ Base60.b N p ∧ Base60.b N p ≤ 2 then (0.16:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm] <;> rfl
  rw [Article169.A76N18.counts,Article169.A76N18.counts,Article169.A76N18.counts,hnarr]
  simp only [BQ16.diag,BQ16.cross,Base58.triples,Fine66.tri,Fine66.cube,
    anchorExtra,gain,Clip76.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have h := joint_point hn hp
  unfold jointPoly at h
  push_cast at h
  simp only [Base60.a,start,countAt] at h ⊢
  linarith only [h]

open private Article169.R70A16.code Article169.R70A16.loss from R70A16
open private Article169.Side75A17.tri12_local from Side75A17
open private Article169.A76N18.pairCost Article169.A76N18.cross_upper
  Article169.A76N18.diag_upper from A76N18
local notation "loss" => Article169.R70A16.loss
local notation "pc" => Article169.A76N18.pairCost

private theorem joint_loss (N : ℕ) :
    0.015 * loss N (fun k ↦ k = 9) + 0.012 * loss N (fun k ↦ k = 6) +
    0.169 * loss N (fun k ↦ k = 3) + 0.154 * loss N (fun k ↦ k = 2) +
    0.139 * loss N (fun k ↦ k = 1) ≤ 0.178 * tripleErr N := by
  simp only [Article169.R70A16.loss,tripleErr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  have hx : 0 ≤ BG17.err N t := abs_nonneg _
  generalize Article169.R70A16.code N t = k
  split_ifs <;> first | omega | linarith only [hx]

private theorem joint_fee (N : ℕ) :
    0.178 * f N 0 + 0.015 * f N 1 + 0.012 * f N 2 ≤ 0.178 * coreFee N := by
  have hf (k : ℕ) : 0 ≤ Article169.Next75A17.fee N k := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [early_pairs N,hf 1,hf 2,hf 4,hf 5,hf 8]

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    5.14290525797 * H N + 5.14969969166 * (H N / Real.log N) -
      10.168178 * totalErr N - Base58.triples N <
        Clip76.mass N + (80/89) * ((A76N18.narrow N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hg := B76N04.anchor_gap hn he
  change _ < anchorExtra N at hg
  have ha := B76N04.anchors hn he
  have h1 := A76N18.label1 hn he
  have h2 := A76N18.label2 hn he
  have h12 := Article169.A76N18.cross_upper hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide)
  have h22 := Article169.A76N18.diag_upper hn he (by decide : 2 < 3)
  have hs : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hb : (pc 1 2:ℝ) ≤ 0.019287190839019 ∧ (pc 2 2:ℝ)/2 ≤ 0.009388153725360 := by
    have hc : pc 1 2 ≤ (0.019287190839019:ℚ) ∧ pc 2 2 / 2 ≤ 0.009388153725360 := by decide +kernel
    have hc1 := (Rat.cast_le (K := ℝ)).mpr hc.1
    have hc2 := (Rat.cast_le (K := ℝ)).mpr hc.2
    push_cast at hc1 hc2
    norm_num at hc1 hc2 ⊢
    exact ⟨hc1,hc2⟩
  have hl := mul_le_mul_of_nonneg_right hb.1 hs
  have hd := mul_le_mul_of_nonneg_right hb.2 hs
  unfold BE11.base at ha h1 h2 h12 h22 hl hd
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      f N 0 ≤ ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) :=
    Article169.Next75A17.price00 hn he
  have hc : Fine66.cube N 2 ≤ 0.0097533 * H N + 3 * totalErr N := BP12.pure hn he
  have hid := Clip76.clean_sum hn
  rw [BG01.transpose hn,← J11a.rough_eq hn] at hid
  change 0.178 * Book52.sift N ordinary - Base57.marked N + Clip76.refund N ≤ _ at hid
  unfold Clip76.mass
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by norm_num : (0:ℝ) < 0.178)]
  linarith only [joint_moments hn,hp,ht,hm,hg,ha,h1,h2,h12,h22,hl,hd,h00,hc,hid,
    div_nonneg hp.le (Real.log_natCast_nonneg N),R70A12.marked_le N,marked hn he,
    R70A12.root_complement hn he,R71A08.base_tight hn he,gain_rows hn he,
    Article169.Next75A17.base_id N,Article169.Next75A17.pair01 hn he,
    Article169.Next75A17.pair11 hn he,Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.tri01_local hn he,Article169.Side75A17.cube1_local hn he,
    Article169.Side75A17.tri21_local hn he,Article169.Side75A17.tri12_local hn he,
    joint_fee N,joint_loss N,tail_nn N,joint hn he]

section Last
open A76N18
private theorem cover (hn : threshold ≤ N) :
    ((narrow N).card:ℝ) ≤ (A76N18.short N).card + ((long N).card:ℝ) + 2 * (H N / 10^150) := by
  have hs : narrow N ⊆ A76N18.clean N ∪ (V20.survivors N \ Base57.clean N) := by
    intro p hp
    by_cases hc : p ∈ Base57.clean N
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,hc⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hp).1,hc⟩)
  have h : (narrow N).card ≤ (A76N18.clean N).card + (V20.survivors N \ Base57.clean N).card :=
    (card_le_card hs).trans (card_union_le _ _)
  have hu : (A76N18.clean N).card ≤ (short N).card + (long N).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro p hp
    rcases lt_or_ge (N-p).primeFactorsList.length 3 with hi|hi
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hi⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,hi⟩)
  have hv : ((narrow N).card:ℝ) ≤ (short N).card + ((long N).card:ℝ) +
      ((V20.survivors N \ Base57.clean N).card:ℝ) := by exact_mod_cast (show
        (narrow N).card ≤ (short N).card + (long N).card +
          (V20.survivors N \ Base57.clean N).card by omega)
  linarith only [hv,BN09.exceptional_card hn]
end Last

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.76416891149 * H N + 5.7784586269 * (H N / Real.log N) -
      42.135382 * totalErr N - Short76.combined N < (D b170 N:ℝ) := by
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  unfold Short76.combined
  linarith only [pooled hn he,cover hn,Clip76.combine hn,ht,hp,Fusion76.before hn he,
    div_nonneg hp.le (Real.log_natCast_nonneg N),triples hn he,R70A12.marked_le N]

#print axioms joint_moments
#print axioms pooled
#print axioms combined
end Article169.A77N04
