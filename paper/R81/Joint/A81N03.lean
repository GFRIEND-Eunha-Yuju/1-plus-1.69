import Close80
import A80N03

/-! Simultaneous pricing of retained low keys and isolated rows.
For a single anchor the cut moves down to 0.1345. For multiple anchors
the five-band rebate is used on exactly the same row as the debit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A81N03
open Finset Sift Charge55 Anchor57 Base59 R70A01 Panel74
open A79N01 (keys retained marked)
open A79N03 (unoccupied)
open A80N03 (earlyKeys lowRow losses smallBase highBase)
open private Article169.A79N01.factors Article169.A79N01.divisor
  Article169.A79N01.cofactor Article169.A79N01.misses from A79N01
open private Article169.Refund74.pair from Refund74
open private Article169.A80N03.key_panel Article169.A80N03.unclaimed Article169.A80N03.all_sides
  Article169.A80N03.early_key Article169.A80N03.inner_eq Article169.A80N03.raw_paid from A80N03
open private Article169.A79N03.residue_cap from A79N03
open private Article169.B76N16.sides Article169.B76N16.bounds Article169.B76N16.js
  Article169.B76N16.sizes Article169.B76N16.Y from B76N16
open private Article169.A76N16.sides Article169.A76N16.hit from A76N16
open private Article169.Side75A18.pair from Side75A18
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.R66A13.both_single Article169.R66A13.both_pos from R66A13
local notation "sides" => Article169.B76N16.sides
variable {N p r q i : ℕ} {x : ℕ × ℕ}

def upper (N : ℕ) := (keys N).filter fun x => 0.1345 ≤ V04.size N x.2
private def upperHits (N p : ℕ) := (upper N).filter fun x => modulus {x.1,x.2} ∣ N-p
private def upperFour (N : ℕ) :=
  ∑ x ∈ upper N, R70A04.price N x * ((marked N 4 x).card:ℝ)

/- Extend the rank-four argument of A80N03.joint_row to all sides
outside the first two labels. The only excluded key needed is in off. -/
private theorem wide_row (hp : p ∈ active N 4) :
    (∑ x ∈ upperHits N p, R70A04.price N x) ≤ R70A04.surplus N p +
      (if p ∈ unoccupied N then (1:ℝ) else 0) + lowRow N p := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have ha (x : ℕ × ℕ) (hx : x ∈ upperHits N p) : x.1 = r ∧ x.2 ∈ rest N p := by
    obtain ⟨hk,hd⟩ := mem_filter.mp hx
    have h := (mem_filter.mp hk).1
    have hm : x.1 ∈ start N p := mem_filter.mpr
      ⟨(Article169.A79N01.factors h).1,dvd_trans (dvd_mul_right _ _)
        (Article169.A79N01.divisor h hd)⟩
    rw [hr,mem_singleton] at hm
    exact ⟨hm,(Article169.A79N01.cofactor h hp hd).1⟩
  have hf : Set.InjOn Prod.snd (↑(upperHits N p) : Set (ℕ × ℕ)) :=
    fun x hx y hy he => Prod.ext ((ha x hx).1.trans (ha y hy).1.symm) he
  let S := (upperHits N p).image Prod.snd
  have hs : S ⊆ rest N p := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact (ha _ hx).2
  have he : (∑ x ∈ upperHits N p, R70A04.price N x) =
      ∑ q ∈ S, R70A04.price N (r,q) := by
    unfold S
    rw [sum_image hf]
    refine sum_congr rfl fun x hx => ?_
    rw [← (ha x hx).1]
  have h0 (q : ℕ) : 0 ≤ R70A04.price N (r,q) :=
    div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
      (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
  obtain ⟨h1,h2⟩ := BM19.start_size (show r ∈ start N p by simp [hr])
  unfold ordinary at h1
  have hd : 0 < 0.178 + V04.size N r := by linarith only [h1]
  have ht := Article169.A80N03.all_sides hp hr
  rw [he]
  by_cases hb : Base60.b N p = 0
  · rw [ite_eq_left (Article169.A80N03.unclaimed hp hb)]
    have hu := sum_le_sum_of_subset_of_nonneg hs (f:=fun q => R70A04.price N (r,q))
      (fun q _ _ => h0 q)
    have hnn := div_nonneg (sum_nonneg (s := rest N p)
      (fun q _ => BG01.pay_nonneg N q)) hd.le
    have hnn' : 0 ≤ lowRow N p := sum_nonneg fun _ _ => ite_nonneg (le_max_left _ _) le_rfl
    linarith only [ht,hu,hnn,hnn']
  rw [BQ01.card hv] at hb
  obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero hb)
  have hm := BQ03.off_subset_rest hv hq
  have lo := BQ03.off_size hq
  have hnq : q ∉ S := by
    intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    linarith only [(mem_filter.mp (mem_filter.mp hx).1).2,lo]
  have hu := sum_le_sum_of_subset_of_nonneg (insert_subset hm hs)
    (f:=fun q => R70A04.price N (r,q)) (fun q _ _ => h0 q)
  rw [sum_insert hnq] at hu
  have hq' := div_le_div_of_nonneg_right (single_le_sum
    (f:=Base57.pay N) (fun s _ => BG01.pay_nonneg N s) hm) hd.le
  have hrr : r ∈ start N p := by simp [hr]
  obtain ⟨hk,hdiv,_⟩ := Article169.Refund74.pair hv hrr hq
  have hx : (r,q) ∈ earlyKeys N := mem_filter.mpr ⟨Article169.A80N03.key_panel hk,lo⟩
  have hlo : residue N (r,q) ≤ lowRow N p := by
    have h := single_le_sum (s:=earlyKeys N)
      (f:=fun x => if modulus {x.1,x.2} ∣ N-p then Panel74.residue N x else 0)
      (fun _ _ => ite_nonneg (le_max_left _ _) le_rfl) hx
    rw [ite_eq_left hdiv] at h
    exact h
  have hid : R70A01.fee N (r,q) + Base57.pay N q/(0.178+V04.size N r) = 1 := by
    unfold R70A01.fee BN11.price
    dsimp only
    rw [← add_div,sub_add_cancel,div_self hd.ne']
  have hcredit : R70A01.fee N (r,q) - R70A04.price N (r,q) ≤ lowRow N p :=
    (le_max_right _ _).trans hlo
  split <;> linarith only [hu,hq',ht,hcredit,hid]
private theorem upper_four (N : ℕ) :
    upperFour N ≤ Panel74.surplus N + ((unoccupied N).card:ℝ) + losses N (earlyKeys N) := by
  have h := sum_le_sum (s := active N 4) fun _ hp =>
    wide_row hp
  simp only [upperHits,sum_filter,sum_add_distrib] at h
  rw [sum_comm] at h
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add (add_le_add le_rfl ?_) ?_))
  · unfold upperFour
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card fun _ hp => (mem_filter.mp hp).2)
  · unfold lowRow losses
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Article169.A79N01.misses (Article169.A80N03.early_key hx)) (le_max_left _ _)

private def atRows (N : ℕ) (S : Finset ℕ) (x : ℕ × ℕ) :=
  S.filter fun p => modulus {x.1,x.2} ∣ N-p
private def charge (N : ℕ) (S : Finset ℕ) (T : Finset (ℕ × ℕ)) :=
  ∑ x ∈ T, R70A04.price N x * ((atRows N S x).card:ℝ)
private def many (N : ℕ) := Base57.clean N \ single N
private def low (N : ℕ) := (keys N).filter fun x => V04.size N x.2 < 0.16675
private def firstTwo (N : ℕ) := (keys N).filter fun x => V04.size N x.2 < 0.1345

private theorem upper_price (hn : threshold ≤ N) :
    charge N (R66A13.both N) (upper N) + Next75A18.tailFrom N 0.1345 ≤
      ((B76N11.isolated N).card:ℝ) + Panel74.surplus N + losses N (earlyKeys N) := by
  have hs : upper N ⊆ B76N11.window N := fun _ hx =>
    mem_filter.mpr ⟨Article169.A80N03.key_panel (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have h := sum_le_sum_of_subset_of_nonneg hs
    (f:=fun x => (1-Panel74.residue N x) * BP03.orderedActual N x) (by
      intro x hx _
      apply mul_nonneg _ (Nat.cast_nonneg _)
      have hn' : 0 ≤ R70A04.price N x := div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
        (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
      linarith only [Article169.A79N03.residue_cap (mem_filter.mp hx).1,hn'])
  have hm : charge N (R66A13.both N) (upper N) ≤ A79N03.discount N + upperFour N := by
    refine le_trans ?_ (add_le_add h le_rfl)
    rw [upperFour,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have hk := (mem_filter.mp hx).1
    have ht : atRows N (R66A13.both N) x ⊆ BP03.orderedHits N x ∪ marked N 4 x := by
      intro p hp
      obtain ⟨hh,hd⟩ := mem_filter.mp hp
      rcases mem_union.mp hh with h3|h4
      · exact mem_union_left _ (A79N01.three_ordered hn hk h3 hd)
      exact mem_union_right _ (mem_filter.mpr ⟨h4,hd⟩)
    have hc := (card_le_card ht).trans (card_union_le _ _)
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hc) (mem_filter.mp hk).2.le) ?_
    rw [Nat.cast_add,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (by linarith only [Article169.A79N03.residue_cap (mem_filter.mp (hs hx)).1])
      (Nat.cast_nonneg _)) le_rfl
  linarith only [hm,upper_four N,A79N03.distribution N]

private theorem tag (hn : threshold ≤ N) (hx : x ∈ keys N)
    (hd : modulus {x.1,x.2} ∣ N-p) (hu : V04.size N x.2 < 0.16675) :
    x ∈ start N p ×ˢ sides N p ∧
      (V04.size N x.2 < 0.1345 → x.2 ∈ Base60.off N p) := by
  have hm := Article169.A79N01.divisor hx hd
  have hr : x.1 ∈ start N p :=
    mem_filter.mpr ⟨(Article169.A79N01.factors hx).1,dvd_trans (dvd_mul_right _ _) hm⟩
  have hq := dvd_trans (dvd_mul_left _ _) hm
  have hl := (V04.mem_band.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).2).2.2.1
  unfold shifted at hl
  have lab (i : ℕ) (hi : i < 16) (ha : Range52.edge i ≤ V04.size N x.2)
      (hb : V04.size N x.2 < Range52.edge (i+1)) : x.2 ∈ J12a.band N i :=
    (mem_product.mp (mem_filter.mp (Article169.Side75A18.pair hn
      (Article169.A80N03.key_panel hx) hi ha hb)).1).2
  have hoff (ha : V04.size N x.2 < 0.1345) : x.2 ∈ Base60.off N p := by
    refine mem_filter.mpr ⟨?_,hq⟩
    rw [Article169.BQ01.other_eq]
    by_cases h : V04.size N x.2 < 0.1195
    · refine mem_union_left _ (lab 1 (by decide) ?_ ?_) <;>
        norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
    refine mem_union_right _ (lab 2 (by decide) ?_ ?_) <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  refine ⟨mem_product.mpr ⟨hr,?_⟩,hoff⟩
  unfold Article169.B76N16.sides Article169.A76N16.sides Article169.A76N16.hit
  by_cases h : V04.size N x.2 < 0.1345
  · exact mem_union_left _ (mem_union_left _ (hoff h))
  by_cases h3 : V04.size N x.2 < 0.14275
  · refine mem_union_left _ (mem_union_right _ (mem_union_left _
      (mem_filter.mpr ⟨lab 3 (by decide) ?_ ?_,hq⟩))) <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  by_cases h4 : V04.size N x.2 < 0.15175
  · refine mem_union_left _ (mem_union_right _ (mem_union_right _
      (mem_filter.mpr ⟨lab 4 (by decide) ?_ ?_,hq⟩))) <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  refine mem_union_right _ (mem_filter.mpr ⟨lab 5 (by decide) ?_ ?_,hq⟩) <;>
    norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith

private theorem price_cap (hx : x ∈ keys N) :
    R70A04.price N x ≤ 0.370396 := by
  have h := (BM19.band_size (Article169.A79N01.factors hx).1).1
  unfold ordinary at h
  unfold R70A04.price R70A04.share
  apply (div_le_iff₀ (by linarith : 0 < 0.178 + V04.size N x.1)).mpr
  exact max_le (by linarith) (by linarith only [h,show 0 ≤ R66A12.high N x.2 from le_max_left _ _])

#print axioms upper_price

private theorem pack (S : Finset ℕ) (T : Finset (ℕ × ℕ)) (Q : ℕ → Finset ℕ)
    (hT : T ⊆ keys N) (hs : ∀ p ∈ S, ∀ x ∈ T, modulus {x.1,x.2} ∣ N-p →
      x ∈ start N p ×ˢ Q p) :
    charge N S T ≤ 0.370396 * ∑ p ∈ S, ((start N p).card:ℝ) * (Q p).card := by
  have he : charge N S T = ∑ p ∈ S, ∑ x ∈ T with modulus {x.1,x.2} ∣ N-p,
      R70A04.price N x := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [he,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hsub : (T.filter fun x => modulus {x.1,x.2} ∣ N-p) ⊆ start N p ×ˢ Q p :=
    fun x hx => hs p hp x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  refine (sum_le_sum fun x hx => price_cap (hT (mem_filter.mp hx).1)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm,← Nat.cast_mul,← card_product]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) (by norm_num)

def incidence (N : ℕ) :=
  ∑ p ∈ Base57.clean N \ single N, ((start N p).card:ℝ) * (sides N p).card

private theorem small_charge (hn : threshold ≤ N) :
    charge N (R66A13.both N) (firstTwo N) + charge N (many N) (low N) ≤
      0.370396 * (Side75A15.activeHits N + incidence N) := by
  rw [mul_add]
  refine add_le_add ?_ (pack _ _ (sides N) (filter_subset _ _) (fun p _ x hx hd =>
    (tag hn (mem_filter.mp hx).1 hd (mem_filter.mp hx).2).1))
  refine (pack _ _ (Base60.off N) (filter_subset _ _) ?_).trans_eq ?_
  · intro p _ x hx hd
    have h := (mem_filter.mp hx).2
    obtain ⟨ha,hb⟩ := tag hn (mem_filter.mp hx).1 hd (by linarith only [h])
    exact mem_product.mpr ⟨(mem_product.mp ha).1,hb h⟩
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have hs := Article169.R66A13.both_single N hp
  rw [(mem_filter.mp hs).2,Nat.cast_one,one_mul,BQ01.card (mem_inter.mp (mem_filter.mp hs).1).1]

private theorem retained_split (N : ℕ) :
    smallBase N + highBase N ≤ charge N (R66A13.both N) (upper N) +
      (charge N (R66A13.both N) (firstTwo N) + charge N (many N) (low N)) := by
  unfold smallBase highBase A80N03.high charge upper firstTwo low
  simp only [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have h0 := (mem_filter.mp hx).2.le
  by_cases hl : V04.size N x.2 < 0.16675
  · have hs : retained N x ⊆ atRows N (R66A13.both N) x ∪ atRows N (many N) x := by
      intro p hp
      obtain ⟨_,hd,h⟩ := mem_filter.mp hp
      exact h.elim (fun a => mem_union_left _ (mem_filter.mpr ⟨a,hd⟩))
        (fun a => mem_union_right _ (mem_filter.mpr ⟨a.1,hd⟩))
    have ht := mul_le_mul_of_nonneg_left
      (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))) h0
    rw [Nat.cast_add,mul_add] at ht
    by_cases he : V04.size N x.2 < 0.1345
    · simpa only [ite_eq_left hl,ite_eq_right hl.not_ge,ite_eq_left he,ite_eq_right he.not_ge,add_zero,zero_add] using ht
    simpa only [ite_eq_left hl,ite_eq_right hl.not_ge,ite_eq_right he,ite_eq_left (not_lt.mp he),add_zero,zero_add] using ht
  have hs : retained N x ⊆ atRows N (R66A13.both N) x := by
    intro p hp
    obtain ⟨_,hd,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h.resolve_right (fun a => hl a.2),hd⟩
  have he : 0.1345 ≤ V04.size N x.2 := by linarith only [hl]
  simp only [ite_eq_right hl,ite_eq_left (not_lt.mp hl),ite_eq_left he,ite_eq_right he.not_gt,zero_add,add_zero]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) h0

/-- Only early active hits and multiple-anchor incidences are charged.
The active sides from 0.1345 to 0.16675 cost nothing further. -/
theorem pack_all (hn : threshold ≤ N) :
    smallBase N + highBase N + Next75A18.tailFrom N 0.1345 ≤
      ((B76N11.isolated N).card:ℝ) + Panel74.surplus N + losses N (earlyKeys N) +
      0.370396 * (Side75A15.activeHits N + incidence N) := by
  linarith only [retained_split N,small_charge hn,upper_price hn]

#print axioms pack_all

/- Six late sides and three anchors would already exceed the full product.
Use this before relaxing the incidence at k = 3. -/
private theorem triple_limit (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : (start N p).card = 3) :
    (sides N p).card ≤ 5 + Base60.b N p := by
  let T := sides N p \ Base60.off N p
  have hsize (q : ℕ) (hq : q ∈ T) : 0.1345 ≤ V04.size N q := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hq
    have hlev : 3 ≤ Tables.level N q := by
      unfold Article169.B76N16.sides Article169.A76N16.sides Article169.A76N16.hit at h
      rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h
        · exact (h' h).elim
        rcases mem_union.mp h with h|h <;>
          have h0 := (mem_filter.mp (mem_filter.mp h).1).2 <;> omega
      have h0 := (mem_filter.mp (mem_filter.mp h).1).2
      omega
    have hg := (V18.le_level_iff (N:=N) (q:=q) (j:=3) (by decide) (by decide)).mp hlev
    change ((269/2000:ℚ):ℝ) ≤ V04.size N q at hg
    norm_num at hg
    linarith only [hg]
  have ha := sum_le_sum (s:=start N p) fun r hr => (BM19.start_size hr).1
  have hb := (sum_le_sum hsize).trans (sum_le_sum_of_subset_of_nonneg
    (show T ⊆ sides N p from sdiff_subset) fun q _ _ =>
      div_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg N))
  have ht := Article169.B76N16.sizes hn hp
  unfold Article169.B76N16.Y at ht
  simp only [sum_const,nsmul_eq_mul,ordinary,hk,Nat.cast_ofNat] at ha hb
  have h5 : T.card < 6 := by
    by_contra! h6
    have h : (6:ℝ) ≤ T.card := by exact_mod_cast h6
    linarith only [ha,hb,ht,h]
  rw [BQ01.card hp]
  have hu := card_le_card (show sides N p ⊆ T ∪ Base60.off N p from
    fun q hq => by
      by_cases h : q ∈ Base60.off N p
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hq,h⟩))
  have hc := hu.trans (card_union_le _ _)
  omega

/-- The coefficient on the mixed moment accounts for the entire early
active row. At two anchors the unused part of 1.06 per side also pays
part of that moment. -/
private theorem multi {k b j v : ℕ} (hk : 2 ≤ k) (h : 100*k + 120*j ≤ 1148)
    (hb : b ≤ j) (h3 : k = 3 → j ≤ 5 + b) :
    2*(k.choose 2:ℝ) + 0.629604*(k:ℝ)*b + 0.370396*k*j ≤
      (k:ℝ) + 4.58094*(k.choose 3:ℝ) + 0.94*(k.choose 2:ℝ)*b +
      A78N16.refund k j v := by
  have hl : k ≤ 11 := by omega
  have h0 := Nat.cast_nonneg (α:=ℝ) b
  have hv := Nat.cast_nonneg (α:=ℝ) v
  have hu : (b:ℝ) ≤ j := by exact_mod_cast hb
  have hj : (j:ℝ) ≤ 7 := by exact_mod_cast (show j ≤ 7 by omega)
  have ht : k = 3 → (j:ℝ) ≤ 5 + b := fun h => by exact_mod_cast h3 h
  have h4 : k = 4 → (j:ℝ) ≤ 6 := fun e => by exact_mod_cast (show j ≤ 6 by omega)
  interval_cases k <;> norm_num [A78N16.refund,Nat.choose] <;>
    (first | linarith only [h0,hu,hv,hj] | linarith only [h0,ht rfl] | linarith only [h0,hv,h4 rfl])

private theorem moment_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    let k := (start N p).card
    let j := (sides N p).card
    let b := Base60.b N p
    2*(k.choose 2:ℝ) + 0.629604*((k:ℝ)*b) +
      (if k = 1 ∧ b = 0 then (1:ℝ) else 0) +
      0.370396*(if p ∈ R66A13.both N then (b:ℝ) else 0) +
      0.370396*(if p ∈ many N then ((k:ℝ)*j) else 0) ≤
      (k:ℝ) + 4.58094*(k.choose 3:ℝ) + 0.94*((k.choose 2:ℝ)*b) +
      0.252691*((k:ℝ)*(b.choose 2:ℝ)) +
      (if p ∈ many N then A78N16.refund k j (BQ16.countAt N p 1) else 0) +
      0.13074*(if p ∈ Side75A15.collisions N then (1:ℝ) else 0) +
      3*(if p ∉ Base57.clean N then (1:ℝ) else 0) := by
  intro k j b
  have h := (Article169.B76N16.bounds hn hp).1
  change 100*k + 120*j ≤ 1148 at h
  have hb : b ≤ j := by unfold j; rw [Article169.B76N16.js hp]; unfold b; omega
  have h1 : p ∈ R66A13.both N → k = 1 :=
    fun ha => (mem_filter.mp (Article169.R66A13.both_single N ha)).2
  have hm : p ∈ many N ↔ p ∈ Base57.clean N ∧ k ≠ 1 := by
    simp only [many,single,mem_sdiff,mem_filter,k]; tauto
  have hc : p ∈ Side75A15.collisions N ↔ p ∈ Base57.clean N ∧ k = 1 ∧ 2 ≤ b := by
    simp only [Side75A15.collisions,single,mem_filter,k,b,and_assoc]
  have h0 := Nat.cast_nonneg (α:=ℝ) b
  have h2 := Nat.cast_nonneg (α:=ℝ) (b.choose 2)
  by_cases hs : k = 1
  · have hb8 : b ≤ 8 := by omega
    by_cases ha : p ∈ R66A13.both N
    · have ht : b ≤ 1 := Side75A15.positive_at_most_one hn (Article169.R66A13.both_pos N ha)
      have hl := (mem_filter.mp (Article169.R66A13.both_single N ha)).1
      interval_cases b <;> norm_num [hm,hc,ha,hl,hs,Nat.choose] at *
    by_cases hh : p ∈ Base57.clean N <;>
      interval_cases b <;> norm_num [hm,hc,ha,hh,hs,Nat.choose] at *
  have ha : p ∉ R66A13.both N := fun he => hs (h1 he)
  simp only [hm,hc,ne_eq,hs,ha,not_false_eq_true,and_true,false_and,and_false,ite_false]
  by_cases hz : k = 0
  · by_cases hh : p ∈ Base57.clean N <;> norm_num [hz,hh,A78N16.refund,Nat.choose]
  have hk : 2 ≤ k := by omega
  by_cases hh : p ∈ Base57.clean N
  · simp only [hh,ite_true,not_true_eq_false,ite_false]
    have hr := multi (v:=BQ16.countAt N p 1) hk h hb (fun e => triple_limit hn hp e)
    linarith only [hr,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) h2]
  simp only [hh,ite_false,not_false_eq_true,ite_true]
  have hu : k ≤ 11 := by omega
  have he : (b:ℝ) ≤ 7 := by exact_mod_cast (show b ≤ 7 by omega)
  interval_cases k <;> norm_num [Nat.choose] <;> linarith only [h0,h2,he]

#print axioms moment_row

private theorem on_domain {S T : Finset ℕ} (h : T ⊆ S) (f : ℕ → ℝ) :
    (∑ p ∈ S, if p ∈ T then f p else 0) = ∑ p ∈ T, f p := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]

/-- The signed incidence estimate on the actual support, with no sieve
inputs beyond the cut and the exceptional cardinality. -/
theorem moments (hn : threshold ≤ N) :
    2 * BQ16.diag N 0 + 0.629604 * Base60.mixed N + ((B76N11.isolated N).card:ℝ) +
      0.370396 * (Side75A15.activeHits N + incidence N) ≤
      J12a.bandCount N 0 + 4.58094 * Base58.triples N + 0.94 * Base60.missed N +
      0.252691 * BQ14.sideTriples N + A78N16.rebate N +
      0.13074 * ((Side75A15.collisions N).card:ℝ) + 6 * (H N / 10^150) := by
  have hs : single N ⊆ V20.survivors N := (filter_subset _ _).trans inter_subset_left
  have ha := (Article169.R66A13.both_single N).trans hs
  have hm : many N ⊆ V20.survivors N := sdiff_subset.trans inter_subset_left
  have hc : Side75A15.collisions N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  have h := sum_le_sum (s:=V20.survivors N) fun _ hp => moment_row hn hp
  simp only [sum_add_distrib,← mul_sum] at h
  rw [on_domain ha,on_domain hm,on_domain hm,on_domain hc,sum_const,nsmul_eq_mul,mul_one] at h
  have hbad : (∑ p ∈ V20.survivors N, if p ∉ Base57.clean N then (1:ℝ) else 0) ≤
      2 * (H N / 10^150) := by
    rw [sum_boole,filter_notMem_eq_sdiff]
    exact BN09.exceptional_card hn
  rw [← BM13.count,B76N11.isolated,← sum_boole]
  unfold Side75A15.activeHits incidence Base60.mixed Base60.missed BQ14.sideTriples
    Base60.a Base58.triples A78N16.rebate
  unfold many at h
  rw [show BQ16.diag N 0 = (∑ p ∈ V20.survivors N, ((start N p).card.choose 2 : ℝ)) by rfl]
  linarith only [h,hbad]

#print axioms moments

section Sieve
open private Article169.Next75A17.fee Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02 from A77N17
open private Article169.A79N03.first Article169.A79N03.mixed_upper from A79N03
open private Article169.R70A16.loss from R70A16
open private Article169.Side75A17.side_explicit_local from Side75A17

private theorem pair_error (N : ℕ) :
    2 * Article169.Next75A17.fee N 0 + 0.629604 * Article169.Next75A17.fee N 1 +
      0.629604 * Article169.Next75A17.fee N 4 ≤ 2 * Next75A17.pairErr N := by
  simp only [Article169.Next75A17.fee,Next75A17.pairErr,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h : 0 ≤ BG08.loss N (BE07.radius N) t := abs_nonneg _
  split_ifs <;> first | omega | linarith only [h]

private theorem triple_error (N : ℕ) :
    1.58094 * Next75A17.pureErr N +
      0.94 * Article169.R70A16.loss N (fun k => 8 ≤ k ∧ k ≤ 9) +
      0.252691 * Article169.R70A16.loss N (fun k => 4 ≤ k ∧ k ≤ 6) ≤
        1.58094 * Next75A17.tripleErr N := by
  simp only [Next75A17.pureErr,Article169.R70A16.loss,Next75A17.tripleErr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h : 0 ≤ BG17.err N t := abs_nonneg _
  split_ifs <;> first | omega | linarith only [h]

def momentError (N : ℕ) :=
  B76N17.singleErr N + 2 * Next75A17.pairErr N + 1.58094 * Next75A17.tripleErr N

theorem price_moments (hn : threshold ≤ N) (he : Even N) :
    ((B76N11.isolated N).card:ℝ) + 0.370396*(Side75A15.activeHits N + incidence N) +
      4 * A78N17.plus00 N + 0.60773133244744 * (H N / Real.log N) ≤
    1.82533732923196 * H N + 3 * Base58.triples N + A78N16.rebate N +
      0.13074 * ((Side75A15.collisions N).card:ℝ) + momentError N := by
  have h := moments hn
  rw [BQ16.mixed_eq] at h
  have hp := P13.hpos (above hn)
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  unfold momentError
  linarith only [Article169.Next75A17.base_id N,h,Article169.A79N03.first hn he,hp,
    A78N17.price00 hn he,Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,ht,
    pair_error N,triple_error N,R71A08.base_tight hn he,Article169.A79N03.mixed_upper hn he,
    Article169.Side75A17.side_explicit_local hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

end Sieve
#print axioms price_moments

open private Article169.A80N03.sets Article169.A80N03.second_actual from A80N03
open private Article169.Next75A01.split from Next75A01

theorem bill_split (N : ℕ) :
    R66A12.bill N (R70A04.price N) = smallBase N + highBase N + A79N01.gain N +
      (589/1698) * Side75A15.unusedHits N := by
  have h : R66A12.bill N (R70A04.price N) =
      A80N03.innerBase N + A77N08.outside N 0.22808 := by
    rw [A80N03.innerBase,← Article169.A80N03.sets,sum_sdiff_eq_sub (A79N01.outer_sub N)]
    change _ = _ - _ + (∑ x ∈ A79N01.outer N, R70A04.price N x * Anchor57.actual N x)
    rw [sub_add_cancel]
    rfl
  linarith only [h,A79N01.outside_exact N,A80N03.base_identity N,A79N01.gain_split N]

private theorem first_two_price (hn : threshold ≤ N) (he : Even N) :
    Panel74.tail N + losses N (earlyKeys N) ≤ Next75A18.tailFrom N 0.1345 +
      losses N (A80N03.before N) + 0.01115204 * H N +
      (104/849) * 1.00000000000001 * A79N16.fee N 2 := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  rw [h,A80N03.losses_eq,Article169.Next75A01.split N (by norm_num)]
  unfold losses
  simp only [mul_sub,sum_sub_distrib]
  linarith only [Article169.A80N03.second_actual hn he,A79N16.second_saved hn he]

/-- Direct pricing on the unsplit short window. The paid triple count
is retained until the final step, so only 1.58094 triples need a sieve. -/
theorem no_low_cost (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + 0.10597 * Next75A15.singlePairs N + 4 * A78N17.plus00 N +
      0.60773133244744 * (H N / Real.log N) ≤
      1.83648936923196 * H N + momentError N + 3 * Base58.triples N +
        A78N16.rebate N + A79N01.gain N + losses N (A80N03.before N) +
        (104/849) * 1.00000000000001 * A79N16.fee N 2 := by
  unfold Short76.cost Count75.cost Reduction74.cost Rank75.credit
  linarith only [pack_all hn,bill_split N,first_two_price hn he,price_moments hn he]

open private Article169.A77N16.shared from A77N16
def error (N : ℕ) := A79N16.debit N + momentError N +
  0.6142 * Article169.A77N16.shared N + (104/849) * 1.00000000000001 * A79N16.fee N 2
def returned (N : ℕ) := 0.10597 * Next75A15.singlePairs N + 4 * A78N17.plus00 N +
  A79N03.refund N + A79N16.orient N

theorem short (hn : threshold ≤ N) (he : Even N) :
    (-1.22903421858263766) * H N + 1.22268176483229576 * (H N / Real.log N) -
      error N + returned N < ((Band59.short N).card:ℝ) := by
  unfold error returned
  linarith only [Article169.A80N03.raw_paid hn he,no_low_cost hn he]

#print axioms bill_split
#print axioms no_low_cost
#print axioms short

/- Cancel the first-band count and its diagonal exactly, before applying
any sieve. The remaining mixed term is paired with the directed fees. -/
section Direct
open private Article169.Recovery67.active_extra from Recovery67
open private Article169.A80N03.price_short from A80N03
open private Article169.A77N16.loss_nn Article169.A77N16.loss from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A76N13.family from A76N13
open private Article169.A78N16.mixed_exact from A78N16

def sideDebit (N : ℕ) := ∑ i ∈ range 15, R66A11.debit N (1+i)
def signedDebit (N : ℕ) := sideDebit N - 0.629604 * Base60.mixed N

private theorem exact_anchor (hn : threshold ≤ N) :
    J12a.bandCount N 0 - 2 * BQ16.diag N 0 - sideDebit N + 0.6 * Base58.triples N -
      200 * (H N / 10^150) - Finish67.charge N ≤ ((Band59.short N).card:ℝ) := by
  have h0 : R66A11.debit N 0 = 2 * BQ16.diag N 0 := by
    change _ = 2 * ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)
    rw [← BQ07.block]
    simp [R66A11.debit,R66A11.fee,Anchor57.block]
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one,
    show 16 = 1+15 by decide,sum_range_add,sum_range_one,h0] at h
  have ht : J12a.bandCount N 0 - 2 * BQ16.diag N 0 - sideDebit N + 0.6 * Base58.triples N -
      200 * (H N / 10^150) + (∑ p ∈ Base57.clean N, Recovery67.extra N p) ≤
      ((BQ19.positive N).card:ℝ) := by
    have hc := Coupled69.clean hn
    rw [BP14.cleanTriples] at hc
    simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
    unfold sideDebit
    linarith only [hc,h,BN09.exceptional_card hn,R66A11.accounting N]
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [Finish67.charge,Finish67.spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [ht,BQ19.support_card hn]

def localErr (N : ℕ) := (249/1698) * 1.00000000000001 * A79N16.fee N 2 +
  0.00003 * 1.00000000000001 * A79N16.fee N 3 + 4.00000000000004 * A79N16.fee N 4 +
  0.6142 * Article169.A77N16.shared N

/-- No absolute price of an individual retained panel remains. -/
theorem direct (hn : threshold ≤ N) (he : Even N) :
    (-0.009730566698004) * H N + 0.008916755038135 * (H N / Real.log N) +
      0.10597 * Next75A15.singlePairs N + A79N03.refund N -
      signedDebit N - 1.58094 * Base58.triples N - 0.94 * Base60.missed N -
      0.252691 * BQ14.sideTriples N - localErr N < ((Band59.short N).card:ℝ) := by
  have ha := exact_anchor hn
  unfold Finish67.charge at ha
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  have hs := Article169.A80N03.price_short hn he
  unfold Reduction74.cost at hs
  unfold signedDebit localErr Article169.A77N16.shared
  linarith only [ha,A79N01.aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    A79N16.fourth hn he,hs,P13.hpos (above hn),hq,pack_all hn,bill_split N,
    first_two_price hn he,moments hn]

#print axioms direct
open GoldbachBelowTwo.Sieve
open private Article169.A76N04.actual_lower Article169.A76N04.model_tail from A76N04
open private Article169.R66A11.cost Article169.R66A11.model from R66A11
open private Article169.R70A13.compare_unit from R70A13
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.Next75A18.limits from Next75A18
open private Article169.R64A03.price_pair from R64A03
open private Article169.BN15.local_pos from Route58.N15
local notation "model" => Article169.R66A11.model
local notation "loss2" => Article169.BM15.discrepancy

private theorem point (hn : threshold ≤ N) (he : Even N)
    (hi : i = 1 ∨ i = 2) (hx : x ∈ pairs N i) {d f : ℝ}
    (hdf : (i = 1 ∧ d = 0.61837455 ∧ f = 1.05216639) ∨
      (i = 2 ∧ d = 0.56537102 ∧ f = 1.08261901)) :
    R66A11.fee N i x.1 x.2 * Anchor57.actual N x - 0.629604 * Anchor57.actual N x ≤
      BE11.base N * (model N i x - d*f*(Z13.a x.1 * Z13.a x.2)) +
        loss2 N {x.1,x.2} := by
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  let T : Finset ℕ := {x.1,x.2}
  have hlev : Kernel53.factor true N ordinary (BE07.radius N T) ≤ BN15.actual N x.1 x.2 := by
    unfold T
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have hc := Article169.R64A03.price_pair he pr pq hne hlev
  have ha : Anchor57.actual N x ≤ BE11.base N * BN15.actual N x.1 x.2 * Z13.a x.1 * Z13.a x.2 +
      loss2 N T := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus T) (BE07.radius N T)).2.trans (le_trans ?_ (add_le_add hc le_rfl))
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  obtain ⟨hl,hu⟩ := BM19.band_size hr
  unfold ordinary at hl
  obtain ⟨h1,h2⟩ := Article169.Next75A18.limits hn (by omega : i < 16) hq
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith
  have ht : d ≤ R66A11.fee N i x.1 x.2 ∧ R66A11.fee N i x.1 x.2 ≤ 1 ∧
      f ≤ BN15.actual N x.1 x.2 ∧ 0 ≤ d ∧ d ≤ 0.629604 := by
    rw [R66A11.fee,ite_eq_right (by omega : i ≠ 0)]
    unfold Base57.pay Base57.y
    rw [le_div_iff₀ hd,div_le_iff₀ hd]
    rcases hdf with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] at h1 h2 <;>
      rw [max_eq_right (by linarith : 0 ≤ 0.2945 - V04.size N x.2)] <;>
      refine ⟨by linarith,by linarith,?_,by norm_num,by norm_num⟩
    · refine le_trans (b:=A76N04.envelope ((0.499899-100/1149-0.105)*11.49)) (by norm_num [A76N04.envelope]) ?_
      exact (A76N04.envelope_le (by norm_num) (by norm_num)).trans
        ((buchstabF_antitoneOn cBuchstab_pos
          (Set.mem_Ioi.mpr (by linarith : 0 < (0.499899-V04.size N x.1-V04.size N x.2)*11.49))
          (Set.mem_Ioi.mpr (by norm_num)) (by linarith)).trans (Article169.A76N04.actual_lower hn hr hq))
    · refine le_trans (b:=A76N04.envelope ((0.499899-100/1149-0.1195)*11.49)) (by norm_num [A76N04.envelope]) ?_
      exact (A76N04.envelope_le (by norm_num) (by norm_num)).trans
        ((buchstabF_antitoneOn cBuchstab_pos
          (Set.mem_Ioi.mpr (by linarith : 0 < (0.499899-V04.size N x.1-V04.size N x.2)*11.49))
          (Set.mem_Ioi.mpr (by norm_num)) (by linarith)).trans (Article169.A76N04.actual_lower hn hr hq))
  obtain ⟨hd1,hf,hlo,h0,hmax⟩ := ht
  have hnn : 0 ≤ Anchor57.actual N x := by rw [Anchor57.actual,← Prime55.count_eq]; exact Nat.cast_nonneg _
  have hpos : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hsub := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hd1)
  have hE := mul_le_of_le_one_left (show 0 ≤ loss2 N T from abs_nonneg _)
    (show R66A11.fee N i x.1 x.2 - d ≤ 1 by linarith)
  have hD := mul_le_mul_of_nonneg_left hlo
    (mul_nonneg (mul_nonneg hpos h0) (mul_nonneg (Article169.BN15.local_pos hn hr) (Article169.BN15.local_pos hn hq)))
  unfold Article169.R66A11.model Article169.R66A11.cost
  change _ ≤ _ + loss2 N T
  linarith only [hsub,hE,hD,mul_le_mul_of_nonneg_right hmax hnn]

private def modelSum (N i : ℕ) := ∑ x ∈ pairs N i, model N i x
private def lossSum (N i : ℕ) := ∑ x ∈ pairs N i, loss2 N {x.1,x.2}

private theorem early (hn : threshold ≤ N) (he : Even N)
    {d f m : ℝ}
    (hdf : (i = 1 ∧ d = 0.61837455 ∧ f = 1.05216639 ∧ m = 0.129356020) ∨
      (i = 2 ∧ d = 0.56537102 ∧ f = 1.08261901 ∧ m = 0.118247826)) :
    R66A11.debit N i - 0.629604 * Anchor57.block N i ≤
      BE11.base N * (modelSum N i - d*f*(0.187682162*m)) + lossSum N i := by
  have hi : i = 1 ∨ i = 2 := by tauto
  have sub : pairs N i = J12a.band N 0 ×ˢ J12a.band N i := by
    refine filter_true_of_mem fun x hx => ?_
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    intro e
    have h0 := (mem_filter.mp hr).2
    rw [e,(mem_filter.mp hq).2] at h0
    omega
  have hm : m ≤ ∑ q ∈ J12a.band N i, Z13.a q := by
    rcases hdf with ⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩
    · exact BD11.band1 hn
    exact BD11.band2 hn
  have hmass := mul_le_mul (show 0.187682162 ≤ ∑ r ∈ J12a.band N 0, Z13.a r from BD11.band0 hn)
    hm (by rcases hdf with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩ <;> norm_num)
    (sum_nonneg fun _ hr => Article169.BN15.local_pos hn hr)
  have ha := sum_le_sum (s:=pairs N i) (fun _ hx => point hn he hi hx
    (d:=d) (f:=f) (by tauto))
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at ha
  unfold R66A11.debit Anchor57.block modelSum lossSum
  refine ha.trans (add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left ?_ ?_) _) ?_) le_rfl)
  · rw [sub,sum_product]
    simpa only [sum_mul_sum] using hmass
  · rcases hdf with ⟨_,rfl,rfl,_⟩|⟨_,rfl,rfl,_⟩ <;> norm_num
  exact mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le

private theorem orientation (N : ℕ) :
    (∑ i ∈ range 15, lossSum N (1+i)) = A79N16.orient N := by
  rw [A79N16.orient,show 16 = 1+15 by decide,sum_range_add,sum_range_one,ite_eq_left rfl,zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [ite_eq_right (by omega : 1+i ≠ 0),bag,sum_image (R70A01.pair_inj (by omega : 1+i ≠ 0))]
  rfl

theorem signed_price (hn : threshold ≤ N) (he : Even N) :
    signedDebit N ≤ BE11.base N * 0.07314173750044 + A79N16.orient N := by
  have h1 := early (i:=1) (d:=0.61837455) (f:=1.05216639) (m:=0.129356020) hn he (by simp)
  have h2 := early (i:=2) (d:=0.56537102) (f:=1.08261901) (m:=0.118247826) hn he (by simp)
  have ht : (∑ i ∈ range 13, R66A11.debit N (1+(2+i))) ≤
      BE11.base N * (∑ i ∈ range 13, modelSum N (1+(2+i))) +
      ∑ i ∈ range 13, lossSum N (1+(2+i)) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => Article169.R70A13.compare_unit hn he ?_
    have := mem_range.mp hi
    omega
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hm : (∑ i ∈ range 15, modelSum N (1+i)) ≤ 0.102521612236 := Article169.A76N04.model_tail hn
  have ho := orientation N
  rw [signedDebit,sideDebit,BQ13.mixed_eq]
  rw [show 15 = 2+13 by decide,sum_range_add,sum_range_succ,sum_range_one] at hm ho ⊢
  norm_num only [Nat.reduceAdd] at hm ho ⊢
  linarith only [h1,h2,ht,ho,mul_le_mul_of_nonneg_left hm hb,hb]

open private Article169.A79N03.mixed_upper from A79N03
open private Article169.Side75A17.side_explicit_local from Side75A17
open private Article169.A77N16.early_good Article169.A77N16.shared Article169.A77N16.loss from A77N16

def fees (N : ℕ) := localErr N + A79N16.orient N + 1.58094 * Next75A17.tripleErr N

theorem signed_short (hn : threshold ≤ N) (he : Even N) :
    (-1.10851209448855) * H N + 0.008916755038135 * (H N / Real.log N) +
      0.10597 * Next75A15.singlePairs N + A79N03.refund N - fees N <
      ((Band59.short N).card:ℝ) := by
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have h := signed_price hn he
  unfold BE11.base at h
  unfold fees
  linarith only [direct hn he,ht,h,Article169.A79N03.mixed_upper hn he,
    Article169.Side75A17.side_explicit_local hn he,triple_error N,
    R71A10.scale_sharp hn he,P13.hpos (above hn)]

theorem fees_le (hn : threshold ≤ N) (he : Even N) :
    fees N ≤ 1.14664311000002 * A79N16.fee N 2 + 2.19517000000003 * A79N16.fee N 3 +
      4.00000000000004 * A79N16.fee N 4 := by
  have hg := Article169.A77N16.early_good hn (Subset.refl (Duo55.early N |>.powersetCard 3))
  have ht : Next75A17.tripleErr N ≤ 1.00000000000001 * A79N16.fee N 3 :=
    A79N16.localized (D:=BE07.radius N) hn he (by norm_num [ordinary]) le_rfl hg.1
      (fun _ ht => (mem_powersetCard.mp ht).2) hg.2 true
  have hl : 0 ≤ Article169.A77N16.loss N (Triple67.window N) := sum_nonneg fun _ _ => abs_nonneg _
  unfold fees localErr
  linarith only [ht,hl,A79N16.lower_error hn he,A80N16.orient_le hn he,
    A79N16.fee_nn N 2,A79N16.fee_nn N 3]

theorem count (hn : threshold ≤ N) (he : Even N) :
    (-1.10851209448855) * H N + 0.008916755038135 * (H N / Real.log N) +
      0.10597 * Next75A15.singlePairs N + A79N03.refund N -
      4.00000000000004 * R70A12.markedErr N < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (show Band59.index ≤ b170 by norm_num [Band59.index,b170])))
  linarith only [signed_short hn he,fees_le hn he,A79N16.split_marked N,
    A79N16.fee_nn N 1,A79N16.fee_nn N 2,A79N16.fee_nn N 3]

#print axioms signed_price
#print axioms signed_short
#print axioms fees_le
#print axioms count
end Direct
section Live
open private Article169.A77N16.shared Article169.A77N16.exact0 Article169.A77N16.loss from A77N16
open private Article169.A80N16.before Article169.A80N16.floor from A80N16

def surplus3 (N : ℕ) := Base58.triples N - (0.00749985724539 *
  (H N + 0.99999999999 * (H N / Real.log N)) - Article169.A77N16.loss N (Triple67.window N))

def saving (N : ℕ) := max
  (A79N01.gain N + A79N03.refund N + A80N03.losses N (A80N03.before N) + 3 * surplus3 N)
  (A80N16.correction N + surplus3 N)

def liveCredit (N : ℕ) :=
  0.277 * A79N16.orient N + 0.5 * A78N15.pairBudget N +
  A79N08.shortChoice N + Article169.A77N16.shared N + saving N

/-- Preserve the positive leading term. The two uses of the multi-anchor
rebate are alternatives. The actual triple surplus is credited in each. -/
theorem live_short (hn : threshold ≤ N) (he : Even N) :
    0.00196181971476234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      (A80N16.shortBill N + 0.846 * A79N16.fee N 2) - Window78.shortNet N + liveCredit N <
      ((Band59.short N).card:ℝ) := by
  have h := Article169.A80N16.before hn he
  unfold Article169.A80N16.floor at h
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  unfold liveCredit saving surplus3 A80N16.shortBill Window78.shortNet Window78.shortCredit A78N16.saved
  rw [add_max,add_max]
  apply max_lt
  · linarith only [Article169.A80N03.raw_paid hn he,A79N16.lower_error hn he,
      A80N16.adaptive_short hn he,A80N16.fixed_bill hn he,hq]
  linarith only [h,A79N16.lower_error hn he,A80N16.adaptive_short hn he,A80N16.fixed_bill hn he,hq]

theorem live_count (hn : threshold ≤ N) (he : Even N) :
    0.00196181971476234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * R70A12.markedErr N - Window78.shortNet N +
      liveCredit N + 1.12985 * A79N16.fee N 2 < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (show Band59.index ≤ b170 by norm_num [Band59.index,b170])))
  have h := live_short hn he
  unfold A80N16.shortBill A79N16.debit at h
  linarith only [h,A79N16.split_marked N,A79N16.fee_nn N 1,A79N16.fee_nn N 2,A79N16.fee_nn N 3]

#print axioms live_short
#print axioms live_count

open private Article169.A80N16.savings from A80N16
open private Article169.A77N16.shared_nn from A77N16

/-- Improvement over the first branch in Close80. Excess over the
alternative refund survives, along with the excess of the triple count. -/
def extra (N : ℕ) := Article169.A77N16.shared N + (saving N - A80N16.correction N) +
  0.30615 * A79N16.fee N 2

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N := by
  have hs := le_max_right
    (A79N01.gain N + A79N03.refund N + A80N03.losses N (A80N03.before N) + 3 * surplus3 N)
    (A80N16.correction N + surplus3 N)
  unfold extra saving
  unfold surplus3 at hs ⊢
  linarith only [hs,Article169.A77N16.exact0 hn he,Article169.A77N16.shared_nn N,A79N16.fee_nn N 2]

theorem enhanced (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      3.89930000000004 * R70A12.markedErr N - Window78.shortNet N +
      Window79.shortGain N + extra N < ((Band59.short N).card:ℝ) := by
  have h := live_short hn he
  unfold liveCredit A80N16.shortBill A79N16.debit at h
  have hd := Article169.A80N16.before hn he
  unfold Article169.A80N16.floor A79N16.debit at hd
  have ha := Article169.A80N03.raw_paid hn he
  unfold A79N16.debit at ha
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have hm := Article169.A80N16.savings N
  rw [Window79.shortGain,add_max,← max_add_add_right]
  apply max_lt
  · unfold extra
    linarith only [h,hm.2,A79N16.split_marked N,A79N16.fee_nn N 1,A79N16.fee_nn N 2,
      A79N16.fee_nn N 3,A79N16.fee_nn N 4,P13.hpos (above hn),A79N08.shortChoice_nonneg N]
  unfold extra saving surplus3 Window78.shortNet Window78.shortCredit A78N16.saved
  rw [sub_eq_add_neg (max _ _),← max_add_add_right,add_max,← max_add_add_right,add_max]
  apply max_lt <;> linarith only [ha,hd,hq,hm.1,A80N16.adaptive_short hn he,
    A80N16.moving_bill hn he,A79N16.lower_error hn he,A79N16.split_marked N,
    A79N16.fee_nn N 1,A79N16.fee_nn N 2,A79N16.fee_nn N 3,
    A79N16.fee_nn N 4,R70A12.marked_le N]

#print axioms enhanced
#print axioms extra_nn
end Live
end Article169.A81N03
