import Coupled69

/-! Normalized joint billing. A rank-three side contributes its own side
payment and, separately, the part already charged to the rank-four panel.
Only the two visible side primes enter the refund. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4800000
open scoped Classical
namespace Article169.R70A04
open Finset Sift Anchor57 BM19 Base59 R66A11
open private Article169.R66A12.row Article169.R66A12.row_nonneg
  Article169.R66A12.row_le Article169.R66A12.row_sum Article169.R66A12.single_row
  Article169.R66A12.anchor_lt Article169.R66A12.high_le Article169.R66A12.modulus_lt
  from R66A12

open private Article169.R66A11.active_slack from R66A11
variable {N p : ℕ}

/-- The positive part is taken before summing over the three sides. -/
def share (N q : ℕ) := max 0 (0.2945 / 3 - R66A12.high N q)

def price (N : ℕ) (x : ℕ × ℕ) := share N x.2 / (0.178 + V04.size N x.1)

private theorem size_nonneg (N r : ℕ) : 0 ≤ V04.size N r := by
  unfold V04.size
  exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

private theorem top (N a b : ℕ) (h : 0 < price N (a,b)) :
    V04.size N b < 589 / 1500 := by
  have hpos : 0 < 0.178 + V04.size N a := by linarith only [size_nonneg N a]
  have hs : 0 < share N b := (div_pos_iff_of_pos_right hpos).mp h
  have hi : V04.size N b - 0.2945 ≤ R66A12.high N b := le_max_right _ _
  by_contra! hh
  exact hs.ne (max_eq_left (by linarith only [hi,hh] :
    0.2945 / 3 - R66A12.high N b ≤ 0)).symm

private theorem upper (N a b : ℕ) (h : 0 < price N (a,b)) :
    V04.size N b < 0.311545 + 0.089 := by
  linarith only [top N a b h]

theorem level {x : ℕ × ℕ} (hx : x ∈ R66A12.panel N (price N)) :
    (modulus {x.1,x.2} : ℝ) < (N:ℝ) ^ ((1493:ℝ) / 3000) := by
  have ha := (band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).2
  have hb := top N x.1 x.2 (mem_filter.mp hx).2
  exact Article169.R66A12.modulus_lt hx (by linarith only [ha,hb])

/-- The unspent logarithmic interval and the negative prices clipped to zero. -/
def surplus (N p : ℕ) : ℝ :=
  (1 - V04.size N (N-p) +
    ∑ q ∈ rest N p, max 0 (R66A12.high N q - 0.2945 / 3)) / cap N p

private theorem cap_pos (N p : ℕ) : 0 < cap N p :=
  add_pos_of_pos_of_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ size_nonneg _ _)

theorem surplus_pos (hp : p ∈ active N 4) : 0 < surplus N p :=
  div_pos (add_pos_of_pos_of_nonneg
    (sub_pos.mpr (BP19.size_lt_one (mem_filter.mp (R64A06.active_positive hp)).1))
    (sum_nonneg fun _ _ ↦ le_max_left _ _)) (cap_pos _ _)

private theorem four (hp : p ∈ active N 4) :
    boosted N p / cap N p + surplus N p ≤ Article169.R66A12.row N p (price N) := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  refine le_trans ?_ (Article169.R66A12.row_le hp hr _ (upper N))
  have hk : (rest N p).card = 3 := BP01.rest_card hp
  have h := BP19.point (mem_filter.mp (R64A06.active_positive hp)).1
  rw [(mem_filter.mp hp).2,Nat.cast_ofNat] at h
  have hs (q : ℕ) : share N q = 0.2945 / 3 - R66A12.high N q +
      max 0 (R66A12.high N q - 0.2945 / 3) := by
    unfold share
    rcases le_total (R66A12.high N q) (0.2945 / 3) with he|he
    · rw [max_eq_right (sub_nonneg.mpr he),max_eq_left (sub_nonpos.mpr he),add_zero]
    · rw [max_eq_left (sub_nonpos.mpr he),max_eq_right (sub_nonneg.mpr he)]
      ring
  unfold surplus
  rw [← add_div]
  refine div_le_div_of_nonneg_right (b := ∑ q ∈ rest N p, share N q) ?_
    (cap_pos N p).le |>.trans ?_
  · simp only [hs,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hk,Nat.cast_ofNat]
    linarith only [h,Article169.R66A12.high_le N p]
  · simp only [cap,hr,sum_singleton,price,sum_div,le_refl]

/-- The side-payment part of the third-rank discount. -/
def sidePart (N : ℕ) (t : ℕ × ℕ) :=
  Base57.pay N t.1 / (0.178 + R66A12.cap N t)

/-- The second part removes a marked pair from the fourth-rank bill. -/
def overlap (N : ℕ) (t : ℕ × ℕ) :=
  share N t.1 / (0.178 + R66A12.cap N t)

private theorem three (hn : threshold ≤ N) {t : ℕ × ℕ} (hc : p ∈ Base57.clean N)
    (ht : t ∈ R64A07.pairs N) (hh : R64A07.hit N t p) :
    sidePart N t ≤ slack N p ∧
    overlap N t ≤ Article169.R66A12.row N p (price N) := by
  rcases t with ⟨s,t⟩
  obtain ⟨hp,he⟩ := R64A07.recover hn hc ht hh
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have hst : s < t := (mem_filter.mp ht).2.1
  have hlow : shifted ≤ V04.size N s :=
    (V04.mem_band.mp (mem_product.mp (mem_filter.mp ht).1).1).2.2.1
  have ha : 0.178 + V04.size N r ≤ 0.178 + R66A12.cap N (s,t) :=
    add_le_add le_rfl (Article169.R66A12.anchor_lt hp hr he hst).le
  have hd : 0 < 0.178 + V04.size N r := by linarith only [size_nonneg N r]
  constructor
  · rw [(normalized hn (R64A06.active_positive hp)).2,cap,hr,sum_singleton,he,sum_pair hst.ne]
    exact (div_le_div_of_nonneg_left (le_max_left _ _) hd ha).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (le_max_left _ _)) hd.le)
  · have hr' : r ∈ start N p := by simp [hr]
    have hs : s ∈ rest N p := by simp [he]
    exact (div_le_div_of_nonneg_left (le_max_left _ _) hd ha).trans
      (Article169.R66A12.single_row hp hr' hs hlow (price N) (upper N))

/-- The two sums are paid by different ledgers. The first uses only the
side slack on rank three. The second uses only the marked-pair panel. -/
theorem split (hn : threshold ≤ N) :
    rankWeight N 3 + R66A12.refund N (sidePart N) ≤ ((active N 3).card : ℝ) ∧
    rankWeight N 4 + R66A12.refund N (overlap N) + (∑ p ∈ active N 4, surplus N p) ≤
      R66A12.bill N (price N) := by
  have h₃ := R66A13.transfer hn (sidePart N) (slack N)
    (fun _ hc _ ht hh ↦ (three hn hc ht hh).1)
  have h₄ := R66A13.transfer hn (overlap N) (fun p ↦ Article169.R66A12.row N p (price N))
    (fun _ hc _ ht hh ↦ (three hn hc ht hh).2)
  change R66A12.refund N (sidePart N) ≤ _ at h₃
  change R66A12.refund N (overlap N) ≤ _ at h₄
  have hd := sum_le_sum (s := active N 4) (fun _ hp ↦ four hp)
  rw [sum_add_distrib,← rankWeight] at hd
  have hs : R66A13.both N ⊆ V20.survivors N := by
    intro p hp
    have ha : p ∈ BQ19.positive N := (mem_union.mp hp).elim
      R64A06.active_positive R64A06.active_positive
    exact (mem_inter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have ht := sum_le_sum_of_subset_of_nonneg hs fun p _ _ ↦
    Article169.R66A12.row_nonneg N p (price N)
  rw [R66A13.split_both,Article169.R66A12.row_sum] at ht
  have he := Article169.R66A11.active_slack hn 3
  exact ⟨by linarith only [he,h₃],by linarith only [hd,h₄,ht]⟩

def independent (N : ℕ) : ℝ :=
  ((active N 3).card:ℝ) - R66A12.refund N (sidePart N) + R66A12.bill N (price N)

def gain (N : ℕ) : ℝ :=
  R66A12.refund N (overlap N) + ∑ p ∈ active N 4, surplus N p

theorem joint (hn : threshold ≤ N) :
    rankWeight N 3 + rankWeight N 4 + gain N ≤ independent N := by
  obtain ⟨h₃,h₄⟩ := split hn
  unfold independent gain
  linarith only [h₃,h₄]

private theorem denom_pos {t : ℕ × ℕ} (ht : t ∈ R64A07.pairs N) :
    0 < 0.178 + R66A12.cap N t := by
  have hh := (mem_filter.mp ht).2.2.2
  unfold R64A07.upper ordinary at hh
  unfold R66A12.cap
  rcases min_choice (0.105:ℝ) (1 - V04.size N t.1 - V04.size N t.2) with h|h <;>
    rw [h] <;> linarith only [hh]

/-- Visible third-rank pairs that force the full constant part of the refund. -/
def lowHits (N : ℕ) := R66A12.refund N
  (fun t ↦ if V04.size N t.1 ≤ 0.2945 then 1 else 0)

theorem overlap_lower (hn : threshold ≤ N) :
    589 / 1698 * lowHits N ≤ R66A12.refund N (overlap N) := by
  unfold lowHits R66A12.refund
  rw [mul_sum]
  refine sum_le_sum fun t ht ↦ ?_
  rw [← mul_assoc,← R64A07.row_eq hn ht]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold overlap
  dsimp only
  split
  · rename_i h
    have hh : R66A12.high N t.1 = 0 := max_eq_left (sub_nonpos.mpr h)
    have hc : R66A12.cap N t ≤ 0.105 := min_le_left _ _
    rw [share,hh,le_div_iff₀ (denom_pos ht)]
    linarith only [hc,le_max_right (0:ℝ) (0.2945 / 3 - 0)]
  · rw [mul_zero]
    exact div_nonneg (le_max_left _ _) (denom_pos ht).le

theorem gain_nonneg (hn : threshold ≤ N) : 0 ≤ gain N := by
  have h : 0 ≤ lowHits N := R66A12.refund_nonneg hn _ (fun _ ↦ by split <;> norm_num)
  exact add_nonneg ((mul_nonneg (by norm_num) h).trans (overlap_lower hn))
    (sum_nonneg fun _ hp ↦ (surplus_pos hp).le)

theorem gain_pos (hn : threshold ≤ N)
    (h : 0 < lowHits N ∨ (active N 4).Nonempty) : 0 < gain N := by
  have hl : 0 ≤ lowHits N := R66A12.refund_nonneg hn _ (fun _ ↦ by split <;> norm_num)
  rcases h with h|h
  · exact add_pos_of_pos_of_nonneg ((mul_pos (by norm_num) h).trans_le (overlap_lower hn))
      (sum_nonneg fun _ hp ↦ (surplus_pos hp).le)
  · exact add_pos_of_nonneg_of_pos ((mul_nonneg (by norm_num) hl).trans (overlap_lower hn))
      (sum_pos (fun _ hp ↦ surplus_pos hp) h)

open private Article169.Recovery67.active_extra from Recovery67

/-- The active rows already account for their own recovery via normalization.
Only the complement contributes to spill. -/
theorem recovery_partition (hn : threshold ≤ N) :
    (∑ p ∈ Base57.clean N, Recovery67.extra N p) =
      Finish67.spill N + (((active N 3).card:ℝ) - rankWeight N 3) +
        (((active N 4).card:ℝ) - rankWeight N 4) := by
  have hs (i : ℕ) : active N i ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  change _ = (∑ p ∈ Base57.clean N \ R66A13.both N, Recovery67.extra N p) + _ + _
  rw [sum_sdiff_eq_sub (show R66A13.both N ⊆ Base57.clean N from union_subset (hs 3) (hs 4)),
    R66A13.split_both,Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  ring

def netCost (N : ℕ) := independent N - gain N - Finish67.spill N

theorem net (hn : threshold ≤ N) :
    Finish67.charge N ≤ netCost N ∧ netCost N ≤ independent N - Finish67.spill N := by
  unfold netCost Finish67.charge
  exact ⟨by linarith only [joint hn],by linarith only [gain_nonneg hn]⟩

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.608264787976765 * H N - 196.8 * Charge55.totalErr N - netCost N <
      (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr
    (Band59.lower_count hn (by norm_num [Band59.index,b170])))
  exact lt_of_le_of_lt (sub_le_sub_left (net hn).1 _) (Coupled69.short_lower hn he)

/-! Strengthen the unnormalized three-way bound as well. The fourth
rank leaves a separate remainder in each branch. On the scaled branch
the third-rank sieve can see the higher intercept. -/
open private Article169.R66A12.full_upper Article169.R66A12.price_upper
  Article169.R66A12.scaled Article169.R66A12.scaled_upper
  Article169.R66A12.scaled_lower Article169.R66A12.scaled_eq
  Article169.R66A12.rebates Article169.R66A12.positive_subset from R66A12

def remainder (N p : ℕ) : ℝ :=
  ((∑ q ∈ rest N p, Base57.pay N q) -
    ∑ r ∈ start N p, ∑ q ∈ rest N p, R66A12.overshoot N r q) / 2

theorem remainder_nonneg (hp : p ∈ active N 4) : 0 ≤ remainder N p := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  rw [remainder,hr,sum_singleton]
  exact div_nonneg (sub_nonneg.mpr (R66A12.over_le_pay hp hr)) (by norm_num)

private theorem balanced_share {r : ℕ} (hp : p ∈ active N 4) (hr : start N p = {r})
    (d : ℝ) :
    3 * (d - Candidate64.saving N p + remainder N p) =
      ∑ q ∈ rest N p, R66A12.price N d (fun _ ↦ 1.5) (r,q) := by
  have hk : (rest N p).card = 3 := BP01.rest_card hp
  simp only [Candidate64.saving,remainder,hr,sum_singleton,R66A12.price,R66A12.gap,
    sum_sub_distrib,sum_const,nsmul_eq_mul,hk,Nat.cast_ofNat,← mul_sum]
  ring

private theorem full_share {r : ℕ} (hp : p ∈ active N 4) (hr : start N p = {r}) :
    3 * (0.2772 - Candidate64.saving N p + (1 - V04.size N (N-p))) ≤
      ∑ q ∈ rest N p, R66A12.full N (r,q) := by
  have hk : (rest N p).card = 3 := BP01.rest_card hp
  have hs := (mem_filter.mp (R64A06.active_positive hp)).1
  have h := BP19.point hs
  rw [(mem_filter.mp hp).2,Nat.cast_ofNat] at h
  have he := Candidate64.point hs
  rw [hr,sum_singleton] at he
  simp only [R66A12.full,sum_sub_distrib,sum_const,nsmul_eq_mul,hk,Nat.cast_ofNat,← mul_sum]
  linarith only [he,h,Article169.R66A12.high_le N p]

def scaledRebate (N : ℕ) (t : ℕ × ℕ) : ℝ :=
  max 0 (0.0992 - R66A12.cap N t) + Base57.pay N t.1 +
    max 0 (0.1270336 - max 0 (0.0992 - R66A12.cap N t) - 1.5 * Base57.pay N t.1 -
      1.5 * max 0 (R66A12.cap N t + V04.size N t.1 - 0.411)) / 3

private theorem scaled_rebate (hn : threshold ≤ N) {t : ℕ × ℕ} (hc : p ∈ Base57.clean N)
    (ht : t ∈ R64A07.pairs N) (hh : R64A07.hit N t p) :
    scaledRebate N t ≤ Candidate64.saving N p +
      Article169.R66A12.row N p (Article169.R66A12.scaled N) / 3 := by
  rcases t with ⟨s,t⟩
  obtain ⟨hp,he⟩ := R64A07.recover hn hc ht hh
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have hst : s < t := (mem_filter.mp ht).2.1
  have hlow : shifted ≤ V04.size N s :=
    (V04.mem_band.mp (mem_product.mp (mem_filter.mp ht).1).1).2.2.1
  have ha := (Article169.R66A12.anchor_lt hp hr he hst).le
  have hr' : r ∈ start N p := by simp [hr]
  have hs : s ∈ rest N p := by simp [he]
  have hf := (Article169.R66A12.scaled_lower (x := (r,s)) (mem_filter.mp hr').1).trans
    (Article169.R66A12.single_row hp hr' hs hlow _ (Article169.R66A12.scaled_upper N))
  change 0.1270336 - R66A12.gap N r - 1.5 * Base57.pay N s -
    (3 - 1.5) * R66A12.overshoot N r s ≤ _ at hf
  have hg : max 0 (0.0992 - R66A12.cap N (s,t)) ≤ R66A12.gap N r :=
    max_le_max le_rfl (sub_le_sub_left ha _)
  have hu : R66A12.overshoot N r s ≤ max 0 (R66A12.cap N (s,t) + V04.size N s - 0.411) :=
    max_le_max le_rfl (sub_le_sub_right (add_le_add_left ha _) _)
  have hv : R66A12.gap N r + Base57.pay N s ≤ Candidate64.saving N p := by
    rw [Candidate64.saving,hr,sum_singleton,he,sum_pair hst.ne]
    exact add_le_add le_rfl (le_add_of_nonneg_right (le_max_left _ _))
  have hz := Article169.R66A12.row_nonneg N p (Article169.R66A12.scaled N)
  unfold scaledRebate
  dsimp only
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
  exact max_le (by linarith only [hz,hv,hg]) (by linarith only [hv,hg,hu,hf])

/-- A visible strip on which the new refund gains the entire intercept difference. -/
def strip (N : ℕ) := R66A12.refund N (fun t ↦
  if 0.2445 ≤ V04.size N t.1 ∧ V04.size N t.1 ≤ 0.306 then 1 else 0)

theorem strip_gain (hn : threshold ≤ N) :
    R66A12.refund N (R66A12.rebateBalanced N) + 0.0382886 / 3 * strip N ≤
      R66A12.refund N (scaledRebate N) := by
  unfold strip R66A12.refund
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  rw [← mul_assoc,← add_mul,← R64A07.row_eq hn ht]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hu : R66A12.cap N t ≤ 0.105 := min_le_left _ _
  have hl : 0.0870322 ≤ R66A12.cap N t := by
    have h := (mem_filter.mp ht).2.2.2
    unfold R64A07.upper ordinary at h
    exact le_min (by norm_num) (by linarith only [h])
  dsimp only [R66A12.rebateBalanced,scaledRebate]
  split
  · rename_i h
    have hg : max 0 (0.0992 - R66A12.cap N t) ≤ 0.0121678 :=
      max_le (by norm_num) (by linarith only [hl])
    have hp : Base57.pay N t.1 ≤ 0.05 :=
      max_le (by norm_num) (by unfold Base57.y; linarith only [h.1])
    have he : max 0 (R66A12.cap N t + V04.size N t.1 - 0.411) = 0 :=
      max_eq_left (by linarith only [hu,h.2])
    rw [he,max_eq_right (by linarith only [hg,hp] : (0:ℝ) ≤ 0.088745 -
      max 0 (0.0992 - R66A12.cap N t) - 1.5 * Base57.pay N t.1 - 1.5 * 0)]
    linarith only [le_max_right (0:ℝ) (0.1270336 - max 0 (0.0992 - R66A12.cap N t) -
      1.5 * Base57.pay N t.1 - 1.5 * 0)]
  · rw [mul_zero,add_zero]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (max_le_max le_rfl (by linarith only)) (by norm_num))

private theorem corrected (hn : threshold ≤ N) (f w : ℕ × ℕ → ℝ) (d : ℝ) (δ : ℕ → ℝ)
    (hu : ∀ a b, 0 < f (a,b) → V04.size N b < 0.311545 + 0.089)
    (hc : ∀ {p r}, p ∈ active N 4 → start N p = {r} →
      3 * (d - Candidate64.saving N p + δ p) ≤ ∑ q ∈ rest N p, f (r,q))
    (hw : ∀ {p t}, p ∈ Base57.clean N → t ∈ R64A07.pairs N → R64A07.hit N t p →
      w t ≤ Candidate64.saving N p + Article169.R66A12.row N p f / 3) :
    R66A12.netCost N + (∑ p ∈ active N 4, δ p) ≤
      R66A12.third N + (0.2772 - d) * ((active N 4).card:ℝ) + R66A12.bill N f / 3 -
        R66A12.refund N w := by
  have h₃ := R66A13.transfer hn w (fun p ↦
    Candidate64.saving N p + Article169.R66A12.row N p f / 3) (fun _ hc _ ht hh ↦ hw hc ht hh)
  rw [sum_add_distrib,← sum_div] at h₃
  change R66A12.refund N w ≤ _ at h₃
  have h₄ := sum_le_sum (s := active N 4) fun p hp ↦ by
    obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
    exact (hc hp hr).trans (Article169.R66A12.row_le hp hr f hu)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at h₄
  have hs : R66A13.both N ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (mem_filter.mp (mem_filter.mp
      (Article169.R66A12.positive_subset N hp)).1).1).1
  have ht := sum_le_sum_of_subset_of_nonneg hs fun p _ _ ↦
    Article169.R66A12.row_nonneg N p f
  rw [R66A13.split_both,Article169.R66A12.row_sum] at ht
  unfold R66A12.netCost R66A12.third
  rw [← R64A07.sieve_eq hn]
  linarith only [ht,h₃,h₄]

def fullGain (N : ℕ) := ∑ p ∈ active N 4, (1 - V04.size N (N-p))
def balancedGain (N : ℕ) := ∑ p ∈ active N 4, remainder N p
def scaledGain (N : ℕ) :=
  R66A12.refund N (scaledRebate N) - R66A12.refund N (R66A12.rebateBalanced N)

/-- Use the entire new refund difference only on the scaled branch. -/
def improved (N : ℕ) := min (R66A12.fullCost N - fullGain N)
  (min (R66A12.balancedCost N - balancedGain N)
    (R66A12.scaledCost N - balancedGain N - scaledGain N))

theorem net_le_improved (hn : threshold ≤ N) : R66A12.netCost N ≤ improved N := by
  apply le_min
  · have h := corrected hn (R66A12.full N) (R66A12.rebateFull N) 0.2772
      (fun p ↦ 1 - V04.size N (N-p)) (Article169.R66A12.full_upper N)
      (fun hp hr ↦ full_share hp hr) (fun hc ht hh ↦ (Article169.R66A12.rebates hn hc ht hh).1)
    unfold R66A12.fullCost fullGain
    linarith only [h]
  apply le_min
  · have h := corrected hn (R66A12.balanced N) (R66A12.rebateBalanced N) 0.088745
      (remainder N) (Article169.R66A12.price_upper N _ le_rfl _ (fun _ ↦ by norm_num))
      (fun hp hr ↦ (balanced_share hp hr _).le)
      (fun hc ht hh ↦ (Article169.R66A12.rebates hn hc ht hh).2)
    unfold R66A12.balancedCost balancedGain
    linarith only [h]
  · have h := corrected hn (Article169.R66A12.scaled N) (scaledRebate N) 0.1270336
      (remainder N) (Article169.R66A12.scaled_upper N) (fun {p r} hp hr ↦ by
        rw [balanced_share hp hr]
        have hr' := (mem_filter.mp (show r ∈ start N p by simp [hr])).1
        exact sum_le_sum fun q _ ↦ Article169.R66A12.scaled_lower (x := (r,q)) hr')
      (fun hc ht hh ↦ scaled_rebate hn hc ht hh)
    rw [Article169.R66A12.scaled_eq] at h
    unfold R66A12.scaledCost balancedGain scaledGain
    linarith only [h]

theorem gains (hn : threshold ≤ N) :
    0 ≤ fullGain N ∧ 0 ≤ balancedGain N ∧ 0 ≤ 0.0382886 / 3 * strip N ∧
      0.0382886 / 3 * strip N ≤ scaledGain N := by
  have hs : 0 ≤ strip N := R66A12.refund_nonneg hn _ (fun _ ↦ by split <;> norm_num)
  refine ⟨sum_nonneg fun _ hp ↦ sub_nonneg.mpr
    (BP19.size_lt_one (mem_filter.mp (R64A06.active_positive hp)).1).le,
    sum_nonneg fun _ hp ↦ remainder_nonneg hp,mul_nonneg (by norm_num) hs,?_⟩
  unfold scaledGain
  linarith only [strip_gain hn]

theorem improved_le (hn : threshold ≤ N) :
    improved N + min (fullGain N) (balancedGain N) ≤ R66A12.cost N := by
  obtain ⟨_,_,hs,hg⟩ := gains hn
  have hf : improved N ≤ R66A12.fullCost N - fullGain N := min_le_left _ _
  have hb : improved N ≤ R66A12.balancedCost N - balancedGain N :=
    (min_le_right _ _).trans (min_le_left _ _)
  have ht : improved N ≤ R66A12.scaledCost N - balancedGain N - scaledGain N :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine le_min ?_ (le_min ?_ ?_)
  · linarith only [hf,min_le_left (fullGain N) (balancedGain N)]
  · linarith only [hb,min_le_right (fullGain N) (balancedGain N)]
  · linarith only [ht,hs,hg,min_le_right (fullGain N) (balancedGain N)]

/-- The new overlap credit coexists with the earlier gain only after the
branch comparison. In particular the old refund is never subtracted twice. -/
theorem unnormalized (hn : threshold ≤ N) :
    R66A12.netCost N + min (fullGain N) (balancedGain N) + R66A12.gain N ≤
      R66A12.oldCost N := by
  linarith only [net_le_improved hn,improved_le hn,R66A12.gain_bound N]

open private Article169.R66A12.gap_eq from R66A12

/-- Changing units costs a gap on the retained fraction and a premium on
the complementary fraction. The same row cannot pay both in full. -/
def adjustment (N p : ℕ) : ℝ :=
  ∑ r ∈ start N p, (R66A12.gap N r * (boosted N p / cap N p) +
    R64A05.premium N r * (1 - boosted N p / cap N p))

def conversion (N : ℕ) := ∑ p ∈ R66A13.both N, adjustment N p

private theorem unit_change {j : ℕ} (hp : p ∈ active N j) :
    0.2772 * (boosted N p / cap N p) =
      0.2772 - Candidate64.saving N p + adjustment N p := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have h := Candidate64.point (mem_filter.mp (R64A06.active_positive hp)).1
  rw [hr,sum_singleton] at h
  have hc : cap N p = 0.178 + V04.size N r := by rw [cap,hr,sum_singleton]
  have hd : R64A05.premium N r - R66A12.gap N r = cap N p - 0.2772 := by
    linarith only [hc,Article169.R66A12.gap_eq N r]
  rw [adjustment,hr,sum_singleton]
  linarith only [h,congrArg (fun x ↦ x * (boosted N p / cap N p)) hd,
    div_mul_cancel₀ (boosted N p) (cap_pos N p).ne']

theorem exchange (N : ℕ) :
    0.2772 * (rankWeight N 3 + rankWeight N 4) = R66A12.netCost N + conversion N := by
  have e (j : ℕ) := sum_congr (s₁ := active N j) rfl (fun _ hp ↦ unit_change hp)
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at e
  unfold rankWeight
  rw [conversion,R66A13.split_both,R66A12.netCost]
  linarith only [e 3,e 4]

theorem conversion_bounds (hn : threshold ≤ N) :
    0 ≤ conversion N ∧ conversion N ≤ 0.0121678 * ((R66A13.both N).card:ℝ) := by
  have bounds (p : ℕ) (hp : p ∈ R66A13.both N) : 0 ≤ adjustment N p ∧
      adjustment N p ≤ 0.0121678 := by
    have ha := Article169.R66A12.positive_subset N hp
    obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp (mem_filter.mp ha).1).2
    obtain ⟨hl,hu⟩ := start_size (show r ∈ start N p by simp [hr])
    unfold ordinary at hl
    have hw := div_nonneg (mem_filter.mp ha).2.le (cap_pos N p).le
    have hs := slack_nonneg hn (mem_filter.mp (mem_filter.mp ha).1).1
    rw [slack,ite_eq_left ha,(normalized hn ha).1] at hs
    have hg : R66A12.gap N r ≤ 0.0121678 :=
      max_le (by norm_num) (by linarith only [hl])
    have hc : R64A05.premium N r ≤ 0.0058 :=
      max_le (by norm_num) (by linarith only [hu])
    rw [adjustment,hr,sum_singleton]
    exact ⟨add_nonneg (mul_nonneg (le_max_left _ _) hw) (mul_nonneg (le_max_left _ _) hs),
      by linarith only [mul_le_mul_of_nonneg_right hg hw,mul_le_mul_of_nonneg_right hc hs,hs]⟩
  have h := sum_le_sum fun p hp ↦ (bounds p hp).2
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact ⟨sum_nonneg fun p hp ↦ (bounds p hp).1,h⟩

/-- Compare the two valid upper bounds before subtracting spill once. -/
def best (N : ℕ) :=
  min (independent N - gain N) ((improved N + conversion N) / 0.2772) - Finish67.spill N

theorem charge_bound (hn : threshold ≤ N) :
    Finish67.charge N ≤ best N ∧ best N ≤ netCost N := by
  unfold Finish67.charge best netCost
  constructor
  · refine sub_le_sub ?_ le_rfl
    refine le_min (by linarith only [joint hn]) ?_
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.2772)]
    linarith only [exchange N,net_le_improved hn]
  · exact sub_le_sub (min_le_left _ _) le_rfl

theorem coupled (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (48.26397524965460 * H N -
        (0.6 * Peak66.pending N + 16.4389292 * best N + 3444.7519956 * Charge55.totalErr N)) /
          27.2389292 < (D b170 N:ℝ) := by
  have h := Coupled69.balance hn he
  unfold Coupled69.cost at h
  refine lt_of_le_of_lt (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by norm_num))) h
  exact sub_le_sub le_rfl (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (charge_bound hn).1 (by norm_num))) le_rfl)

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.608261348718765 * H N < best N + 196.8 * Charge55.totalErr N ∧
    48.26397524965460 * H N <
      0.6 * Peak66.pending N + 16.4389292 * best N + 3444.7519956 * Charge55.totalErr N := by
  have hl : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  have hc := coupled hn he
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by norm_num : (0:ℝ) < 27.2389292)] at hc
  exact ⟨by linarith only [Coupled69.short_lower hn he,(charge_bound hn).1,hl,h],
    by linarith only [hc,h]⟩

/-- After both deductions the rank-three price is a single signed ramp.
No test on the rank or on the residual anchor occurs in this price. -/
def signedPrice (N : ℕ) (t : ℕ × ℕ) :=
  1 - max 0 (589 / 1500 - V04.size N t.1) / (0.178 + R66A12.cap N t)

theorem ramp (N : ℕ) (t : ℕ × ℕ) :
    signedPrice N t = 1 - sidePart N t - overlap N t := by
  unfold signedPrice sidePart overlap
  rw [sub_sub,← add_div]
  have h : max 0 (589 / 1500 - V04.size N t.1) = Base57.pay N t.1 + share N t.1 := by
    unfold Base57.pay Base57.y share R66A12.high
    rcases le_total (V04.size N t.1) 0.2945 with h|h
    · rw [max_eq_right (by linarith only [h] : (0:ℝ) ≤ 589 / 1500 - V04.size N t.1),
        max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h),
        max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945 / 3 - 0)]
      ring
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h),zero_add]
      congr 1
      ring
  rw [h]

theorem negative {t : ℕ × ℕ} (ht : t ∈ R64A07.pairs N) (hs : V04.size N t.1 ≤ 0.109) :
    signedPrice N t ≤ -(2 / 849) := by
  have hc : R66A12.cap N t ≤ 0.105 := min_le_left _ _
  rw [signedPrice,sub_le_comm,le_div_iff₀ (denom_pos ht)]
  linarith only [hs,hc,le_max_right (0:ℝ) (589 / 1500 - V04.size N t.1)]

/-- Two ordinary sieve sums suffice, with signed third-rank prices. -/
theorem panel_bound (hn : threshold ≤ N) :
    rankWeight N 3 + rankWeight N 4 + (∑ p ∈ active N 4, surplus N p) ≤
      R66A12.refund N (signedPrice N) + R66A12.bill N (price N) := by
  have he : R66A12.refund N (signedPrice N) = ((active N 3).card:ℝ) -
      R66A12.refund N (sidePart N) - R66A12.refund N (overlap N) := by
    simp only [R66A12.refund,ramp,sub_mul,one_mul,sum_sub_distrib,← R64A07.sieve_eq hn]
  have h := joint hn
  unfold gain independent at h
  linarith only [he,h]

end Article169.R70A04
#print axioms Article169.R70A04.level
#print axioms Article169.R70A04.split
#print axioms Article169.R70A04.joint
#print axioms Article169.R70A04.overlap_lower
#print axioms Article169.R70A04.gain_pos
#print axioms Article169.R70A04.recovery_partition
#print axioms Article169.R70A04.net
#print axioms Article169.R70A04.balance
#print axioms Article169.R70A04.strip_gain
#print axioms Article169.R70A04.net_le_improved
#print axioms Article169.R70A04.gains
#print axioms Article169.R70A04.improved_le
#print axioms Article169.R70A04.unnormalized
#print axioms Article169.R70A04.exchange
#print axioms Article169.R70A04.conversion_bounds
#print axioms Article169.R70A04.charge_bound
#print axioms Article169.R70A04.coupled
#print axioms Article169.R70A04.obstruction
#print axioms Article169.R70A04.negative
#print axioms Article169.R70A04.panel_bound
