import Rank70

/-! An anchor-dependent intercept for the two-side and three-side covers.
The same marked pair removes the corresponding part of the ordered third rank. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Side75A08
open Finset Sift Base59 BM19 Anchor57 R66A12 R70A02
open private Article169.R66A12.row Article169.R66A12.row_nonneg
  Article169.R66A12.row_sum Article169.R66A12.single_row
  Article169.R66A12.scaled Article169.R66A12.scaled_lower
  Article169.R66A12.scaled_upper Article169.R66A12.scaled_eq from R66A12
open private Article169.R70A02.collect_le Article169.R70A02.save_eq from R70A02
variable {N p r : ℕ} {d : ℝ}

def offset (N r : ℕ) := V04.size N r - 0.0870322

def mark (N : ℕ) (d : ℝ) (x : ℕ × ℕ) :=
  if 0.0870322 ≤ V04.size N x.1 ∧ V04.size N x.1 < 0.105 then
    price N (d + offset N x.1 / 2 + gap N x.1) (fun _ ↦ 1.5) x
  else 0

private theorem drop {x : ℕ × ℕ} (h : 0.0870322 ≤ V04.size N x.1 ∧
    V04.size N x.1 < 0.105) (d : ℝ) :
    mark N d x + 0.17 * offset N x.1 ≤
      price N (d + 0.0121678) (fun _ ↦ 1.5) x := by
  rw [mark, ite_eq_left h]
  unfold price offset gap
  rcases max_choice (0:ℝ) (0.0992 - V04.size N x.1) with he|he <;>
    rw [he] <;> linarith only [h.1,h.2]

theorem endpoints {x : ℕ × ℕ} (hx : x.1 ∈ J12a.band N 0) :
    mark N 0.0765772 x + 0.17 * offset N x.1 ≤ balanced N x ∧
    mark N 0.1148658 x + 0.17 * offset N x.1 ≤
      1.5 * (0.089 - R64A06.penalty N x) := by
  have h := band_size hx
  unfold ordinary at h
  have h : 0.0870322 ≤ V04.size N x.1 ∧ V04.size N x.1 < 0.105 := ⟨by linarith only [h.1],h.2⟩
  have a := drop (x := x) h 0.0765772
  have b := drop (x := x) h 0.1148658
  have c := Article169.R66A12.scaled_lower (x := x) hx
  unfold Article169.R66A12.scaled at c
  unfold price at a b c
  unfold balanced price
  constructor <;> linarith only [a,b,c]

private theorem upper (hd : d ≤ 0.1148658) (a b : ℕ) (h : 0 < mark N d (a,b)) :
    V04.size N b < 0.311545 + 0.089 := by
  unfold mark at h
  split at h
  · rename_i ha
    have hu : V04.size N a + V04.size N b - 0.411 ≤ overshoot N a b := le_max_right _ _
    have hl : 0 ≤ Base57.pay N b := le_max_left _ _
    dsimp only [price,offset] at h
    linarith only [ha.1,hu,hl,h,hd]
  exact False.elim (lt_irrefl _ h)

private theorem affine {a w t z : ℝ} (ha : 0 ≤ a) (hu : a ≤ 0.0179678)
    (he : (1-w)*(0.2650322+a) = t) (hz : 0 ≤ z)
    (hd : d ≤ 0.1148658)
    (h₁ : 3*(d+a/2-t) ≤ z) (h₂ : 4*(d+a/2)-3*t ≤ 2*z) :
    0.7950966*w + 0.125*a ≤
      min (0.7950966-3*d+z) (0.7950966-4*d+2*z) := by
  apply le_min
  · rcases le_total w 0.55 with h|h
    · linarith only [hu,h,hz,hd]
    · linarith only [he,h₁,mul_le_mul_of_nonneg_right h ha,ha]
  · rcases le_total w 0.41 with h|h
    · linarith only [hu,h,hz,hd]
    · linarith only [he,h₂,mul_le_mul_of_nonneg_right h ha,ha]

def localBound (d z : ℝ) :=
  min (0.7950966 - 3*d + z) (0.7950966 - 4*d + 2*z)

theorem point (hn : threshold ≤ N) (hp : p ∈ active N 4) (hr : start N p = {r})
    (hd : d ≤ 0.1148658) :
    0.7950966 * (boosted N p / R66A11.cap N p) + 0.125 * offset N r ≤
      localBound d (collected N p r (mark N d)) := by
  have h := start_size (show r ∈ start N p by simp [hr])
  unfold ordinary at h
  have h : 0.0870322 ≤ V04.size N r ∧ V04.size N r < 0.105 := ⟨by linarith only [h.1],h.2⟩
  have ha : 0 ≤ offset N r := sub_nonneg.mpr h.1
  have hu : offset N r ≤ 0.0179678 := by unfold offset; linarith only [h.2]
  have hc : R66A11.cap N p = 0.2650322 + offset N r := by
    rw [R66A11.cap,hr,sum_singleton,offset]; ring
  have hp' := R64A06.active_positive hp
  have he := (R66A11.normalized hn hp').2
  rw [R66A11.slack,ite_eq_left hp',(R66A11.normalized hn hp').1] at he
  have hc' : 0 < R66A11.cap N p := by rw [hc]; positivity
  have ht := (eq_div_iff hc'.ne').mp he
  let f := price N (d + offset N r / 2 + gap N r) (fun _ ↦ 1.5)
  have hz : collected N p r (mark N d) = collected N p r f := by
    exact sum_congr rfl fun q _ ↦ by simp only [mark,ite_eq_left h,f]
  rw [hz]
  have h₁ : 3 * (d + offset N r / 2 + gap N r - Candidate64.saving N p) ≤
      collected N p r f :=
    (price_point _ (fun _ ↦ 1.5) (by norm_num) hp hr).trans
      (sum_le_sum fun _ _ ↦ le_max_right _ _)
  rw [Article169.R70A02.save_eq hr] at h₁
  have h₂ := two hp hr (d + offset N r / 2 + gap N r) (fun _ ↦ 1.5) (by norm_num)
  simp only [show max (1.5:ℝ) (3-1.5) = 1.5 by norm_num] at h₂
  refine affine (t := payment N p) ha hu ?_
    (sum_nonneg fun _ _ ↦ le_max_left _ _) hd ?_ ?_
  · rw [← hc]; exact ht
  · linarith only [h₁]
  · unfold f; linarith only [h₂]

#print axioms point

/-- Whichever bound is used for the marked sum, keep the gain from switching
to the other bound on individual complements. -/
def gain (N p : ℕ) (d : ℝ) (b : Bool) :=
  ∑ r ∈ start N p, (0.125 * offset N r +
    let z := collected N p r (mark N d)
    max 0 (if b then z-d else d-z))

def slope (b : Bool) : ℝ := if b then 2 else 1

def base (d : ℝ) (b : Bool) := 0.7950966 - (2 + slope b) * d

theorem gain_floor (N p : ℕ) (hp : p ∈ active N 4) (d : ℝ) (b : Bool) :
    0.0000000002393 ≤ gain N p d b := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have h := (start_size (show r ∈ start N p by simp [hr])).1
  unfold ordinary at h
  rw [gain,hr,sum_singleton]
  exact le_add_of_le_of_nonneg (by unfold offset; linarith only [h]) (le_max_left _ _)

private theorem four (hn : threshold ≤ N) (hp : p ∈ active N 4)
    (hd : d ≤ 0.1148658) (b : Bool) :
    0.7950966 * (boosted N p / R66A11.cap N p) + gain N p d b ≤
      base d b + slope b * Article169.R66A12.row N p (mark N d) := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (point hn hp hr hd)
  have ht := Article169.R70A02.collect_le hp hr _ (upper hd)
  rw [gain,hr,sum_singleton]
  cases b <;> simp only [base,slope,Bool.false_eq_true,↓reduceIte] <;>
    rw [← add_assoc,add_comm _ (max _ _),← le_sub_iff_add_le] <;> apply max_le <;>
      linarith only [h₁,h₂,ht]

def residual (N : ℕ) (d : ℝ) (b : Bool) (x : ℕ × ℕ) :=
  max 0 (0.7950966 * R70A01.fee N x - slope b * max 0 (mark N d x))

def ordered (N : ℕ) (d : ℝ) (b : Bool) :=
  ∑ x ∈ R70A01.panel N, residual N d b x * BP03.orderedActual N x

open R70A01 in
private theorem three (hn : threshold ≤ N) (hp : p ∈ active N 3)
    (hd : d ≤ 0.1148658) (b : Bool) :
    0.7950966 * (BM19.boosted N p / R66A11.cap N p) ≤
      slope b * Article169.R66A12.row N p (mark N d) +
      ∑ x ∈ R70A01.panel N, if p ∈ BP03.orderedHits N x then residual N d b x else 0 := by
  obtain ⟨r,s,q,h,hr,hl,hx,hw⟩ := Single58.triple hn (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have hs : s ∈ rest N p := by
    refine mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.ps,?_,?_⟩,?_⟩
    · rw [h.prod]
      exact dvd_mul_of_dvd_left (dvd_mul_left s r) _
    · rw [h.prod]
      exact (Nat.mul_pos (Nat.mul_pos h.pr.pos h.ps.pos) h.pq.pos).ne'
    · simpa [hr] using h.rs.symm
  have ha := Article169.R66A12.single_row hp h.anchor hs hl (mark N d)
    (upper hd)
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have eq : (N-p) / (r*s) = q := by
    rw [h.prod,Nat.mul_div_cancel_left _ (Nat.mul_pos h.pr.pos h.ps.pos)]
  have hit : p ∈ BP03.orderedHits N (r,s) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hv,h.hit⟩,?_⟩,?_⟩
    · exact eq.symm ▸ h.pq
    · exact eq.symm ▸ h.order
  have hm := single_le_sum (s := R70A01.panel N)
    (f := fun x ↦ if p ∈ BP03.orderedHits N x then residual N d b x else 0)
    (fun _ _ ↦ ite_nonneg (le_max_left _ _) le_rfl) (ordered_support hx hit)
  rw [ite_eq_left hit] at hm
  rw [R66A11.cap,hr,sum_singleton,hw]
  change 0.7950966 * R70A01.fee N (r,s) ≤ _
  have he : 0.7950966 * R70A01.fee N (r,s) - slope b * max 0 (mark N d (r,s)) ≤
      residual N d b (r,s) := le_max_right _ _
  have ht := max_le (Article169.R66A12.row_nonneg N p _) ha
  have hb : 0 ≤ slope b := by cases b <;> norm_num [slope]
  linarith only [hm,mul_le_mul_of_nonneg_left ht hb,he]

/-- Ordinary marked-pair counts suffice for rank four. Only the remaining
positive part on the same pair uses an ordered prime quotient at rank three. -/
theorem joint (hn : threshold ≤ N) (hd : d ≤ 0.1148658) (b : Bool) :
    0.7950966 * (R66A11.rankWeight N 3 + R66A11.rankWeight N 4) +
      (∑ p ∈ active N 4, gain N p d b) ≤
      base d b * ((active N 4).card:ℝ) + slope b * bill N (mark N d) + ordered N d b := by
  have h := sum_le_sum (s := active N 3) (fun _ hp ↦ three hn hp hd b)
  rw [sum_add_distrib,← mul_sum,← R66A11.rankWeight,← mul_sum,
    sum_comm (s := active N 3) (t := R70A01.panel N)] at h
  have hw : (∑ x ∈ R70A01.panel N, ∑ p ∈ active N 3,
      if p ∈ BP03.orderedHits N x then residual N d b x else 0) ≤ ordered N d b := by
    refine sum_le_sum fun x _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (fun _ hp ↦ (mem_filter.mp hp).2))) (le_max_left _ _)
  have hf := sum_le_sum (s := active N 4) (fun _ hp ↦ four hn hp hd b)
  rw [sum_add_distrib,← mul_sum,← R66A11.rankWeight,sum_add_distrib,sum_const,
    nsmul_eq_mul,← mul_sum] at hf
  have hs : R66A13.both N ⊆ V20.survivors N := by
    intro p hp
    have ha : p ∈ BQ19.positive N := (mem_union.mp hp).elim
      R64A06.active_positive R64A06.active_positive
    exact (mem_inter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have ht := sum_le_sum_of_subset_of_nonneg hs fun p _ _ ↦
    Article169.R66A12.row_nonneg N p (mark N d)
  rw [R66A13.split_both,Article169.R66A12.row_sum] at ht
  have hb : 0 ≤ slope b := by cases b <;> norm_num [slope]
  linarith only [h,hw,hf,mul_le_mul_of_nonneg_left ht hb]

#print axioms joint

/-- Choose the anchor intercept and the number of sides before summing. -/
def envelope (N p : ℕ) :=
  ∑ r ∈ start N p,
    min (localBound 0.0765772 (collected N p r (mark N 0.0765772)))
        (localBound 0.1148658 (collected N p r (mark N 0.1148658)))

theorem minimize (hn : threshold ≤ N) :
    0.7950966 * R66A11.rankWeight N 4 +
      0.125 * (∑ p ∈ active N 4, ∑ r ∈ start N p, offset N r) ≤
      ∑ p ∈ active N 4, envelope N p := by
  rw [R66A11.rankWeight,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  rw [envelope,hr,sum_singleton,sum_singleton]
  exact le_min (point hn hp hr (by norm_num)) (point hn hp hr le_rfl)

private theorem project (f : ℕ × ℕ → ℝ)
    (hu : ∀ a b, 0 < f (a,b) → V04.size N b < 0.311545 + 0.089)
    (hf : ∀ x : ℕ × ℕ, x.1 ∈ J12a.band N 0 → mark N d x ≤ f x)
    (hd : d = 0.0765772 ∨ d = 0.1148658) :
    (∑ p ∈ active N 4, envelope N p) ≤
      (0.7950966 - 4*d) * ((active N 4).card:ℝ) + 2 * bill N f := by
  have h := sum_le_sum (s := active N 4) fun p hp ↦ show
      envelope N p ≤ 0.7950966 - 4*d + 2 * Article169.R66A12.row N p f by
    obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
    have ha := (mem_filter.mp (show r ∈ start N p by simp [hr])).1
    have hc : collected N p r (mark N d) ≤ collected N p r f :=
      sum_le_sum fun q _ ↦ max_le_max le_rfl (hf (r,q) ha)
    have he : envelope N p ≤ localBound d (collected N p r (mark N d)) := by
      rw [envelope,hr,sum_singleton]
      rcases hd with h|h
      · rw [h]; exact min_le_left _ _
      · rw [h]; exact min_le_right _ _
    exact (he.trans (min_le_right _ _)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hc.trans (Article169.R70A02.collect_le hp hr f hu)) (by norm_num)))
  have hs : active N 4 ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have ht := sum_le_sum_of_subset_of_nonneg hs fun p _ _ ↦
    Article169.R66A12.row_nonneg N p f
  rw [Article169.R66A12.row_sum] at ht
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  linarith only [h,ht]

open private Article169.R66A12.price_upper from R66A12

theorem rank_four (N : ℕ) :
    (∑ p ∈ active N 4, envelope N p) ≤
      min (0.4887878 * ((active N 4).card:ℝ) + 2 * bill N (balanced N))
          (0.3356334 * ((active N 4).card:ℝ) + 3 * R64A06.bill N 0.089) := by
  have ho (x : ℕ × ℕ) (hx : x.1 ∈ J12a.band N 0) : 0 ≤ offset N x.1 := by
    have h := (band_size hx).1
    unfold ordinary at h
    unfold offset
    linarith only [h]
  have ha := project (N := N) (d := 0.0765772) (balanced N)
    (Article169.R66A12.price_upper N _ le_rfl _ (fun _ ↦ by norm_num))
    (fun x hx ↦ (le_add_of_nonneg_right (mul_nonneg (by norm_num) (ho x hx))).trans
      (endpoints hx).1) (.inl rfl)
  have hb := project (N := N) (d := 0.1148658) (Article169.R66A12.scaled N)
    (Article169.R66A12.scaled_upper N)
    (fun x hx ↦ (le_add_of_nonneg_right (mul_nonneg (by norm_num) (ho x hx))).trans
      (endpoints hx).2) (.inr rfl)
  rw [Article169.R66A12.scaled_eq] at hb
  apply le_min <;> linarith only [ha,hb]

theorem debit (hn : threshold ≤ N) (hd : d ≤ 0.1148658) (b : Bool) :
    0.7950966 * Rank70.debit N ≤
      (base d b - 0.0000000002393) * ((active N 4).card:ℝ) +
        slope b * bill N (mark N d) + ordered N d b := by
  have h := sum_le_sum (s := active N 4) fun p hp ↦ gain_floor N p hp d b
  rw [sum_const,nsmul_eq_mul] at h
  linarith only [Rank70.debit_le hn,h,joint hn hd b]

#print axioms endpoints
#print axioms minimize
#print axioms rank_four
#print axioms debit

/-- Same two marked sums, with a strict decrease even when every row has
the smallest permissible anchor. The exact row saving is in minimize. -/
theorem rank_four_sharp (hn : threshold ≤ N) :
    0.7950966 * R66A11.rankWeight N 4 ≤
      min (0.4887877997607 * ((active N 4).card:ℝ) + 2 * bill N (balanced N))
          (0.3356333997607 * ((active N 4).card:ℝ) + 3 * R64A06.bill N 0.089) := by
  have h := sum_le_sum (s := active N 4) fun p hp ↦ show
      0.0000000002393 ≤ 0.125 * ∑ r ∈ start N p, offset N r by
    obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
    have ha := (start_size (show r ∈ start N p by simp [hr])).1
    unfold ordinary at ha
    rw [hr,sum_singleton,offset]
    linarith only [ha]
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  obtain ⟨ha,hb⟩ := le_min_iff.mp ((minimize hn).trans (rank_four N))
  apply le_min <;> linarith only [ha,hb,h]

#print axioms rank_four_sharp
end Article169.Side75A08
