import Refund74

/-! Use the actual residual exponent of a clean two-side hit. The rank-three
row and the rank-four row are charged on disjoint subsets of the same bill. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.Side75A11
open Finset Sift Base59 Anchor57 R64A07 R66A11 R70A04
open private Article169.R66A12.row Article169.R66A12.row_nonneg
  Article169.R66A12.row_sum Article169.R66A12.single_row
  Article169.R66A12.anchor_lt from R66A12
open private Article169.R70A04.upper Article169.R70A04.four from R70A04
variable {N p : ℕ} {t : ℕ × ℕ}

def anchor (N p : ℕ) (t : ℕ × ℕ) : ℝ :=
  V04.size N (N-p) - (V04.size N t.1 + V04.size N t.2)

def exactPrice (N p : ℕ) (t : ℕ × ℕ) : ℝ :=
  1 - max 0 (589 / 1500 - V04.size N t.1) / (0.178 + anchor N p t)

theorem recover_anchor (hn : threshold ≤ N) (hc : p ∈ Base57.clean N)
    (ht : t ∈ R64A07.pairs N) (hh : hit N t p) :
    ∃ r, start N p = {r} ∧ anchor N p t = V04.size N r ∧
      ordinary ≤ V04.size N r ∧ V04.size N r < R66A12.cap N t := by
  rcases t with ⟨s,q⟩
  obtain ⟨hp,he⟩ := R64A07.recover hn hc ht hh
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have hsq : s < q := (mem_filter.mp ht).2.1
  refine ⟨r,hr,?_,(BM19.start_size (show r ∈ start N p by simp [hr])).1,
    Article169.R66A12.anchor_lt hp hr he hsq⟩
  have h : ∑ a ∈ rest N p, V04.size N a =
      (∑ a ∈ (N-p).primeFactors, V04.size N a) - ∑ a ∈ start N p, V04.size N a :=
    sum_sdiff_eq_sub (BM19.start_subset (BP01.active_data hp).1)
  rw [he,sum_pair hsq.ne,hr,sum_singleton,(BG19.clean_sizes hc).2] at h
  unfold anchor
  dsimp only
  linarith only [h]

private theorem ramp_sum (N s : ℕ) :
    max 0 (589 / 1500 - V04.size N s) = Base57.pay N s + share N s := by
  unfold Base57.pay Base57.y share R66A12.high
  rcases le_total (V04.size N s) 0.2945 with h|h
  · rw [max_eq_right (by linarith only [h] : (0:ℝ) ≤ 589 / 1500 - V04.size N s),
      max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h),
      max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945 / 3 - 0)]
    ring
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h),zero_add]
    congr 1
    ring

private theorem point (hn : threshold ≤ N) (hc : p ∈ Base57.clean N)
    (ht : t ∈ R64A07.pairs N) (hh : hit N t p) :
    BM19.boosted N p / cap N p ≤
      Article169.R66A12.row N p (price N) + exactPrice N p t := by
  rcases t with ⟨s,q⟩
  obtain ⟨hp,he⟩ := R64A07.recover hn hc ht hh
  obtain ⟨r,hr,ha,hl,_⟩ := recover_anchor hn hc ht hh
  have hsq : s < q := (mem_filter.mp ht).2.1
  have hlow : shifted ≤ V04.size N s :=
    (V04.mem_band.mp (mem_product.mp (mem_filter.mp ht).1).1).2.2.1
  have hd : 0 < 0.178 + V04.size N r := by unfold ordinary at hl; linarith only [hl]
  have hw := Article169.R66A12.single_row hp (show r ∈ start N p by simp [hr])
    (show s ∈ rest N p by simp [he]) hlow (price N) (Article169.R70A04.upper N)
  change share N s / (0.178 + V04.size N r) ≤ _ at hw
  have hv := R64A06.active_positive hp
  have hs := (normalized hn hv).2
  rw [slack,ite_eq_left hv,(normalized hn hv).1,he,sum_pair hsq.ne,cap,hr,sum_singleton,
    add_div] at hs
  rw [cap,hr,sum_singleton,exactPrice,ha,ramp_sum,add_div]
  dsimp only
  linarith only [hw,hs,div_nonneg (show 0 ≤ Base57.pay N q from le_max_left _ _) hd.le]

theorem dominates (hn : threshold ≤ N) (hc : p ∈ Base57.clean N)
    (ht : t ∈ R64A07.pairs N) (hh : hit N t p) :
    exactPrice N p t ≤ signedPrice N t := by
  obtain ⟨r,_,ha,hl,hu⟩ := recover_anchor hn hc ht hh
  unfold ordinary at hl
  rw [exactPrice,signedPrice,ha]
  exact sub_le_sub_left (div_le_div_of_nonneg_left (le_max_left _ _)
    (by linarith only [hl]) (by linarith only [hu])) _

/-- The cap is unclipped here. Its excess over the actual exponent is
exactly the logarithmic deficit of the complement. -/
def strip (N : ℕ) (t : ℕ × ℕ) : Prop :=
  V04.size N t.1 ≤ 0.1165 ∧ 0.895 ≤ V04.size N t.1 + V04.size N t.2

private theorem saving {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 0.283) (hx : 3.448 * (0.283 * 0.283) ≤ x) :
    3.448 * (b-a) ≤ x/a - x/b := by
  have hb0 := ha.trans_le hab
  rw [div_sub_div _ _ ha.ne' hb0.ne', le_div_iff₀ (mul_pos ha hb0)]
  have hu := mul_le_mul (hab.trans hb) hb hb0.le (by norm_num)
  have h := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3.448)).trans hx)
    (sub_nonneg.mpr hab)
  linarith only [h]

theorem strip_gain (hn : threshold ≤ N) (hc : p ∈ Base57.clean N)
    (ht : t ∈ R64A07.pairs N) (hh : hit N t p) (hw : strip N t) :
    exactPrice N p t + 3.448 * (1 - V04.size N (N-p)) ≤ signedPrice N t := by
  obtain ⟨r,_,ha,hl,hu⟩ := recover_anchor hn hc ht hh
  unfold ordinary at hl
  have hc' : R66A12.cap N t = 1 - V04.size N t.1 - V04.size N t.2 :=
    min_eq_right (by linarith only [hw.2])
  have he : 1 - V04.size N (N-p) =
      (0.178 + R66A12.cap N t) - (0.178 + anchor N p t) := by
    rw [hc',anchor]
    ring
  have hg := saving (a := 0.178 + anchor N p t) (b := 0.178 + R66A12.cap N t)
    (x := max 0 (589 / 1500 - V04.size N t.1)) (by linarith only [ha,hl])
    (by linarith only [ha,hu])
    (by linarith only [show R66A12.cap N t ≤ 0.105 from min_le_left _ _])
    (le_max_of_le_right (by linarith only [hw.1]))
  rw [he,exactPrice,signedPrice]
  linarith only [hg]

def chosen (N p : ℕ) : Prop :=
  ∃ t ∈ R64A07.pairs N, hit N t p ∧ strip N t

def mass (N : ℕ) : ℝ :=
  ∑ p ∈ active N 3 with chosen N p, (1 - V04.size N (N-p))

def actualPrice (N p : ℕ) : ℝ :=
  ∑ t ∈ R64A07.pairs N, if hit N t p then exactPrice N p t else 0

theorem actual_eq (hn : threshold ≤ N) (hc : p ∈ Base57.clean N)
    (ht : t ∈ R64A07.pairs N) (hh : hit N t p) :
    actualPrice N p = exactPrice N p t := by
  rw [actualPrice,sum_eq_single_of_mem t ht,ite_eq_left hh]
  exact fun u hu hne ↦ ite_eq_right fun hg ↦ hne (unique_pair hn hc hu ht hg hh)

theorem active_envelope (hn : threshold ≤ N) :
    rankWeight N 3 + rankWeight N 4 + Panel74.surplus N + Panel74.unused N ≤
      R66A12.bill N (price N) + ∑ p ∈ active N 3, actualPrice N p := by
  have h := sum_le_sum (s := active N 3) (f := fun p ↦ BM19.boosted N p / cap N p)
    (g := fun p ↦ Article169.R66A12.row N p (price N) + actualPrice N p) (by
      intro p hp
      obtain ⟨hc,t,ht,hh⟩ := select_pair hn hp
      rw [actual_eq hn hc ht hh]
      exact point hn hc ht hh)
  rw [sum_add_distrib,← rankWeight] at h
  have hd := sum_le_sum (s := active N 4) (fun _ hp ↦ Article169.R70A04.four hp)
  rw [sum_add_distrib,← rankWeight] at hd
  have hs : R66A13.both N ⊆ V20.survivors N := by
    intro p hp
    have ha : p ∈ BQ19.positive N := (mem_union.mp hp).elim
      R64A06.active_positive R64A06.active_positive
    exact (mem_inter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have ht : Panel74.unused N = R66A12.bill N (price N) -
      ∑ p ∈ R66A13.both N, Article169.R66A12.row N p (price N) := by
    rw [Panel74.unused,sum_sdiff_eq_sub hs,Article169.R66A12.row_sum]
  rw [R66A13.split_both] at ht
  unfold Panel74.surplus
  linarith only [h,hd,ht]

theorem signed_gain (hn : threshold ≤ N) :
    (∑ p ∈ active N 3, actualPrice N p) + 3.448 * mass N ≤
      R66A12.refund N (signedPrice N) := by
  have h := R66A13.transfer hn (fun t ↦ -signedPrice N t)
    (fun p ↦ -(actualPrice N p + 3.448 *
      (if chosen N p then 1 - V04.size N (N-p) else 0))) (by
      intro p hc t ht hh
      rw [actual_eq hn hc ht hh]
      apply neg_le_neg
      by_cases hs : chosen N p
      · rw [ite_eq_left hs]
        obtain ⟨u,hu,hg,hw⟩ := hs
        exact strip_gain hn hc ht hh ((unique_pair hn hc hu ht hg hh) ▸ hw)
      · rw [ite_eq_right hs,mul_zero,add_zero]
        exact dominates hn hc ht hh)
  simp only [R66A13.rows,neg_mul,sum_neg_distrib,sum_add_distrib,← mul_sum] at h
  rw [mass,sum_filter,R66A12.refund]
  exact neg_le_neg_iff.mp h

theorem joint_gain (hn : threshold ≤ N) :
    rankWeight N 3 + rankWeight N 4 + Panel74.surplus N + Panel74.unused N +
      3.448 * mass N ≤ R66A12.refund N (signedPrice N) + R66A12.bill N (price N) := by
  linarith only [active_envelope hn,signed_gain hn]

theorem mass_pos (h : ∃ p ∈ active N 3, chosen N p) : 0 < mass N := by
  refine sum_pos (fun p hp ↦ ?_) ?_
  · exact sub_pos.mpr (BP19.size_lt_one
      (mem_filter.mp (R64A06.active_positive (mem_filter.mp hp).1)).1)
  · obtain ⟨p,hp,hs⟩ := h
    exact ⟨p,mem_filter.mpr ⟨hp,hs⟩⟩

#print axioms recover_anchor
#print axioms active_envelope
#print axioms strip_gain
#print axioms signed_gain
#print axioms joint_gain
#print axioms mass_pos

/-- On the upper half of the prime range, every selected row saves at
least 2.389 / log N. No density hypothesis for this set is needed. -/
def upperHalf (N : ℕ) := (active N 3).filter fun p ↦ chosen N p ∧ 2 * (N-p) ≤ N

theorem half_gain (hn : threshold ≤ N) :
    ((upperHalf N).card:ℝ) * (2.389 / Real.log N) ≤ 3.448 * mass N := by
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast above hn)
  have hs : upperHalf N ⊆ (active N 3).filter (chosen N) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  rw [← nsmul_eq_mul,← sum_const,mass,mul_sum]
  refine le_trans (b := ∑ p ∈ upperHalf N, 3.448 * (1 - V04.size N (N-p)))
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hs ?_)
  · intro p hp
    obtain ⟨ha,_,hb⟩ := mem_filter.mp hp
    have hp0 : 0 < ((N-p:ℕ):ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (BP01.active_data ha).1
    have hh := Real.log_le_log (show 0 < (2:ℝ) * ((N-p:ℕ):ℝ) by positivity)
      (show (2:ℝ) * ((N-p:ℕ):ℝ) ≤ (N:ℝ) by exact_mod_cast hb)
    rw [Real.log_mul (by norm_num) hp0.ne'] at hh
    unfold V04.size
    rw [div_le_iff₀ hl,mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hl.ne']
    linarith only [hh,Real.log_two_gt_d9]
  · intro p hp _
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (BP19.size_lt_one
      (mem_filter.mp (R64A06.active_positive (mem_filter.mp hp).1)).1).le)

open Charge55

/-- Compare complete alternatives before applying the unused-panel refund once. -/
def residual (N : ℕ) : ℝ := min
  (R66A12.refund N (signedPrice N) - 3.448 * mass N)
  (0.006386817154118 * H N + (41/566) * totalErr N + Panel74.tail N)

theorem short_gain (hn : threshold ≤ N) (he : Even N) :
    0.624396755777243 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 589/2547) * totalErr N + Panel74.surplus N -
      R66A12.bill N (price N) - residual N < ((Band59.short N).card:ℝ) := by
  have h : rankWeight N 3 + rankWeight N 4 + Panel74.surplus N + Panel74.unused N -
      R66A12.bill N (price N) ≤ residual N :=
    le_min (by linarith only [joint_gain hn]) (by linarith only [Panel74.priced hn he])
  linarith only [Count74.short hn he,Rank70.debit_le hn,Refund74.analytic hn he,h]

#print axioms half_gain
#print axioms short_gain

/-- The clean cut also limits the size of the improvement. This bound
applies to the whole exact replacement, including the clipped corner. -/
theorem discount_ceiling (hn : threshold ≤ N) (hc : p ∈ Base57.clean N)
    (ht : t ∈ R64A07.pairs N) (hh : hit N t p) :
    signedPrice N t - exactPrice N p t < 1.85 / 10^13 := by
  obtain ⟨r,_,ha,hl,hu⟩ := recover_anchor hn hc ht hh
  unfold ordinary at hl
  have hlow : shifted ≤ V04.size N t.1 :=
    (V04.mem_band.mp (mem_product.mp (mem_filter.mp ht).1).1).2.2.1
  unfold shifted at hlow
  have hx : max 0 (589 / 1500 - V04.size N t.1) ≤ 0.288 :=
    max_le (by norm_num) (by linarith only [hlow])
  have hg : R66A12.cap N t - anchor N p t < 45 / 10^15 := by
    have hc' : R66A12.cap N t ≤ 1 - V04.size N t.1 - V04.size N t.2 := min_le_right _ _
    have hcut := clean_cut hn hc
    unfold R64A07.err at hcut
    unfold anchor
    linarith only [hc',hcut]
  have h1 : 0.265 ≤ 0.178 + anchor N p t := by linarith only [hl,ha]
  have h2 : 0.265 ≤ 0.178 + R66A12.cap N t := by linarith only [hl,hu]
  have h3 := mul_le_mul h1 h2 (by norm_num) (by linarith only [h1])
  have h4 := mul_le_mul hx hg.le (by linarith only [ha,hu]) (by norm_num)
  have h5 : 0 < 0.178 + anchor N p t := by linarith only [h1]
  have h6 : 0 < 0.178 + R66A12.cap N t := by linarith only [h2]
  rw [signedPrice,exactPrice,sub_sub_sub_cancel_left,div_sub_div _ _ h5.ne' h6.ne',
    div_lt_iff₀ (mul_pos h5 h6)]
  linarith only [h3,h4]

#print axioms discount_ceiling
end Article169.Side75A11
