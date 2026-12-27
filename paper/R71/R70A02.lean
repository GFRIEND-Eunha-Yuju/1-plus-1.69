import Coupled69

/-! A second cover on the same marked-pair support. Among three sides
two lie on one side of the payment threshold. On those two the entire
penalty is controlled by a single side of the product inequality. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.R70A02
open Finset Filter Base59 BM19 Anchor57 R66A12
open private Article169.R66A12.row Article169.R66A12.row_le
  Article169.R66A12.row_sum Article169.R66A12.row_nonneg
  Article169.R66A12.price_upper Article169.R66A12.refund_le
  Article169.R66A12.rebates Article169.R66A12.apart
  Article169.R66A12.positive_subset from R66A12
variable {N p r s t u : ℕ}

def payment (N p : ℕ) := ∑ q ∈ rest N p, Base57.pay N q

def residue (N p r : ℕ) :=
  payment N p - ∑ q ∈ rest N p, overshoot N r q

theorem residue_nonneg (hp : p ∈ active N 4) (hr : start N p = {r}) :
    0 ≤ residue N p r := sub_nonneg.mpr (over_le_pay hp hr)

def collected (N p r : ℕ) (f : ℕ × ℕ → ℝ) :=
  ∑ q ∈ rest N p, max 0 (f (r,q))

private theorem collect_le (hp : p ∈ active N 4) (hr : start N p = {r})
    (f : ℕ × ℕ → ℝ) (hu : ∀ a b, 0 < f (a,b) → V04.size N b < 0.311545 + 0.089) :
    collected N p r f ≤ Article169.R66A12.row N p f := by
  let g := fun x => max 0 (f x)
  have hpanel : panel N g = panel N f := by
    ext x
    simp [panel,g]
  have he : Article169.R66A12.row N p g = Article169.R66A12.row N p f := by
    unfold Article169.R66A12.row
    rw [hpanel]
    refine sum_congr rfl fun x hx => ?_
    rw [show g x = f x from max_eq_right (mem_filter.mp hx).2.le]
  rw [← he]
  exact Article169.R66A12.row_le hp hr g (fun a b h => hu a b (by simpa [g] using h))

private theorem save_eq (hr : start N p = {r}) :
    Candidate64.saving N p = gap N r + payment N p := by
  rw [Candidate64.saving,hr,sum_singleton]
  rfl

private theorem gap_max (hr : start N p = {r}) : gap N r ≤ 0.0121678 := by
  have h := (start_size (show r ∈ start N p by simp [hr])).1
  unfold Sift.ordinary at h
  exact max_le (by norm_num) (by linarith only [h])

/-- Either the two smaller sides pay no overshoot, or the two larger
sides pay no shortfall. In the second case the product controls their
combined overshoot, even if the third side was clipped away. -/
theorem two (hp : p ∈ active N 4) (hr : start N p = {r})
    (d : ℝ) (k : ℕ → ℝ) (hk : 0 ≤ k r ∧ k r ≤ 3) :
    2 * (d - gap N r) - max (k r) (3 - k r) * payment N p ≤
      collected N p r (price N d k) := by
  obtain ⟨s,t,u,he,hst,htu⟩ := BP01.ordered_three (BP01.rest_card hp)
  obtain ⟨_,h₁,h₂,_⟩ := BP02.pointwise hp hr he hst htu
  have ha := (start_size (show r ∈ start N p by simp [hr])).2
  have hm : 0 ≤ payment N p := sum_nonneg fun _ _ => le_max_left _ _
  have ho := over_le_pay hp hr
  change _ ≤ payment N p at ho
  have low : Base57.pay N s + Base57.pay N t ≤ payment N p := by
    unfold payment
    rw [he,sum_insert (by simp [hst.ne,(hst.trans htu).ne]),sum_pair htu.ne]
    linarith only [show 0 ≤ Base57.pay N u from le_max_left _ _]
  have high : overshoot N r t + overshoot N r u ≤ payment N p := by
    rw [he,sum_insert (by simp [hst.ne,(hst.trans htu).ne]),sum_pair htu.ne] at ho
    exact (le_add_of_nonneg_left (show 0 ≤ overshoot N r s from le_max_left _ _)).trans ho
  let f := fun q => price N d k (r,q)
  have pos (q : ℕ) : 0 ≤ max 0 (f q) := le_max_left _ _
  have raw (q : ℕ) : d - gap N r - k r * Base57.pay N q -
      (3-k r) * overshoot N r q ≤ max 0 (f q) := le_max_right _ _
  unfold collected
  rw [he,sum_insert (by simp [hst.ne,(hst.trans htu).ne]),sum_pair htu.ne]
  change _ ≤ max 0 (f s) + (max 0 (f t) + max 0 (f u))
  rcases le_total (V04.size N t) 0.2945 with ht|ht
  · have z (q : ℕ) (hq : V04.size N q ≤ 0.2945) : overshoot N r q = 0 :=
      max_eq_left (by linarith only [ha,hq])
    have hs := raw s
    have ht' := raw t
    rw [z s (h₁.trans ht)] at hs
    rw [z t ht] at ht'
    linarith only [hs,ht',pos u,mul_le_mul_of_nonneg_left low hk.1,
      mul_le_mul_of_nonneg_right (le_max_left (k r) (3-k r)) hm]
  · have z (q : ℕ) (hq : 0.2945 ≤ V04.size N q) : Base57.pay N q = 0 :=
      max_eq_left (sub_nonpos.mpr hq)
    have ht' := raw t
    have hu := raw u
    rw [z t ht] at ht'
    rw [z u (ht.trans h₂)] at hu
    linarith only [ht',hu,pos s,mul_le_mul_of_nonneg_left high (sub_nonneg.mpr hk.2),
      mul_le_mul_of_nonneg_right (le_max_right (k r) (3-k r)) hm]

/-- A second affine inequality for the very same balanced bill. -/
theorem doubled_point (hp : p ∈ active N 4) (hr : start N p = {r}) :
    4 * 0.088745 - gap N r - 3 * Candidate64.saving N p ≤
      2 * collected N p r (balanced N) := by
  have h := two hp hr 0.088745 (fun _ => 1.5) (by norm_num)
  simp only [show max (1.5:ℝ) (3-1.5) = 1.5 by norm_num] at h
  rw [save_eq hr]
  unfold balanced
  linarith only [h]

def anchorGap (N p : ℕ) := ∑ r ∈ start N p, gap N r

theorem doubled (N : ℕ) :
    4 * 0.088745 * ((active N 4).card : ℝ) - (∑ p ∈ active N 4, anchorGap N p) -
      3 * (∑ p ∈ active N 4, Candidate64.saving N p) ≤ 2 * bill N (balanced N) := by
  have h := sum_le_sum (s := active N 4) fun p hp => by
    obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
    have he : anchorGap N p = gap N r := by rw [anchorGap,hr,sum_singleton]
    have hi := doubled_point hp hr
    rw [← he] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (collect_le hp hr (balanced N)
      (Article169.R66A12.price_upper N _ le_rfl _ (fun _ => by norm_num))) (by norm_num))
  have hs : active N 4 ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have ht := sum_le_sum_of_subset_of_nonneg hs fun p _ _ => Article169.R66A12.row_nonneg N p (balanced N)
  rw [Article169.R66A12.row_sum] at ht
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at h
  linarith only [h,ht]

/-- Logarithmic part of the product left after capping each large side.
The anchor determines the common cap. -/
def kept (N r q : ℕ) := min (high N q) (0.1165 - V04.size N r)

private theorem side_identity (ha : V04.size N r < 0.105) (q : ℕ) :
    Base57.pay N q - overshoot N r q = 0.2945 - V04.size N q + kept N r q := by
  unfold Base57.pay Base57.y overshoot kept high
  rcases le_total (V04.size N q) 0.2945 with h|h
  · rw [max_eq_right (by linarith only [h]),max_eq_left (by linarith only [ha,h]),
      max_eq_left (by linarith only [h]),min_eq_left (by linarith only [ha])]
    ring
  rw [max_eq_left (by linarith only [h]),max_eq_right (sub_nonneg.mpr h)]
  rcases le_total (V04.size N q - 0.2945) (0.1165 - V04.size N r) with h'|h'
  · rw [min_eq_left h',max_eq_left (by linarith only [h'])]
    ring
  · rw [min_eq_right h',max_eq_right (by linarith only [h'])]
    ring

/-- Exact product law. The largest side fills the cap if it overshoots.
Then the smaller two capped excesses remain available in full. -/
theorem product_identity (hp : p ∈ active N 4) (hr : start N p = {r})
    (he : rest N p = {s,t,u}) (hst : s < t) (htu : t < u) :
    residue N p r = min (payment N p)
      (1 - V04.size N (N-p) + kept N r s + kept N r t) := by
  have ha := (start_size (show r ∈ start N p by simp [hr])).2
  obtain ⟨_,h₁,h₂,_⟩ := BP02.pointwise hp hr he hst htu
  have hm := BP02.sum_sizes hp hr he hst htu
  have ident : residue N p r =
      1 - V04.size N (N-p) + kept N r s + kept N r t +
        (kept N r u - (0.1165 - V04.size N r)) := by
    unfold residue payment
    rw [← sum_sub_distrib,he,sum_insert (by simp [hst.ne,(hst.trans htu).ne]),
      sum_pair htu.ne,side_identity ha,side_identity ha,side_identity ha]
    linarith only [hm]
  rcases le_total (V04.size N r + V04.size N u) 0.411 with hl|hl
  · have hz (q : ℕ) (hq : V04.size N q ≤ V04.size N u) :
        overshoot N r q = 0 := max_eq_left (by linarith only [hl,hq])
    have hpay : residue N p r = payment N p := by
      rw [residue,he,sum_insert (by simp [hst.ne,(hst.trans htu).ne]),sum_pair htu.ne,
        hz s (h₁.trans h₂),hz t h₂,hz u le_rfl,add_zero,add_zero,sub_zero]
    have hk : kept N r u ≤ 0.1165 - V04.size N r := min_le_right _ _
    exact le_antisymm (le_min hpay.le (by linarith only [ident,hk]))
      ((min_le_left _ _).trans hpay.ge)
  · have hk : kept N r u = 0.1165 - V04.size N r :=
      min_eq_right (le_trans (by linarith only [hl] :
        0.1165 - V04.size N r ≤ V04.size N u - 0.2945) (le_max_right _ _))
    rw [hk,sub_self,add_zero] at ident
    have hpay : residue N p r ≤ payment N p :=
      sub_le_self _ (sum_nonneg fun _ _ => le_max_left _ _)
    exact le_antisymm (le_min hpay ident.le) ((min_le_right _ _).trans ident.ge)

/-- A fixed-size gain on a straddling configuration, independent of N. -/
theorem straddle (hp : p ∈ active N 4) (hr : start N p = {r})
    (he : rest N p = {s,t,u}) (hst : s < t) (htu : t < u)
    (hs : V04.size N s ≤ 0.283) (ht : 0.306 ≤ V04.size N t) :
    0.0115 ≤ residue N p r := by
  have ha := (start_size (show r ∈ start N p by simp [hr])).2
  have hd := BP19.size_lt_one (mem_filter.mp (R64A06.active_positive hp)).1
  have hk : 0.0115 ≤ 0.1165 - V04.size N r := by linarith only [ha]
  have ht' : 0.0115 ≤ kept N r t :=
    le_min (le_trans (by linarith only [ht] : 0.0115 ≤ V04.size N t - 0.2945)
      (le_max_right _ _)) hk
  have hs' : 0 ≤ kept N r s := le_min (le_max_left _ _) (by linarith only [hk])
  rw [product_identity hp hr he hst htu]
  refine le_min ?_ (by linarith only [hd,ht',hs'])
  have hpay : 0.2945 - V04.size N s ≤ Base57.pay N s := le_max_right _ _
  exact le_trans (by linarith only [hpay,hs] : 0.0115 ≤ Base57.pay N s)
    (single_le_sum (f := Base57.pay N) (fun _ _ => le_max_left _ _) (by simp [he]))

def clip (N p r : ℕ) (f : ℕ × ℕ → ℝ) :=
  ∑ q ∈ rest N p, max 0 (-f (r,q))

def bonus (N p : ℕ) (k : ℕ → ℝ) :=
  ∑ r ∈ start N p, ((3-k r) * residue N p r + clip N p r (price N 0.088745 k))

theorem bonus_nonneg (hp : p ∈ active N 4) (k : ℕ → ℝ) (hk : ∀ r, k r ≤ 3) :
    0 ≤ bonus N p k := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  rw [bonus,hr,sum_singleton]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hk r)) (residue_nonneg hp hr))
    (sum_nonneg fun _ _ => le_max_left _ _)

theorem exact_price (hp : p ∈ active N 4) (hr : start N p = {r}) (k : ℕ → ℝ) :
    3 * (0.088745 - Candidate64.saving N p) + bonus N p k =
      collected N p r (price N 0.088745 k) := by
  have hc : (rest N p).card = 3 := BP01.rest_card hp
  have pos (x : ℝ) : max 0 x = x + max 0 (-x) := by
    rcases le_total x 0 with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),add_neg_cancel]
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),add_zero]
  have e (f : ℕ × ℕ → ℝ) : collected N p r f =
      (∑ q ∈ rest N p, f (r,q)) + clip N p r f := by
    rw [collected,clip,← sum_add_distrib]
    exact sum_congr rfl fun q _ => pos _
  rw [e,bonus,hr,sum_singleton,save_eq hr]
  simp only [residue,payment,price,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,
    Nat.cast_ofNat,← mul_sum]
  ring

/-- The original family of slopes, now retaining both product and clipping gains. -/
theorem weighted (N : ℕ) (k : ℕ → ℝ) (hk : ∀ r, 1 ≤ k r ∧ k r ≤ 2) :
    3 * (0.088745 * ((active N 4).card : ℝ) -
      ∑ p ∈ active N 4, Candidate64.saving N p) + (∑ p ∈ active N 4, bonus N p k) ≤
      bill N (price N 0.088745 k) := by
  have hs : active N 4 ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have h := sum_le_sum (s := active N 4) fun p hp => by
    obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
    exact (exact_price hp hr k).le.trans
      (collect_le hp hr _ (Article169.R66A12.price_upper N _ le_rfl k hk))
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ 0.088745] at h
  exact h.trans ((sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => Article169.R66A12.row_nonneg N p _)).trans (Article169.R66A12.row_sum N _).le)

/-- A credit shared by all three old bills, payable even for primes outside
the panel. We keep the product deficit only up to the available residue. -/
def tail (N p : ℕ) :=
  ∑ q ∈ rest N p, max 0 (V04.size N q - 0.400545)

def shared (N p : ℕ) :=
  1.5 * tail N p +
    min (3 * (1 - V04.size N (N-p))) (1.5 * ∑ r ∈ start N p, residue N p r)

theorem shared_floor (hp : p ∈ active N 4) : 1.5 * tail N p ≤ shared N p := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  rw [shared,hr,sum_singleton]
  exact le_add_of_nonneg_right (le_min
    (mul_nonneg (by norm_num) (sub_nonneg.mpr
      (BP19.size_lt_one (mem_filter.mp (R64A06.active_positive hp)).1).le))
    (mul_nonneg (by norm_num) (residue_nonneg hp hr)))

theorem shared_nonneg (hp : p ∈ active N 4) : 0 ≤ shared N p :=
  (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => le_max_left _ _)).trans (shared_floor hp)

open private Article169.R66A12.full_upper Article169.R66A12.high_le
  Article169.R66A12.scaled Article169.R66A12.scaled_upper
  Article169.R66A12.scaled_lower Article169.R66A12.scaled_eq
  Article169.R66A12.balanced_le_scaled from R66A12

private theorem full_collect (hp : p ∈ active N 4) (hr : start N p = {r}) :
    3 * (0.2772 - Candidate64.saving N p) + shared N p ≤ collected N p r (full N) := by
  have hs := (mem_filter.mp (R64A06.active_positive hp)).1
  have h := Candidate64.point hs
  rw [hr,sum_singleton] at h
  have he := BP19.point hs
  rw [(mem_filter.mp hp).2,Nat.cast_ofNat] at he
  have hc : (rest N p).card = 3 := BP01.rest_card hp
  have hm : (∑ q ∈ rest N p, full N (r,q)) + 1.5 * tail N p ≤ collected N p r (full N) := by
    rw [tail,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    have h₁ : V04.size N q - 0.2945 ≤ high N q := le_max_right _ _
    have h₂ : 0 ≤ R64A05.premium N r := le_max_left _ _
    rcases le_total (V04.size N q) 0.400545 with hl|hl
    · rw [max_eq_left (sub_nonpos.mpr hl),mul_zero,add_zero]
      exact le_max_right _ _
    rw [max_eq_right (sub_nonneg.mpr hl)]
    refine le_trans ?_ (le_max_left _ _)
    unfold full
    linarith only [h₁,h₂,hl]
  simp only [full,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat,← mul_sum] at hm
  unfold shared
  linarith only [hm,h,he,Article169.R66A12.high_le N p,
    min_le_left (3 * (1 - V04.size N (N-p))) (1.5 * ∑ r ∈ start N p, residue N p r)]

private theorem tail_side (hr : start N p = {r}) {d : ℝ} (hd : d ≤ 0.1270336) (q : ℕ) :
    price N d (fun _ => 1.5) (r,q) + 1.5 * max 0 (V04.size N q - 0.400545) ≤
      max 0 (price N d (fun _ => 1.5) (r,q)) := by
  rcases le_total (V04.size N q) 0.400545 with hl|hl
  · rw [max_eq_left (sub_nonpos.mpr hl),mul_zero,add_zero]
    exact le_max_right _ _
  rw [max_eq_right (sub_nonneg.mpr hl)]
  refine le_trans ?_ (le_max_left _ _)
  have ha := (start_size (show r ∈ start N p by simp [hr])).1
  unfold Sift.ordinary at ha
  have hg : 0.0992 - V04.size N r ≤ gap N r := le_max_right _ _
  have ho : V04.size N r + V04.size N q - 0.411 ≤ overshoot N r q := le_max_right _ _
  have hz : 0 ≤ Base57.pay N q := le_max_left _ _
  unfold price
  linarith only [hg,ho,hz,ha,hd]

private theorem symmetric_collect (hp : p ∈ active N 4) (hr : start N p = {r})
    {d : ℝ} (hd : d ≤ 0.1270336) :
    3 * (d - Candidate64.saving N p) + shared N p ≤
      collected N p r (price N d (fun _ => 1.5)) := by
  have hm := sum_le_sum (s := rest N p) fun q _ => tail_side hr hd q
  rw [sum_add_distrib,← mul_sum] at hm
  have hi : (∑ q ∈ rest N p, price N d (fun _ => 1.5) (r,q)) =
      3 * (d - Candidate64.saving N p) + 1.5 * residue N p r := by
    have hc : (rest N p).card = 3 := BP01.rest_card hp
    rw [save_eq hr]
    simp only [residue,payment,price,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,
      Nat.cast_ofNat,← mul_sum]
    ring
  rw [hi] at hm
  rw [shared,hr,sum_singleton]
  refine le_trans ?_ hm
  unfold tail
  linarith only [min_le_right (3 * (1 - V04.size N (N-p))) (1.5 * residue N p r)]

/-- Transpose one or two copies of a bill, using the original rank-three
refund exactly once. A pointwise gain is carried on the rank-four side. -/
private theorem transfer (hn : threshold ≤ N) (f w : ℕ × ℕ → ℝ) (d m : ℝ)
    (hm : 1 ≤ m) (g : ℕ → ℝ)
    (hu : ∀ a b, 0 < f (a,b) → V04.size N b < 0.311545 + 0.089)
    (hc : ∀ {p r}, p ∈ active N 4 → start N p = {r} →
      3 * (d - Candidate64.saving N p) + g p ≤ m * collected N p r f)
    (hw : ∀ {p t}, p ∈ Base57.clean N → t ∈ R64A07.pairs N → R64A07.hit N t p →
      w t ≤ Candidate64.saving N p + Article169.R66A12.row N p f / 3) :
    netCost N + (∑ p ∈ active N 4, g p) / 3 ≤
      third N + (0.2772 - d) * ((active N 4).card:ℝ) + m * bill N f / 3 - refund N w := by
  have h₃ := Article169.R66A12.refund_le hn w
    (fun p => Candidate64.saving N p + Article169.R66A12.row N p f / 3) hw
  rw [sum_add_distrib,← sum_div] at h₃
  have h₄ := sum_le_sum (s := active N 4) fun p hp => by
    obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
    exact (hc hp hr).trans (mul_le_mul_of_nonneg_left (collect_le hp hr f hu)
      (zero_le_one.trans hm))
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h₄
  have hs : active N 3 ∪ active N 4 ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (mem_filter.mp (mem_filter.mp (Article169.R66A12.positive_subset N hp)).1).1).1
  have ht := sum_le_sum_of_subset_of_nonneg hs fun p _ _ => Article169.R66A12.row_nonneg N p f
  rw [sum_union (Article169.R66A12.apart N),Article169.R66A12.row_sum] at ht
  have hpos := sum_nonneg (s := active N 3) fun p _ => Article169.R66A12.row_nonneg N p f
  unfold netCost third
  rw [← R64A07.sieve_eq hn]
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left ht (zero_le_one.trans hm),
    mul_le_mul_of_nonneg_right hm hpos]

theorem improved (hn : threshold ≤ N) :
    netCost N + (∑ p ∈ active N 4, shared N p) / 3 ≤ R66A12.cost N := by
  apply le_min
  · have h := transfer hn (full N) (rebateFull N) 0.2772 1 le_rfl (shared N)
      (Article169.R66A12.full_upper N) (fun hp hr => by rw [one_mul]; exact full_collect hp hr)
      (fun hc ht hh => (Article169.R66A12.rebates hn hc ht hh).1)
    simpa only [sub_self,zero_mul,add_zero,one_mul,fullCost] using h
  apply le_min
  · have h := transfer hn (balanced N) (rebateBalanced N) 0.088745 1 le_rfl (shared N)
      (Article169.R66A12.price_upper N _ le_rfl _ (fun _ => by norm_num))
      (fun hp hr => by rw [one_mul]; exact symmetric_collect hp hr (by norm_num))
      (fun hc ht hh => (Article169.R66A12.rebates hn hc ht hh).2)
    unfold balancedCost
    linarith only [h]
  · have h := transfer hn (Article169.R66A12.scaled N) (rebateBalanced N)
      0.1270336 1 le_rfl (shared N) (Article169.R66A12.scaled_upper N)
      (fun {p r} hp hr => by
        rw [one_mul]
        refine (symmetric_collect hp hr le_rfl).trans ?_
        have ha := (mem_filter.mp (show r ∈ start N p by simp [hr])).1
        exact sum_le_sum fun q _ => max_le_max le_rfl
          (Article169.R66A12.scaled_lower (x := (r,q)) ha))
      (fun {p t} hc ht hh => by linarith only [(Article169.R66A12.rebates hn hc ht hh).2,
        Article169.R66A12.balanced_le_scaled N p])
    rw [Article169.R66A12.scaled_eq] at h
    unfold scaledCost
    linarith only [h]

def bonuses (N : ℕ) := ∑ p ∈ active N 4, bonus N p (fun _ => 1.5)

/-- A straddling row earns at least 0.00575 in the balanced cost. -/
theorem straddle_bonus (hp : p ∈ active N 4) (hr : start N p = {r})
    (he : rest N p = {s,t,u}) (hst : s < t) (htu : t < u)
    (hs : V04.size N s ≤ 0.283) (ht : 0.306 ≤ V04.size N t) :
    0.01725 ≤ bonus N p (fun _ => 1.5) := by
  rw [bonus,hr,sum_singleton]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => le_max_left _ _)
  linarith only [straddle hp hr he hst htu hs ht]

/-- Three competing upper bounds. The last two reuse precisely the same
balanced bill and refund. No disjointness between these alternatives is assumed. -/
def reduced (N : ℕ) :=
  min (R66A12.cost N - (∑ p ∈ active N 4, shared N p) / 3)
    (balancedCost N - max (bonuses N) (0.088745 * ((active N 4).card:ℝ) -
      (∑ p ∈ active N 4, anchorGap N p) - bill N (balanced N)) / 3)

theorem net_reduced (hn : threshold ≤ N) : netCost N ≤ reduced N := by
  refine le_min (le_sub_iff_add_le.mpr (improved hn)) ?_
  have h₁ := transfer hn (balanced N) (rebateBalanced N) 0.088745 1 le_rfl
    (fun p => bonus N p (fun _ => 1.5))
    (Article169.R66A12.price_upper N _ le_rfl _ (fun _ => by norm_num))
    (fun hp hr => by rw [one_mul]; exact (exact_price hp hr _).le)
    (fun hc ht hh => (Article169.R66A12.rebates hn hc ht hh).2)
  have h₂ := transfer hn (balanced N) (rebateBalanced N) (4 * 0.088745 / 3) 2
    (by norm_num) (fun p => -anchorGap N p)
    (Article169.R66A12.price_upper N _ le_rfl _ (fun _ => by norm_num))
    (fun {p r} hp hr => by
      rw [anchorGap,hr,sum_singleton]
      linarith only [doubled_point hp hr])
    (fun hc ht hh => (Article169.R66A12.rebates hn hc ht hh).2)
  rw [sum_neg_distrib] at h₂
  unfold balancedCost bonuses
  rcases max_choice (∑ p ∈ active N 4, bonus N p (fun _ => 1.5))
    (0.088745 * ((active N 4).card:ℝ) - (∑ p ∈ active N 4, anchorGap N p) -
      bill N (balanced N)) with h|h <;> rw [h] <;> linarith only [h₁,h₂]

theorem reduction (N : ℕ) :
    reduced N + (∑ p ∈ active N 4, tail N p) / 2 ≤ R66A12.cost N := by
  have h := sum_le_sum (s := active N 4) fun p hp => shared_floor hp
  rw [← mul_sum] at h
  have hm : reduced N ≤ R66A12.cost N - (∑ p ∈ active N 4, shared N p) / 3 :=
    min_le_left _ _
  linarith only [hm,h]

theorem balance (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.1633830047731650245 * H N + BP19.tailLoss N +
      BP19.clippedLoss N 3 + BP19.clippedLoss N 4 <
    0.2772 * (D b170 N : ℝ) + reduced N := by
  have hs := sum_le_sum_of_subset_of_nonneg (Article169.R66A12.positive_subset N)
    (fun p _ _ => Candidate64.saving_nonneg N p)
  rw [sum_union (Article169.R66A12.apart N)] at hs
  have hd : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  have h := net_reduced hn
  unfold netCost at h
  linarith only [h,hs,hd,BQ19.support_card hn,Candidate64.retained hn he hb]

/-- Conversion to the normalized charge used in the coupled sieve.
A small anchor loses exactly its gap. For a premium anchor retain 93.65%
of every payment by comparing the endpoint denominators. -/
private theorem normalize (hn : threshold ≤ N) (hp : p ∈ active N 4)
    (hr : start N p = {r}) :
    0.7950966 * (boosted N p / R66A11.cap N p) + 0.9365 * bonus N p (fun _ => 1.5) ≤
        0.565365 + collected N p r (balanced N) ∧
    0.7950966 * (boosted N p / R66A11.cap N p) ≤
        0.4887878 + 2 * collected N p r (balanced N) := by
  have hpos := R64A06.active_positive hp
  have h := R66A11.normalized hn hpos
  obtain ⟨hl,hu⟩ := start_size (show r ∈ start N p by simp [hr])
  unfold Sift.ordinary at hl
  have he : R66A11.cap N p = 0.178 + V04.size N r := by
    rw [R66A11.cap,hr,sum_singleton]
  have lo : 0.2650322 ≤ R66A11.cap N p := by linarith only [he,hl]
  have hi : R66A11.cap N p ≤ 0.283 := by linarith only [he,hu]
  have hc : 0 < R66A11.cap N p := by linarith only [lo]
  have hpay : 0 ≤ payment N p := sum_nonneg fun _ _ => le_max_left _ _
  have hv : 0 ≤ boosted N p / R66A11.cap N p :=
    div_nonneg (mem_filter.mp hpos).2.le hc.le
  have hrel : (1 - boosted N p / R66A11.cap N p) * R66A11.cap N p = payment N p := by
    have h' := h.2
    rw [R66A11.slack,ite_eq_left hpos,h.1] at h'
    exact (eq_div_iff hc.ne').mp h'
  have hb := exact_price hp hr (fun _ => 1.5)
  change _ = collected N p r (balanced N) at hb
  have hd := doubled_point hp hr
  rw [save_eq hr] at hb hd
  have hz := bonus_nonneg hp (fun _ => 1.5) (fun _ => by norm_num)
  have hm : 0 ≤ collected N p r (balanced N) :=
    sum_nonneg fun _ _ => le_max_left _ _
  rcases le_total (V04.size N r) 0.0992 with hs|hs
  · have hg : gap N r = 0.0992 - V04.size N r := max_eq_right (sub_nonneg.mpr hs)
    have ha := mul_le_mul_of_nonneg_right lo hv
    constructor <;> linarith only [ha,hrel,he,hg,hb,hd,hz,gap_max hr]
  · have hg : gap N r = 0 := max_eq_left (sub_nonpos.mpr hs)
    have hw : 0 ≤ 1 - boosted N p / R66A11.cap N p :=
      nonneg_of_mul_nonneg_left (hrel.ge.trans' hpay) hc
    have ht := mul_le_mul_of_nonneg_left hi hw
    constructor <;> linarith only [ht,hrel,hg,hb,hd,hz,hm,hw]

theorem rank_four (hn : threshold ≤ N) :
    0.7950966 * R66A11.rankWeight N 4 ≤
      min (0.565365 * ((active N 4).card:ℝ) + bill N (balanced N) - 0.9365 * bonuses N)
          (0.4887878 * ((active N 4).card:ℝ) + 2 * bill N (balanced N)) := by
  have hs : active N 4 ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have ht := sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    Article169.R66A12.row_nonneg N p (balanced N)
  rw [Article169.R66A12.row_sum] at ht
  have per (p : ℕ) (hp : p ∈ active N 4) :
      0.7950966 * (boosted N p / R66A11.cap N p) + 0.9365 * bonus N p (fun _ => 1.5) ≤
        0.565365 + Article169.R66A12.row N p (balanced N) ∧
      0.7950966 * (boosted N p / R66A11.cap N p) ≤
        0.4887878 + 2 * Article169.R66A12.row N p (balanced N) := by
    obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
    have h := collect_le hp hr (balanced N)
      (Article169.R66A12.price_upper N _ le_rfl _ (fun _ => by norm_num))
    obtain ⟨h₁,h₂⟩ := normalize hn hp hr
    constructor <;> linarith only [h₁,h₂,h]
  have h₁ := sum_le_sum (s := active N 4) fun p hp => (per p hp).1
  have h₂ := sum_le_sum (s := active N 4) fun p hp => (per p hp).2
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h₁ h₂
  unfold R66A11.rankWeight bonuses
  apply le_min <;> linarith only [h₁,h₂,ht]

def far (N : ℕ) :=
  (active N 4).filter fun p => ∃ q ∈ rest N p, 0.42 ≤ V04.size N q

/-- Each row with a side of exponent at least 0.42 saves at least
0.0097275 even against the minimum of all three original costs. -/
theorem far_discount (N : ℕ) :
    reduced N + 0.0097275 * ((far N).card:ℝ) ≤ R66A12.cost N := by
  have h := sum_le_sum (s := far N) (f := fun _ => (0.019455:ℝ)) (g := tail N)
    fun p hp => by
      obtain ⟨q,hq,hh⟩ := (mem_filter.mp hp).2
      refine le_trans ?_ (single_le_sum (f := fun q => max 0 (V04.size N q - 0.400545))
        (fun _ _ => le_max_left _ _) hq)
      exact le_trans (by linarith only [hh] : 0.019455 ≤ V04.size N q - 0.400545)
        (le_max_right _ _)
  rw [sum_const,nsmul_eq_mul] at h
  have hs : far N ⊆ active N 4 := filter_subset _ _
  have hl := sum_le_sum_of_subset_of_nonneg (f := tail N) hs
    fun p _ _ => sum_nonneg fun _ _ => le_max_left _ _
  linarith only [h,hl,reduction N]

def fourBudget (N : ℕ) :=
  min ((active N 4).card:ℝ)
    (min (0.565365 * ((active N 4).card:ℝ) + bill N (balanced N) - 0.9365 * bonuses N)
      (0.4887878 * ((active N 4).card:ℝ) + 2 * bill N (balanced N)) / 0.7950966)

def panelCharge (N : ℕ) :=
  R66A11.rankWeight N 3 + fourBudget N - Finish67.spill N

theorem panel_charge (hn : threshold ≤ N) : Finish67.charge N ≤ panelCharge N := by
  have h : R66A11.rankWeight N 4 ≤ fourBudget N :=
    le_min (R66A11.rankWeight_le_card hn 4) ((le_div_iff₀ (by norm_num :
      (0:ℝ) < 0.7950966)).mpr (by rw [mul_comm]; exact rank_four hn))
  unfold Finish67.charge panelCharge
  linarith only [h]

/-- Pointwise and unconditional, with the existing distribution error explicit. -/
theorem coupled (hn : threshold ≤ N) (he : Even N) :
    0.608264787976765 * H N - 196.8 * Charge55.totalErr N - panelCharge N <
      (D b170 N:ℝ) := by
  have hd : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  linarith only [Coupled69.short_lower hn he,panel_charge hn,hd]

/-- Both numerical tests must fail at a counterexample. In the first
test the normalized fourth rank has been eliminated. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hf : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.608261348718765 * H N < panelCharge N + 196.8 * Charge55.totalErr N ∧
    0.1633820514108474245 * H N + BP19.tailLoss N + BP19.clippedLoss N 3 +
      BP19.clippedLoss N 4 < reduced N ∧
    0.1633820514108474245 * H N + BP19.tailLoss N + BP19.clippedLoss N 3 +
      BP19.clippedLoss N 4 + 0.0097275 * ((far N).card:ℝ) < R66A12.cost N := by
  exact ⟨by linarith only [hf,coupled hn he],by linarith only [hf,balance hn he hb],
    by linarith only [hf,balance hn he hb,far_discount N]⟩

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.608264787976764 * H N - panelCharge N < (D b170 N:ℝ) ∧
    0.1633830047731650245 * H N + BP19.tailLoss N + BP19.clippedLoss N 3 +
      BP19.clippedLoss N 4 < 0.2772 * (D b170 N:ℝ) + reduced N ∧
    reduced N + 0.0097275 * ((far N).card:ℝ) ≤ R66A12.cost N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨by linarith only [coupled hn he,Band55.small_error hn hb,P13.hpos (above hn)],
    balance hn he hb,far_discount N⟩

#print axioms two
#print axioms doubled
#print axioms product_identity
#print axioms straddle_bonus
#print axioms exact_price
#print axioms weighted
#print axioms improved
#print axioms net_reduced
#print axioms reduction
#print axioms balance
#print axioms rank_four
#print axioms far_discount
#print axioms coupled
#print axioms obstruction
#print axioms eventual
end Article169.R70A02
