import Finish64
import Route56.E08

/-! Rank three, counted once by the two primes outside the anchor band.
All estimates with totalErr are pointwise above threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3400000
open scoped Classical
namespace Article169.R66A13
open Finset Filter Sift V04 Base59 Base60 R64A07 Charge55
variable {N p s q : ℕ}

/-- The row sum uses only the product sieve and the two visible exponents. -/
def rows (N : ℕ) (f : ℕ × ℕ → ℝ) : ℝ :=
  ∑ t ∈ pairs N, f t * restricted N ordinary (window N t) (t.1 * t.2)

theorem rows_one (hn : threshold ≤ N) :
    rows N (fun _ ↦ 1) = ((active N 3).card : ℝ) := by
  simp only [rows, one_mul, sieve_eq hn]

/-- Transfer a comparison on each nonempty row, including signed weights. -/
theorem transfer (hn : threshold ≤ N) (f : ℕ × ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ p ∈ Base57.clean N, ∀ t ∈ pairs N, hit N t p → f t ≤ g p) :
    rows N f ≤ ∑ p ∈ active N 3, g p := by
  have e : rows N f =
      ∑ t ∈ pairs N, ∑ p ∈ Base57.clean N, if hit N t p then f t else 0 := by
    refine sum_congr rfl fun t ht ↦ ?_
    rw [← row_eq hn ht, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [e, sum_comm, active_eq hn, filtered, sum_filter]
  refine sum_le_sum fun p hp ↦ ?_
  by_cases hex : ∃ t ∈ pairs N, hit N t p
  · rw [ite_eq_left hex]
    obtain ⟨t, ht, hh⟩ := hex
    rw [sum_eq_single_of_mem t ht, ite_eq_left hh]
    · exact h p hp t ht hh
    · exact fun u hu hne ↦ ite_eq_right fun hg ↦ hne (unique_pair hn hp hu ht hg hh)
  · rw [ite_eq_right hex, sum_eq_zero fun t ht ↦
      ite_eq_right (fun hh ↦ hex ⟨t, ht, hh⟩)]

private theorem sub_single (N : ℕ) : active N 3 ⊆ single N :=
  fun _ hp ↦ (mem_filter.mp (R64A06.active_positive hp)).1

private theorem sub_pool (N : ℕ) : single N ⊆ V20.survivors N :=
  fun _ hp ↦ (mem_inter.mp (mem_filter.mp hp).1).1

/-- The top side is above both the early band and the entire debit interval. -/
theorem high (ht : (s,q) ∈ pairs N) : 0.44749999999997 < size N q := by
  have hq := (mem_band.mp (mem_product.mp (mem_filter.mp ht).1).2).2.2.1
  change lower / 2 ≤ size N q at hq
  exact lt_of_lt_of_le (by norm_num [lower, err, shifted]) hq

/-- Only the smaller side can carry a mark from bands 1 and 2. -/
theorem off_small (hn : threshold ≤ N) (hc : p ∈ Base57.clean N)
    (ht : (s,q) ∈ pairs N) (hh : hit N (s,q) p) :
    off N p ⊆ {s} := by
  intro r hr
  have h := BQ03.off_subset_rest (mem_inter.mp hc).1 hr
  rw [(recover hn hc ht hh).2, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · exact mem_singleton_self _
  · linarith only [BQ03.off_size hr, high ht]

/-- Retain the entire unused single-anchor population in the raw count. -/
theorem count_explicit (hn : threshold ≤ N) (he : Even N) :
    ((active N 3).card : ℝ) + ((single N \ active N 3).card : ℝ) ≤
      2.069232536443 * H N + 18 * totalErr N := by
  have hs := sub_single N
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  linarith only [Window59.isolate hn, Window59.upper_first hn he,
    BP08.explicit_lower hn he, BP17.explicit000 hn he]

/-- Upper corner in the smaller prime coordinate, including the endpoint. -/
def tail (N : ℕ) (t : ℕ × ℕ) : ℝ := if 0.1345 ≤ size N t.1 then 1 else 0

theorem tail_unmarked (hn : threshold ≤ N) :
    rows N (tail N) ≤ ∑ p ∈ single N, if b N p = 0 then (1:ℝ) else 0 := by
  refine le_trans (transfer hn _ (fun p ↦ if b N p = 0 then 1 else 0) ?_)
    (sum_le_sum_of_subset_of_nonneg (sub_single N) fun _ _ _ ↦ by split <;> norm_num)
  rintro p hc ⟨s,q⟩ ht hh
  by_cases hs : 0.1345 ≤ size N s
  · have hz : off N p = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_
      have he := mem_singleton.mp (off_small hn hc ht hh hr)
      exact hs.not_gt (he ▸ BQ03.off_size hr)
    rw [BQ01.card (mem_inter.mp hc).1, hz, card_empty]
    simp [tail, hs]
  · simp [tail, hs]
    split <;> norm_num

private theorem coll (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ single N, ((b N p).choose 2 : ℝ)) ≤
      0.139706482716 * H N + 3 * totalErr N := by
  refine le_trans ?_ (BQ14.side_explicit hn he)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sub_pool N) fun _ _ _ ↦ by positivity)
  exact sum_le_sum fun p hp ↦ by rw [a, (mem_filter.mp hp).2, Nat.cast_one, one_mul]

private theorem hits (hn : threshold ≤ N) (he : Even N) :
    0.349504333776 * H N + BQ14.correction N ≤
      hitsOne N + 9 * totalErr N + 22 * (H N / 10^150) := by
  linarith only [BQ14.corrected hn, BQ17.missed_explicit hn he,
    BQ13.mixed_eq N, BQ11.explicit_lower hn he]

private theorem single_explicit (hn : threshold ≤ N) (he : Even N) :
    ((single N).card : ℝ) ≤ 2.069232536443 * H N + 18 * totalErr N := by
  linarith only [Window59.isolate hn, Window59.upper_first hn he,
    BP08.explicit_lower hn he, BP17.explicit000 hn he]

theorem tail_explicit (hn : threshold ≤ N) (he : Even N) :
    rows N (tail N) + BQ14.correction N ≤
      1.859434685383 * H N + 30 * totalErr N + 22 * (H N / 10^150) := by
  have point (k : ℕ) :
      (if k = 0 then (1:ℝ) else 0) + k ≤ 1 + (k.choose 2 : ℝ) := by
    cases k with
    | zero => norm_num
    | succ k =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_succ]
      linarith only [Nat.cast_nonneg (α := ℝ) (k.choose 2)]
  have h := sum_le_sum (s := single N) fun p _ ↦ point (b N p)
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← hitsOne] at h
  linarith only [h, tail_unmarked hn, coll hn he, hits hn he, single_explicit hn he]

#print axioms count_explicit
#print axioms tail_explicit

/-- The active contribution after preserving Candidate64's saving. -/
def net (N p : ℕ) : ℝ := 0.2772 - Candidate64.saving N p

/-- The smaller side pays in full. The other debit is determined by the
diagonal coordinate, to within 45 / 10^15 per point. -/
def price (N : ℕ) (t : ℕ × ℕ) : ℝ :=
  0.2772 - (max 0 (size N t.1 + size N t.2 - 0.9008) + Base57.pay N t.1)

/-- The price is strictly positive even at the worst allowed corner. -/
theorem price_range (ht : (s,q) ∈ pairs N) :
    0.075532 < price N (s,q) ∧ price N (s,q) ≤ 0.2772 := by
  have hs := (mem_band.mp (mem_product.mp (mem_filter.mp ht).1).1).2.2.1
  have hu := (mem_filter.mp ht).2.2.2
  change shifted ≤ size N s at hs
  change size N s + size N q < upper at hu
  unfold shifted at hs
  unfold upper ordinary at hu
  simp only [price, Base57.pay, Base57.y]
  constructor
  · have ha : max 0 (size N s + size N q - 0.9008) < 0.012168 :=
      max_lt (by norm_num) (by linarith only [hu])
    have hb : max 0 (0.2945 - size N s) ≤ 0.1895 :=
      max_le (by norm_num) (by linarith only [hs])
    linarith only [ha,hb]
  · exact sub_le_self _ (add_nonneg (le_max_left _ _) (le_max_left _ _))

theorem price_point (hn : threshold ≤ N) (hc : p ∈ Base57.clean N)
    (ht : (s,q) ∈ pairs N) (hh : hit N (s,q) p) :
    net N p ≤ price N (s,q) ∧ price N (s,q) ≤ net N p + err := by
  obtain ⟨ha, hr⟩ := recover hn hc ht hh
  have hp := sub_single N ha
  have hne : s ≠ q := (show s < q from (mem_filter.mp ht).2.1).ne
  have hz : Base57.pay N q = 0 := max_eq_left (by
    unfold Base57.y
    linarith only [high ht])
  obtain ⟨r, he⟩ := card_eq_one.mp (mem_filter.mp hp).2
  obtain ⟨_, hx, hu⟩ := BQ18.exponents hp
  rw [BN19.anchorSum, he, sum_singleton, hr, sum_pair hne] at hx
  have hl := clean_cut hn hc
  have h₁ : max 0 (size N s + size N q - 0.9008) ≤ max 0 (0.0992 - size N r) :=
    max_le_max le_rfl (by linarith only [hx, hu])
  have h₂ : max 0 (0.0992 - size N r) ≤ max 0 (size N s + size N q - 0.9008) + err := by
    refine max_le ?_ ?_
    · exact add_nonneg (le_max_left _ _) (by norm_num [err])
    · linarith only [hx, hl, le_max_right (0:ℝ) (size N s + size N q - 0.9008)]
  rw [net, Candidate64.saving, he, sum_singleton, hr, sum_pair hne, hz, add_zero]
  simp only [price]
  constructor <;> linarith only [h₁,h₂]

/-- Two-sided reduction to the existing product-window sieve, without a quotient test. -/
theorem price_sandwich (hn : threshold ≤ N) :
    (∑ p ∈ active N 3, net N p) ≤ rows N (price N) ∧
    rows N (price N) ≤ (∑ p ∈ active N 3, net N p) + err * ((active N 3).card : ℝ) := by
  constructor
  · have h := transfer hn (fun t ↦ -price N t) (fun p ↦ -net N p)
      (fun _ hc ⟨_,_⟩ ht hh ↦ neg_le_neg (price_point hn hc ht hh).1)
    simp only [rows, neg_mul, sum_neg_distrib, neg_le_neg_iff] at h
    exact h
  · have h := transfer hn (price N) (fun p ↦ net N p + err)
      (fun _ hc ⟨_,_⟩ ht hh ↦ (price_point hn hc ht hh).2)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm _ err] at h
    exact h

/-- Every non-anchor factor below the early cutoff is charged its actual deficit. -/
def gap (N p : ℕ) : ℝ := ∑ q ∈ off N p, (0.1345 - size N q)

def gain (N p : ℕ) : ℝ := ∑ r ∈ Anchor57.start N p, (0.105 - size N r)

/-- Cost of two marks plus the largest possible anchor gap minus 0.283,
rounded up. This correction is only needed away from rank three. -/
def margin (N p : ℕ) : ℝ :=
  0.283 - gain N p - 0.16 * b N p - gap N p + 0.1139678 * ((b N p).choose 2 : ℝ)

private theorem gain_eq (hp : p ∈ single N) :
    gain N p = 0.105 - BN19.anchorSum N p := by
  rw [gain, sum_sub_distrib, sum_const, nsmul_eq_mul, (mem_filter.mp hp).2,
    Nat.cast_one, one_mul, BN19.anchorSum]

private theorem envelope (k : ℕ) :
    0.105 - 100/1149 + 0.1895 * (k:ℝ) ≤ 0.283 + 0.1139678 * (k.choose 2 : ℝ) := by
  by_cases hk : k < 3
  · interval_cases k <;> norm_num [Nat.choose]
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast (le_of_not_gt hk)
  rw [Nat.cast_choose_two]
  nlinarith only [sq_nonneg ((k:ℝ)-3), hk']

theorem margin_nonneg (hp : p ∈ single N) : 0 ≤ margin N p := by
  have hv := sub_pool N hp
  have h : gap N p ≤ 0.0295 * (b N p : ℝ) := by
    rw [BQ01.card hv, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ hq ↦ by
      linarith only [BQ18.side_floor hp (BQ03.off_subset_rest hv hq)]
  rw [margin, gain_eq hp]
  linarith only [h, envelope (b N p), (BQ18.anchor_range hp).1]

theorem net_le_margin (hp : p ∈ single N) : net N p ≤ margin N p := by
  have hv := sub_pool N hp
  have h : 0.16 * (b N p : ℝ) + gap N p ≤ ∑ q ∈ rest N p, Base57.pay N q := by
    rw [BQ01.card hv, mul_comm, ← nsmul_eq_mul, ← sum_const, gap, ← sum_add_distrib]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (BQ03.off_subset_rest hv)
      fun _ _ _ ↦ le_max_left _ _)
    exact sum_le_sum fun q _ ↦ le_trans (by linarith : (0.16:ℝ) + (0.1345 - size N q) ≤
      0.2945 - size N q) (le_max_right _ _)
  have hw := BQ18.side_weight hp
  change BM19.boosted N p + 0.2945 = 0.4725 + BN19.anchorSum N p -
    ∑ q ∈ rest N p, Base57.pay N q at hw
  have hv' : 0 ≤ ∑ r ∈ Anchor57.start N p, R64A05.premium N r :=
    sum_nonneg fun _ _ ↦ le_max_left _ _
  rw [net, margin, gain_eq hp]
  linarith only [Candidate64.point hp, h, hw, hv',
    Nat.cast_nonneg (α := ℝ) ((b N p).choose 2)]

theorem no_collision (hn : threshold ≤ N) (hp : p ∈ active N 3) : b N p ≤ 1 := by
  obtain ⟨hc, ⟨s,q⟩, ht, hh⟩ := select_pair hn hp
  rw [BQ01.card (mem_inter.mp hc).1]
  exact (card_le_card (off_small hn hc ht hh)).trans (card_singleton s).le

#print axioms price_sandwich
#print axioms margin_nonneg
#print axioms no_collision

/-- The gain estimate with the discrepancy term exposed, before using any uniformity. -/
theorem gain_explicit (hn : threshold ≤ N) (he : Even N) :
    0.0178539966001 * H N ≤ logGain N + 0.162 * totalErr N + 0.036 * (H N / 10^150) := by
  have hw := BN10.weighted_lower hn he (fun r ↦ 0.105 - size N r)
    (by norm_num : (0:ℝ) ≤ 0.018) (fun _ hr ↦ by
      obtain ⟨hl,hu⟩ := BM19.band_size hr
      unfold ordinary at hl
      constructor <;> linarith only [hl,hu])
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  linarith only [hw, mul_le_mul_of_nonneg_left (Gross60.complement hn)
    (by positivity : 0 ≤ BE11.base N * 0.99415057), AnchorPrice57.scale hn he,
    BQ10.explicit_error hn he, P13.hpos (above hn)]

theorem margin_explicit (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ single N, margin N p) + 0.16 * BQ14.correction N ≤
      0.52270373776 * H N + 8.6579034 * totalErr N + 6.436 * (H N / 10^150) := by
  have heq : (∑ p ∈ single N, margin N p) =
      0.283 * ((single N).card : ℝ) - logGain N - 0.16 * hitsOne N -
      Side60.centre N + 0.1139678 * (∑ p ∈ single N, ((b N p).choose 2 : ℝ)) := by
    unfold margin gain logGain hitsOne gap Side60.centre
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  linarith only [heq, gain_explicit hn he, single_explicit hn he, hits hn he,
    R64A04.centre_explicit hn he, coll hn he, P13.hpos (above hn)]

def both (N : ℕ) := active N 3 ∪ active N 4

theorem split_both (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ both N, f p = (∑ p ∈ active N 3, f p) + ∑ p ∈ active N 4, f p := by
  apply sum_union
  refine disjoint_left.mpr fun p h₃ h₄ ↦ ?_
  exact (by decide : (3:ℕ) ≠ 4) ((mem_filter.mp h₃).2.symm.trans (mem_filter.mp h₄).2)

private theorem both_pos (N : ℕ) : both N ⊆ BQ19.positive N :=
  union_subset (fun _ hp ↦ R64A06.active_positive hp) (fun _ hp ↦ R64A06.active_positive hp)

private theorem both_single (N : ℕ) : both N ⊆ single N :=
  fun _ hp ↦ (mem_filter.mp (both_pos N hp)).1

/-- The margin unused outside ranks 3 and 4, and the exact overpayment inside.
All these terms are nonnegative, including at negative boosted weights. -/
def reserve (N : ℕ) : ℝ :=
  (∑ p ∈ single N \ both N, margin N p) +
    (∑ p ∈ both N, (margin N p - net N p)) + 0.16 * BQ14.correction N

theorem reserve_nonneg (N : ℕ) : 0 ≤ reserve N :=
  add_nonneg (add_nonneg
    (sum_nonneg fun _ hp ↦ margin_nonneg (mem_sdiff.mp hp).1)
    (sum_nonneg fun _ hp ↦ sub_nonneg.mpr (net_le_margin (both_single N hp))))
    (mul_nonneg (by norm_num) (BQ14.correction_nonneg N))

theorem reserve_identity (N : ℕ) :
    (∑ p ∈ active N 3, net N p) + (∑ p ∈ active N 4, net N p) + reserve N =
      (∑ p ∈ single N, margin N p) + 0.16 * BQ14.correction N := by
  rw [reserve, sum_sdiff_eq_sub (both_single N), sum_sub_distrib, ← split_both N]
  ring

/-- The projected rank-three price and the exact rank-four net share one bound. -/
theorem weighted_explicit (hn : threshold ≤ N) (he : Even N) :
    rows N (price N) + (∑ p ∈ active N 4, net N p) + reserve N ≤
      0.52270373776 * H N + 8.6579034 * totalErr N + 6.436 * (H N / 10^150) +
        err * ((active N 3).card : ℝ) := by
  linarith only [(price_sandwich hn).2, reserve_identity N, margin_explicit hn he]

/-- All the bounds in this statement hold simultaneously. -/
theorem bounds (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    ((active N 3).card : ℝ) + ((single N \ active N 3).card : ℝ) < 2.069232536444 * H N ∧
    rows N (tail N) + BQ14.correction N < 1.859434685384 * H N ∧
    rows N (price N) + (∑ p ∈ active N 4, net N p) + reserve N < 0.5227037377601 * H N ∧
    rows N (price N) < 0.5227037377601 * H N := by
  have herr := Band55.small_error hn hb
  have hp := P13.hpos (above hn)
  have hc : ((active N 3).card : ℝ) + ((single N \ active N 3).card : ℝ) <
      2.069232536444 * H N := by linarith only [count_explicit hn he, herr, hp]
  have ht : rows N (tail N) + BQ14.correction N < 1.859434685384 * H N := by
    linarith only [tail_explicit hn he, herr, hp]
  have hm : rows N (price N) + (∑ p ∈ active N 4, net N p) + reserve N <
      0.5227037377601 * H N := by
    have hw := weighted_explicit hn he
    unfold err at hw
    linarith only [hw, hc, herr, hp, Nat.cast_nonneg (α := ℝ) (single N \ active N 3).card]
  refine ⟨hc,ht,hm,?_⟩
  have hs : (∑ p ∈ active N 3, net N p) ≤ ∑ p ∈ single N, margin N p :=
    (sum_le_sum fun _ h ↦ net_le_margin (sub_single N h)).trans
      (sum_le_sum_of_subset_of_nonneg (sub_single N) fun _ h _ ↦ margin_nonneg h)
  linarith only [hs, hm, reserve_identity N, BQ14.correction_nonneg N]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    ((active N 3).card : ℝ) < 2.069232536444 * H N ∧
    rows N (tail N) < 1.859434685384 * H N ∧
    rows N (price N) < 0.5227037377601 * H N ∧
    rows N (price N) + (∑ p ∈ active N 4, net N p) + reserve N < 0.5227037377601 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  obtain ⟨hc,ht,hm,hw⟩ := bounds hn he hb
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg _)) hc,
    lt_of_le_of_lt (le_add_of_nonneg_right (BQ14.correction_nonneg N)) ht, hw, hm⟩

#print axioms gain_explicit
#print axioms weighted_explicit
#print axioms reserve_nonneg
#print axioms eventual

/-! Pointwise bounds independent of any discrepancy estimate. -/

/-- Project any part of the product window onto the possible anchor set.
The projection counts each admissible complement only once. -/
theorem project_active (hn : threshold ≤ N) (S : Finset ℕ) (f : ℕ × ℕ → ℝ)
    (hf : ∀ t ∈ pairs N, f t ≤ 1)
    (hs : ∀ s q : ℕ, (s,q) ∈ pairs N → 0 < f (s,q) →
      ∀ r ∈ J12a.band N 0, 1 - err < size N r + (size N s + size N q) →
        size N r + (size N s + size N q) < 1 → r ∈ S) :
    rows N f ≤ ∑ p ∈ active N 3, ((S.filter fun r ↦ r ∣ N-p).card : ℝ) := by
  let g (p : ℕ) : ℝ := ((S.filter fun r ↦ r ∣ N-p).card : ℝ)
  refine transfer hn f g ?_
  rintro p hc ⟨s,q⟩ ht hh
  by_cases hz : 0 < f (s,q)
  · obtain ⟨ha,hr⟩ := recover hn hc ht hh
    have hp := sub_single N ha
    obtain ⟨r,he⟩ := card_eq_one.mp (mem_filter.mp hp).2
    have hm : r ∈ Anchor57.start N p := by rw [he]; exact mem_singleton_self _
    obtain ⟨hb,hd⟩ := mem_filter.mp hm
    obtain ⟨_,hx,hu⟩ := BQ18.exponents hp
    have hne : s ≠ q := (show s < q from (mem_filter.mp ht).2.1).ne
    rw [BN19.anchorSum, he, sum_singleton, hr, sum_pair hne] at hx
    have hmem := hs s q ht hz r hb (hx.trans_gt (clean_cut hn hc)) (hx.trans_lt hu)
    exact (hf _ ht).trans (by
      unfold g
      exact_mod_cast (card_pos.mpr ⟨r,mem_filter.mpr ⟨hmem,hd⟩⟩ :
        1 ≤ (S.filter fun x ↦ x ∣ N-p).card))
  · exact (le_of_not_gt hz).trans (Nat.cast_nonneg _)

theorem project (hn : threshold ≤ N) (S : Finset ℕ) (f : ℕ × ℕ → ℝ)
    (hf : ∀ t ∈ pairs N, f t ≤ 1)
    (hs : ∀ s q : ℕ, (s,q) ∈ pairs N → 0 < f (s,q) →
      ∀ r ∈ J12a.band N 0, 1 - err < size N r + (size N s + size N q) →
        size N r + (size N s + size N q) < 1 → r ∈ S) :
    rows N f ≤ ∑ r ∈ S, S14.count N r := by
  let g (p : ℕ) : ℝ := ((S.filter fun r ↦ r ∣ N-p).card : ℝ)
  have heq : (∑ p ∈ V20.survivors N, g p) = ∑ r ∈ S, S14.count N r := by
    simp only [g, S14.count, ← sum_boole]
    rw [sum_comm]
  rw [← heq]
  refine le_trans (project_active hn S f hf hs) (sum_le_sum_of_subset_of_nonneg
    ((sub_single N).trans (sub_pool N)) fun _ _ _ ↦ Nat.cast_nonneg _)

/-- An affine Selberg row cost. The slope saves 32 times the distance
from the upper end of the anchor band, without a distribution hypothesis. -/
private theorem slope_test {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.018) :
    0.087033^2 + 0.0277074^2 ≤
      (1 - 90.7725 / (99.9725 - 32*x - 0.0001)) *
        (0.44745 + x/2 - 0.174067 + 0.0277074)^2 := by
  have hd : 0 < 99.9725 - 32*x - 0.0001 := by linarith only [hu]
  rw [one_sub_div hd.ne', div_mul_eq_mul_div, le_div_iff₀ hd]
  have h₂ : 0 ≤ x * (0.018 - x) := mul_nonneg hx (sub_nonneg.mpr hu)
  have h₃ := mul_nonneg hx h₂
  linarith only [hx, h₂, h₃]

theorem row_cost (hn : threshold ≤ N) (he : Even N) {r : ℕ} (hr : r ∈ J12a.band N 0) :
    S14.count N r ≤ (99.9725 - 32 * (0.105 - size N r)) * H N / ((r:ℝ) - 1) := by
  let x := 0.105 - size N r
  obtain ⟨hl,hh⟩ := BM19.band_size hr
  unfold ordinary at hl
  have hx : 0 ≤ x := sub_nonneg.mpr hh.le
  have hu : x ≤ 0.018 := by unfold x; linarith only [hl]
  have hd : 0 < 99.9725 - 32*x - 0.0001 := by linarith only [hu]
  refine S14.row_at hn he (mem_filter.mp (mem_filter.mp hr).1).1
    (d := 0.44745 + x/2) (a := 0.0277074) (r := 90.7725 / (99.9725 - 32*x - 0.0001))
    ?_ ?_ (by norm_num) ?_ ?_ (slope_test hx hu) ?_
  · linarith only [hx]
  · unfold x size
    linarith
  · exact (div_le_iff₀ hd).mpr (by linarith only [hu])
  · change 0.0001 < 99.9725 - 32*x
    linarith only [hu]
  · exact le_of_eq (mul_div_cancel₀ (90.7725:ℝ) hd.ne').symm

/-- Absolute bound from the printed threshold, including the full product sieve. -/
theorem printed (hn : threshold ≤ N) (he : Even N) :
    ((active N 3).card : ℝ) ≤ 18.70741261493138 * H N := by
  rw [← rows_one hn]
  refine le_trans (project hn (J12a.band N 0) _ (fun _ _ ↦ le_rfl)
    (fun _ _ _ _ _ hr _ _ ↦ hr)) ?_
  have hm := BL09.band_numeric hn (by decide : 0 < 16)
  rw [show (BL09.width 0 : ℝ) = 0.187682164 by
    norm_num [BL09.width, List.getD]] at hm
  calc
    _ ≤ ∑ r ∈ J12a.band N 0, (99.9725 - 32 * (0.105 - size N r)) * H N / ((r:ℝ) - 1) :=
      sum_le_sum fun _ hr ↦ row_cost hn he hr
    _ = (99.9725 * (∑ r ∈ J12a.band N 0, 1 / ((r:ℝ) - 1)) -
        32 * (∑ r ∈ J12a.band N 0, (0.105 - size N r) / ((r:ℝ) - 1))) * H N := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hm, Gross60.complement hn])
      (P13.hpos (above hn)).le

#print axioms project
#print axioms row_cost
#print axioms printed

/-- Restrict the projected product to a closed diagonal interval. -/
def strip (N : ℕ) (l u : ℝ) (t : ℕ × ℕ) : ℝ :=
  if l ≤ size N t.1 + size N t.2 ∧ size N t.1 + size N t.2 ≤ u then 1 else 0

private theorem factor (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ J12a.band N 0) :
    Kernel53.factor true N ordinary (BE08.radius N r) ≤ 1.006022 := by
  refine (BE15.factor hn (by decide : 0 < 16) hr).trans ?_
  have h₁ : (0:ℝ) ≤ BE15.slope 0 :=
    Rat.cast_nonneg.mpr (by decide +kernel)
  have h₂ : (BE15.offset 0 : ℝ) + (BE15.slope 0 : ℝ) * 0.105 ≤ 1.006022 := by
    have h : BE15.offset 0 + BE15.slope 0 * (105/1000) ≤ 1006022/1000000 := by decide +kernel
    have ht := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at ht
    linarith only [ht]
  exact le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (BM19.band_size hr).2.le h₁)) h₂

/-- On any product strip the effective width is log((1-l)/(1-u-err)).
The first estimate uses the absolute Selberg bound. The second keeps the local
distribution error, with no charge from primes outside the reflected strip. -/
theorem strip_bounds (hn : threshold ≤ N) (he : Even N) {l u : ℝ} (hlu : l ≤ u)
    (hu : u < 1 - err) :
    let A := 1 - err - u
    let B := 1 - l
    let S := (J12a.band N 0).filter fun r ↦ A ≤ size N r ∧ size N r < B
    let W := Real.log (B / A) + 1 / 10^12
    rows N (strip N l u) ≤ 99.9725 * W * H N ∧
    rows N (strip N l u) ≤ 12.980050969766 * W * H N +
      ∑ r ∈ S, excess N (BE08.radius N) r ∧
    rows N (strip N l u) ≤ 12.980050969766 * W * H N + 3 * totalErr N := by
  intro A B S W
  have hA : 0 < A := sub_pos.mpr hu
  have hAB : A ≤ B := by
    unfold A B
    linarith only [hlu, show 0 ≤ err by norm_num [err]]
  have hW : 0 ≤ W :=
    add_nonneg (Real.log_nonneg ((one_le_div hA).mpr hAB)) (by norm_num)
  have hp := (P13.hpos (above hn)).le
  have hs : S ⊆ G19.late N := fun _ hr ↦ (mem_filter.mp (mem_filter.mp hr).1).1
  have hrow : rows N (strip N l u) ≤ ∑ r ∈ S, S14.count N r := by
    refine project hn _ _ (fun t _ ↦ by unfold strip; split <;> norm_num) ?_
    intro s q _ h r hr ht hv
    simp only [strip] at h
    split at h
    · rename_i hi
      refine mem_filter.mpr ⟨hr,?_⟩
      unfold A B
      constructor <;> linarith only [hi.1,hi.2,ht,hv]
    · exact False.elim ((lt_irrefl _) h)
  have hm : (∑ r ∈ S, 1 / ((r:ℝ)-1)) ≤ W := by
    refine BE08.reciprocal hn hA hAB hs ?_
    intro r hr
    have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hn'
    have hr' : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (hs hr)).1.pos
    obtain ⟨ha,hb⟩ := (mem_filter.mp hr).2
    rw [Cut.z, Cut.z, Nat.ceil_le, Nat.lt_ceil,
      ← Real.log_le_log_iff (Real.rpow_pos_of_pos h0 _) hr',
      ← Real.log_lt_log_iff hr' (Real.rpow_pos_of_pos h0 _), Real.log_rpow h0,
      Real.log_rpow h0]
    exact ⟨(le_div_iff₀ (Real.log_pos hn')).mp ha, (div_lt_iff₀ (Real.log_pos hn')).mp hb⟩
  have hlocal : rows N (strip N l u) ≤ 12.980050969766 * W * H N +
      ∑ r ∈ S, excess N (BE08.radius N) r := by
    refine hrow.trans ((BE08.count_with hn he hs (by norm_num : (0:ℝ) ≤ 1.006022)
      (fun _ hr ↦ factor hn (mem_filter.mp hr).1) hm).trans (add_le_add ?_ le_rfl))
    exact (mul_le_mul_of_nonneg_left (Integrated56.product hn he)
      (mul_nonneg (by norm_num) hW)).trans_eq (by ring)
  refine ⟨hrow.trans ?_, hlocal, hlocal.trans (add_le_add le_rfl ?_)⟩
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 99.9725)) hp))
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun r hr ↦ (row_cost hn he (mem_filter.mp hr).1).trans ?_
    have hd : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by
      exact_mod_cast (Prime55.facts hn (hs hr)).1.one_le)
    have hlo := (BM19.band_size (mem_filter.mp hr).1).2
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hlo] :
        99.9725 - 32 * (0.105 - size N r) ≤ 99.9725) hp) hd).trans_eq ?_
    ring
  · exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ abs_nonneg _)).trans
      (Charge55.error hn he (BE08.admissible hn))

#print axioms strip_bounds

/-- Credit retained after removing the two active ranks from the positive set. -/
def credit (N : ℕ) : ℝ :=
  (∑ p ∈ BQ19.positive N \ both N, Candidate64.saving N p) +
    BP19.tailLoss N + BP19.clippedLoss N 3 + BP19.clippedLoss N 4

theorem credit_nonneg (N : ℕ) : 0 ≤ credit N :=
  add_nonneg (add_nonneg (add_nonneg
    (sum_nonneg fun p _ ↦ Candidate64.saving_nonneg N p)
    (BP19.tailLoss_nonneg N)) (BP19.clippedLoss_nonneg N 3)) (BP19.clippedLoss_nonneg N 4)

/-- The existing lower estimate with the diagonal savings in the rank-three term. -/
theorem lower_net (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.1633830047731650245 * H N + credit N <
      0.2772 * ((Band59.short N).card : ℝ) + rows N (price N) +
        ∑ p ∈ active N 4, net N p := by
  have h (j : ℕ) : ∑ p ∈ active N j, net N p =
      ((active N j).card : ℝ) * 0.2772 - ∑ p ∈ active N j, Candidate64.saving N p := by
    unfold net
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hs := Candidate64.retained hn he hb
  rw [BQ19.support_card hn] at hs
  rw [credit, sum_sdiff_eq_sub (both_pos N), split_both]
  linarith only [hs, h 3, h 4, (price_sandwich hn).1]

/-- A sufficient condition with both savings and all the omitted credits. -/
theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : rows N (price N) + (∑ p ∈ active N 4, net N p) ≤
      0.1633820514108474245 * H N + credit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr
    (Band59.lower_count hn (by norm_num [Band59.index,b170])))
  linarith only [h, lower_net hn he hb]

/-- The same rank-four panel as Candidate64, with a smaller rank-three price. -/
theorem panel_count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : rows N (price N) + 0.188455 * ((active N 4).card:ℝ) +
        R64A06.bill N 0.089 / 3 ≤ 0.1633820514108474245 * H N + credit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hs := sum_le_sum (s := active N 4) fun p hp ↦
    Candidate64.compare_saving (mem_filter.mp (R64A06.active_positive hp)).1
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hs
  apply count hn he hb
  unfold net
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith only [h, hs, R64A06.triple_sum N 0.089]

/-- The region paying the full projected unit price. -/
def plateau (N : ℕ) (t : ℕ × ℕ) : ℝ := if price N t = 0.2772 then 1 else 0

theorem rows_mono {f g : ℕ × ℕ → ℝ} (hn : threshold ≤ N)
    (h : ∀ t ∈ pairs N, f t ≤ g t) : rows N f ≤ rows N g :=
  sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (h t ht)
    (by rw [← row_eq hn ht]; exact Nat.cast_nonneg _)

private theorem full_region (hn : threshold ≤ N) :
    rows N (plateau N) ≤ rows N (strip N lower 0.9008) := by
  refine rows_mono hn fun t ht ↦ ?_
  unfold plateau strip
  split
  · rename_i h
    have hd := (mem_filter.mp ht).2.2.1
    have hu : size N t.1 + size N t.2 ≤ 0.9008 := by
      unfold price at h
      linarith only [h, le_max_right (0:ℝ) (size N t.1 + size N t.2 - 0.9008),
        show 0 ≤ Base57.pay N t.1 from le_max_left _ _]
    exact le_of_eq (ite_eq_left (And.intro hd.le hu)).symm
  · split <;> norm_num

private theorem width :
    Real.log ((1 - lower) / (1 - err - 0.9008)) + 1 / 10^12 ≤ 0.05682233587 := by
  rw [← le_sub_iff_add_le, Real.log_le_iff_le_exp (by norm_num [lower, shifted, err])]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [sum_range_succ, Nat.factorial, lower, shifted, err]

theorem plateau_explicit (hn : threshold ≤ N) (he : Even N) :
    rows N (plateau N) ≤ 5.680670972764 * H N ∧
    rows N (plateau N) ≤ 0.737556815814 * H N + 3 * totalErr N := by
  obtain ⟨h₁,_,h₂⟩ := strip_bounds hn he
    (by norm_num [lower, shifted, err] : lower ≤ 0.9008) (by norm_num [err])
  have hw := mul_le_mul_of_nonneg_right width (P13.hpos (above hn)).le
  constructor <;> linarith only [h₁,h₂,hw,full_region hn,P13.hpos (above hn)]

#print axioms lower_net
#print axioms count
#print axioms panel_count
#print axioms plateau_explicit

/-! Remove repeated anchors from every reflected subinterval, by a
weighted first-coordinate version of the ordered pair minorant. -/
open private Article169.BQ19.rows Article169.BQ19.line Article169.BQ19.line_mass
  Article169.BQ19.pair_price Article169.BQ19.pair_error Article169.BQ19.on_pool
  from Route60.Q19
open private Article169.BN16.length_le from Route58.N16

private theorem weighted_pairs (hn : threshold ≤ N) (he : Even N) (w : ℕ → ℝ)
    (hw : ∀ r, 0 ≤ w r ∧ w r ≤ 1) :
    BE11.base N * (0.173012278 * (∑ r ∈ J12a.band N 0, w r / ((r:ℝ)-1))) ≤
      (∑ x ∈ Anchor57.pairs N 0, w x.1 * Anchor57.actual N x) + 6 * totalErr N := by
  have rect : 0.173012278 * (∑ r ∈ J12a.band N 0, w r / ((r:ℝ)-1)) ≤
      ∑ x ∈ Anchor57.pairs N 0, w x.1 * Z13.a x.1 *
        (Article169.BQ19.line N x.2 * Z13.a x.2) := by
    have hdiag : Anchor57.pairs N 0 = (J12a.band N 0).offDiag := by
      ext x
      simp only [Anchor57.pairs, mem_filter, mem_product, mem_offDiag]
      tauto
    rw [hdiag, Article169.BQ19.rows, mul_sum]
    refine sum_le_sum fun r hr ↦ ?_
    dsimp only
    rw [← mul_sum, mul_comm 0.173012278]
    have hq : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by
      exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.one_le)
    have ha : 0 ≤ w r * Z13.a r := mul_nonneg (hw r).1 (div_nonneg zero_le_one hq)
    exact le_trans (le_of_eq (by rw [Z13.a, mul_one_div]))
      (mul_le_mul_of_nonneg_left (Article169.BQ19.line_mass hn hr) ha)
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  refine (mul_le_mul_of_nonneg_left rect hp).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (Article169.BQ19.pair_error hn he))
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have h : BE11.base N * Article169.BQ19.line N x.2 * (Z13.a x.1 * Z13.a x.2) ≤
      Anchor57.actual N x + BG08.loss N (BE07.radius N) {x.1,x.2} := by
    refine (Article169.BQ19.pair_price hn he hr hq hne).trans ?_
    rw [← sub_le_iff_le_add]
    refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {x.1,x.2}) (BE07.radius N {x.1,x.2})).1
    rw [BG08.loss, sub_le_comm, abs_sub_comm]
    exact le_abs_self _
  have h' := mul_le_mul_of_nonneg_left h (hw x.1).1
  rw [mul_add] at h'
  exact le_trans (le_of_eq (by ring)) (h'.trans (add_le_add le_rfl
    (mul_le_of_le_one_left (abs_nonneg _) (hw x.1).2)))

private theorem isolation (hn : threshold ≤ N) (w : ℕ → ℝ)
    (hw : ∀ r, 0 ≤ w r ∧ w r ≤ 1) :
    (∑ p ∈ active N 3, ∑ r ∈ Anchor57.start N p, w r) +
      (∑ x ∈ Anchor57.pairs N 0, w x.1 * Anchor57.actual N x) ≤
      (∑ r ∈ J12a.band N 0, w r * S14.count N r) + 3 * Base58.triples N := by
  have h₁ : (∑ r ∈ J12a.band N 0, w r * S14.count N r) =
      ∑ p ∈ V20.survivors N, ∑ r ∈ Anchor57.start N p, w r := by
    simp only [Anchor57.start, sum_filter]
    rw [sum_comm (s := V20.survivors N)]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have h₂ : (∑ x ∈ Anchor57.pairs N 0, w x.1 * Anchor57.actual N x) =
      ∑ p ∈ V20.survivors N, ∑ x ∈ (Anchor57.start N p).offDiag, w x.1 := by
    rw [sum_congr rfl (fun x hx ↦ congrArg (w x.1 * ·) (BM13.actual_of_pair hx))]
    simp only [mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    have h : (Anchor57.pairs N 0).filter (fun x ↦ x.1 ∣ N-p ∧ x.2 ∣ N-p) =
        (Anchor57.start N p).offDiag := by
      ext x
      simp only [Anchor57.pairs, Anchor57.start, mem_filter, mem_product, mem_offDiag]
      tauto
    rw [← sum_filter, h]
  rw [h₁, h₂, Base58.triples, mul_sum, Article169.BQ19.on_pool
    ((sub_single N).trans (sub_pool N)), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  let t := Anchor57.start N p
  have hdiag : (∑ x ∈ t.offDiag, w x.1) = ((t.card-1:ℕ):ℝ) * ∑ r ∈ t, w r := by
    rw [Article169.BQ19.rows, mul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    dsimp only
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hr]
  rw [hdiag]
  by_cases ha : p ∈ active N 3
  · have hk : t.card = 1 := (mem_filter.mp (sub_single N ha)).2
    simp [ha, show (Anchor57.start N p).card = 1 from hk, t, Nat.choose]
  rw [ite_eq_right ha, zero_add]
  change ((t.card-1:ℕ):ℝ) * (∑ r ∈ t, w r) ≤ (∑ r ∈ t, w r) + 3 * (t.card.choose 3 : ℝ)
  have hzero : 0 ≤ ∑ r ∈ t, w r := sum_nonneg fun r _ ↦ (hw r).1
  have hle : (∑ r ∈ t, w r) ≤ (t.card:ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      (sum_le_sum (s := t) fun r _ ↦ (hw r).2)
  have hk : t.card ≤ 11 := by
    unfold t
    rw [BN01.card hn hp]
    exact List.count_le_length.trans (Article169.BN16.length_le hp)
  generalize t.card = k at hk hle ⊢
  interval_cases k <;> norm_num [Nat.choose] at hle ⊢ <;> linarith only [hle,hzero]

#print axioms isolation
#print axioms weighted_pairs

/-- The isolated strip estimate is useful on wider strips. It can be
intersected with strip_bounds when the triple correction would dominate. -/
theorem strip_isolated (hn : threshold ≤ N) (he : Even N) {l u : ℝ} (hlu : l ≤ u)
    (hu : u < 1 - err) :
    rows N (strip N l u) ≤
      (10.747785485675866 * (Real.log ((1-l)/(1-err-u)) + 1/10^12) +
        0.062309246418) * H N + 18 * totalErr N := by
  let A := 1 - err - u
  let B := 1 - l
  let S := (J12a.band N 0).filter fun r ↦ A ≤ size N r ∧ size N r < B
  let W := Real.log (B / A) + 1 / 10^12
  let w (r : ℕ) : ℝ := if r ∈ S then 1 else 0
  have hw : ∀ r, 0 ≤ w r ∧ w r ≤ 1 := by intro r; unfold w; split <;> norm_num
  have hA : 0 < A := sub_pos.mpr hu
  have hAB : A ≤ B := by
    unfold A B
    linarith only [hlu, show 0 ≤ err by norm_num [err]]
  have hW : 0 ≤ W :=
    add_nonneg (Real.log_nonneg ((one_le_div hA).mpr hAB)) (by norm_num)
  have hs : S ⊆ G19.late N := fun _ hr ↦ (mem_filter.mp (mem_filter.mp hr).1).1
  have hsub : S ⊆ J12a.band N 0 := filter_subset _ _
  have hrow : rows N (strip N l u) ≤
      ∑ p ∈ active N 3, ∑ r ∈ Anchor57.start N p, w r := by
    refine le_trans (project_active hn S _ (fun t _ ↦ by unfold strip; split <;> norm_num) ?_) ?_
    · intro s q _ h r hr ht hv
      simp only [strip] at h
      split at h
      · rename_i hi
        refine mem_filter.mpr ⟨hr,?_⟩
        unfold A B
        constructor <;> linarith only [hi.1,hi.2,ht,hv]
      · exact False.elim ((lt_irrefl _) h)
    · apply le_of_eq
      refine sum_congr rfl fun p _ ↦ ?_
      rw [show (∑ r ∈ Anchor57.start N p, w r) =
        ∑ r ∈ Anchor57.start N p, if r ∈ S then (1:ℝ) else 0 by rfl, sum_boole]
      have het : S.filter (fun r ↦ r ∣ N-p) = (Anchor57.start N p).filter (· ∈ S) := by
        ext r
        simp only [mem_filter, Anchor57.start]
        exact ⟨fun h ↦ ⟨⟨hsub h.1,h.2⟩,h.1⟩, fun h ↦ ⟨h.2,h.1.2⟩⟩
      rw [het]
  have hm : (∑ r ∈ S, 1 / ((r:ℝ)-1)) ≤ W := by
    refine BE08.reciprocal hn hA hAB hs ?_
    intro r hr
    have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hn'
    have hr' : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (hs hr)).1.pos
    obtain ⟨ha,hb⟩ := (mem_filter.mp hr).2
    rw [Cut.z, Cut.z, Nat.ceil_le, Nat.lt_ceil,
      ← Real.log_le_log_iff (Real.rpow_pos_of_pos h0 _) hr',
      ← Real.log_lt_log_iff hr' (Real.rpow_pos_of_pos h0 _), Real.log_rpow h0,
      Real.log_rpow h0]
    exact ⟨(le_div_iff₀ (Real.log_pos hn')).mp ha, (div_lt_iff₀ (Real.log_pos hn')).mp hb⟩
  have hsing := BE08.count_with hn he hs (by norm_num : (0:ℝ) ≤ 1.006022)
    (fun _ hr ↦ factor hn (hsub hr)) (le_refl (∑ r ∈ S, 1 / ((r:ℝ)-1)))
  have hE : (∑ r ∈ S, excess N (BE08.radius N) r) ≤ 3 * totalErr N :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ abs_nonneg _)).trans
      (Charge55.error hn he (BE08.admissible hn))
  have select (g : ℕ → ℝ) :
      (∑ r ∈ J12a.band N 0, w r * g r) = ∑ r ∈ S, g r := by
    have eq : (J12a.band N 0).filter (· ∈ S) = S := by
      ext r
      rw [mem_filter]
      exact ⟨And.right, fun h ↦ ⟨hsub h,h⟩⟩
    simp only [w, ite_mul, one_mul, zero_mul, ← sum_filter, eq]
  have hi := isolation hn w hw
  rw [select (S14.count N)] at hi
  have hpair := weighted_pairs hn he w hw
  have eq : (∑ r ∈ J12a.band N 0, w r / ((r:ℝ)-1)) = ∑ r ∈ S, 1 / ((r:ℝ)-1) := by
    simpa only [mul_one_div] using select (fun r ↦ 1 / ((r:ℝ)-1))
  rw [eq, BE11.base] at hpair
  have hb := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  change _ ≤ (10.747785485675866 * W + 0.062309246418) * H N + 18 * totalErr N
  linarith only [hrow, hi, hsing, hpair, hE, BP17.explicit000 hn he,
    mul_le_mul_of_nonneg_left hm hb,
    mul_le_mul_of_nonneg_right (Integrated56.product hn he) hW]

theorem plateau_isolated (hn : threshold ≤ N) (he : Even N) :
    rows N (plateau N) ≤ 0.673023523144 * H N + 18 * totalErr N := by
  have h := strip_isolated hn he
    (by norm_num [lower, shifted, err] : lower ≤ 0.9008) (by norm_num [err])
  linarith only [h, full_region hn, mul_le_mul_of_nonneg_right width
    (P13.hpos (above hn)).le, P13.hpos (above hn)]

theorem plateau_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    rows N (plateau N) < 0.673023523145 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  linarith only [plateau_isolated hn he, Band55.small_error hn hb, P13.hpos (above hn)]

#print axioms strip_isolated
#print axioms plateau_isolated
#print axioms plateau_eventual
end Article169.R66A13
