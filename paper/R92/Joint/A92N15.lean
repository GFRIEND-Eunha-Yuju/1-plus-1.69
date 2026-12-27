import Close91
import E90N02
import B90N07

/-! Apply the refined one-tag conductor bound to every positive C89N08
triple. Keep the original band and the old finite supports, including
multiplicities. Only the terminal 112 increments require a fresh mesh check. -/
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
open scoped Classical
namespace Article169.A92N15
open Finset Real
open Article169.A90N09
open Article169.A90N09.Joint (payment weight z moduli)
open Article169.A90N09.Lift (Tagged Admissible single_cost full full_eq distribution)
open Article169.A90N09.Joint.Flex (collect exceptional_cost)
open Product86 (exceptionSet)
open A88N05 (region PrimeBand survivors onAP)
open C86N05 (rem)
open V04 (size)
open A90N15 (lastBand imagePrimes Key cents pay outerKeys large043 extract
   label_mem index_high last mono_label)
open A90N15.Low (box smallSum tiny panel debit debit_nn select_panel)
open C89N08 (label triples tripleAt linearLoss)
open B90N15 (areaUnits evaluation)
variable {N p r s : ℕ} {S : Finset ℕ}

theorem last_band (hn : threshold ≤ N) : PrimeBand (lastBand N) N :=
  A88N05.band_above hn (by norm_num)

theorem side_tag (hn : threshold ≤ N) {s : ℕ} (pr : r.Prime) (ps : s.Prime)
    (hr : 0.043 ≤ size N r) (hs : 0.21 ≤ size N s) : Tagged N (r*s) := by
  refine ⟨r,fun p hp hd => ?_⟩
  have pp := Sift.is_prime N _ p hp
  rcases pp.dvd_mul.mp hd with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp pr).mp h
    exact ⟨rfl,large043 hn pr hr⟩
  have ht : size N p < 0.16666666666666666666 := (mem_filter.mp hp).2.1
  rw [(Nat.prime_dvd_prime_iff_eq pp ps).mp h] at ht
  linarith only [ht,hs]



theorem product_tag (hn : threshold ≤ N) (hs : Admissible S N)
    {x : ℕ × ℕ} (hx : x ∈ region S (lastBand N) N) : Tagged N (x.1*x.2) := by
  obtain ⟨hm,hq⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨r,hr⟩ := hs.tag x.1 hm
  refine ⟨r,fun p hp hd ↦ hr p hp ?_⟩
  have pp := Sift.is_prime N _ p hp
  rcases pp.dvd_mul.mp hd with h|h
  · exact h
  have e := (Nat.prime_dvd_prime_iff_eq pp (mem_filter.mp hq).2.1).mp h
  have hl := (mem_filter.mp hp).2.1
  rw [e] at hl
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hq' := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp hq).2.2
  rw [log_rpow hN] at hq'
  linarith only [(div_lt_iff₀ (log_pos (show (1:ℝ) < N by exact_mod_cast (above hn)))).mp hl,
    hq',log_natCast_nonneg N]

theorem unit_loss (hn : threshold ≤ N) (hs : Admissible S N) :
    (∑ q ∈ moduli N, weight N q * ((onAP S (lastBand N) N q).card:ℝ)) -
      (∑ q ∈ moduli N, weight N q * full S (lastBand N) N q) ≤ H N / 10^130 := by
  rw [← sum_sub_distrib]
  simp_rw [Shift89.test_eq,full_eq,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  refine (sum_le_sum fun x hx ↦ ?_).trans (Shift89.moment_cost (last_band hn) hn hs.range)
  refine le_trans ?_ (single_cost hn (mem_filter.mp hx).2 (product_tag hn hs hx))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← mul_sub,← neg_sub,mul_neg]
  exact neg_le_abs _

theorem payment_bound (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    (∑ x ∈ region S (lastBand N) N, payment N (weight N) x) ≤
      rate N * (region S (lastBand N) N).card + H N / 10^125 := by
  let T := lastBand N
  have h : (∑ q ∈ moduli N, weight N q * full S T N q) -
      (∑ q ∈ moduli N, weight N q * A88N05.corrected S T N (exceptionSet N) q) ≤ H N / 10^241 := by
    rw [← sum_sub_distrib]
    refine le_trans ?_ (distribution S T hn (last_band hn) hs.range he)
    refine sum_le_sum fun q _ ↦ ?_
    rw [← mul_sub,← abs_mul]
    exact le_abs_self _
  rw [collect] at h
  have eq : (∑ x ∈ region S T N, payment N (weight N) x) =
      ∑ q ∈ moduli N, weight N q * ((onAP S T N q).card:ℝ) := by
    unfold payment
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have hrate := rate_le N
  rw [add_mul,add_div] at hrate
  have hu := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  have hm := mul_le_mul_of_nonneg_right (A90N09.Joint.mass_bound hn he)
    (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  linarith only [h,eq,hu,hm,unit_loss hn hs,exceptional_cost S T hn he,P13.hpos (above hn)]


/-- Upgrade the tag test on the actual support. The old restriction by
itself would leave a gap between the two small-prime cutoffs. -/
def Valid (N : ℕ) (R : Finset ℕ) := ∀ m ∈ R, Tagged N m

theorem valid_outer (hn : threshold ≤ N) {k : Key} (hk : k ∈ outerKeys) :
    Valid N (A90N15.support N k) := by
  have hj := (mem_filter.mp (mem_filter.mp hk).1).2.2.1
  intro m hm
  obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hm
  obtain ⟨hp,_,h2,hl,_,_⟩ := mem_filter.mp h
  obtain ⟨hr,hs⟩ := mem_product.mp hp
  exact side_tag hn (mem_filter.mp hr).2 (mem_filter.mp hs).2 hl
    (A90N15.middle (hj.trans_eq h2.symm))

theorem valid_low (hn : threshold ≤ N) {a : ℝ} (ha : 0.043 ≤ a) (b : ℝ) :
    Valid N (box N a b) := by
  intro m hm
  obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hm
  obtain ⟨hr,hs⟩ := mem_sigma.mp h
  obtain ⟨pr,hl,_⟩ := mem_filter.mp hr
  obtain ⟨ps,hy,_⟩ := mem_filter.mp hs
  exact side_tag hn (mem_filter.mp pr).2 (mem_filter.mp ps).2 (ha.trans hl)
    (le_trans (by norm_num : (0.21:ℝ) ≤ 0.334) hy)

def price (N : ℕ) (R : Finset ℕ) :=
  rate N * (region R (lastBand N) N).card + H N / 10^99

theorem cap (hn : threshold ≤ N) (he : Even N) {R : Finset ℕ} (hR : Valid N R) :
    ((imagePrimes N R).card : ℝ) ≤ price N R := by
  let S := Shift89.restrict R N
  let T := lastBand N
  have hs : Admissible S N := ⟨(Shift89.admissible R N).range, fun m hm =>
    hR m (mem_inter.mp (mem_filter.mp hm).1).1⟩
  have hsub : region S T N ⊆ region R T N :=
    filter_subset_filter _ (product_subset_product
      (Subset.trans (filter_subset _ _) inter_subset_left) (Subset.refl _))
  have hcard : (imagePrimes N R).card ≤ (survivors S T N).card := by
    refine le_trans (card_le_card (t:= (survivors S T N).image (rem N)) ?_) card_image_le
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hpr⟩,rfl⟩
  have h : ((survivors S T N).card:ℝ) ≤
      ((survivors S T N).filter (fun x ↦ rem N x ≤ z N)).card +
        ∑ x ∈ survivors S T N, payment N (weight N) x := by
    rw [← sum_boole,← sum_add_distrib,← mul_one ((survivors S T N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · exact le_add_of_nonneg_right (pay_nn hn (mem_filter.mp hx).1)
    · rename_i hz
      rw [zero_add,A90N09.Joint.Flex.prime_eq S T hn hx (lt_of_not_ge hz)]
  have hp : (∑ x ∈ survivors S T N, payment N (weight N) x) ≤
      rate N * (region S T N).card + H N / 10^125 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ hx _ ↦ pay_nn hn hx).trans (payment_bound hn he hs)

  have hv := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)) (rate_nn N)
  change ((imagePrimes N R).card:ℝ) ≤ rate N * (region R T N).card + H N / 10^99
  linarith only [h,hp,hv,A90N09.Joint.Flex.small_pairs S T hn hs.range (last_band hn),
    Nat.cast_le (α:=ℝ) |>.mpr hcard,P13.hpos (above hn)]

theorem weighted {ι : Type*} (hn : threshold ≤ N) (he : Even N)
    (I : Finset ι) (S : ι → Finset ℕ) (w : ι → ℝ) (f : ℕ → ℝ)
    (ht : ∀ a ∈ I, Valid N (S a))
    (hw : ∀ a ∈ I, 0 ≤ w a)
    (hc : ∀ p ∈ primes N, 0 < f p →
      ∃ a ∈ I, p ∈ imagePrimes N (S a) ∧ f p ≤ w a) :
    ∑ p ∈ primes N, f p ≤ ∑ a ∈ I, w a * price N (S a) := by
  let v (p : ℕ) (a : ι) := if p ∈ imagePrimes N (S a) then w a else 0
  have hv (p : ℕ) (a : ι) (ha : a ∈ I) : 0 ≤ v p a := by
    unfold v
    split
    · exact hw a ha
    exact le_rfl
  have h (p : ℕ) (hp : p ∈ primes N) : f p ≤ ∑ a ∈ I, v p a := by
    by_cases hf : 0 < f p
    · obtain ⟨a,ha,hm,hf'⟩ := hc p hp hf
      exact (show f p ≤ v p a by simpa [v,hm] using hf').trans (single_le_sum (hv p) ha)
    exact (not_lt.mp hf).trans (sum_nonneg (hv p))
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  unfold v
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card
    (show ((primes N).filter fun p => p ∈ imagePrimes N (S a)) ⊆ imagePrimes N (S a)
      from fun _ hp => (mem_filter.mp hp).2))).trans (cap hn he (ht a ha))) (hw a ha)



/-- Express the sharper prime-count factor in the units of both existing
volume certificates. This changes the finite partner counts before the
strip estimates. No rescaling of a previously proved cardinal bound. -/
def effective (N : ℕ) : ℝ := 1.0000000000000000001 * N / 1.00002
lemma eff_nn (N : ℕ) : 0 ≤ effective N := by unfold effective; positivity
def tariff : ℝ := 8.000000000000000016 * 1.0000000000000000001 / 1.00002

open A90N15.Low (count)
open A88N10 (W_nn eps)
open C86N05 (strip W)
open private Article169.E90N02.per_product Article169.E90N02.count from E90N02
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15
variable {a b c e l u : ℝ} {i : ℕ}

theorem partner (hn : threshold ≤ N) (pr : r.Prime) (ps : s.Prime)
    (hz : 1/3 ≤ 1-size N r-size N s) :
    count N (r*s) ≤ 1.00002 * effective N / (r*s:ℕ) /
      ((1-size N r-size N s) * log N) := by
  have h := Article169.E90N02.per_product hn pr ps hz
  rw [show 1.00002 * effective N = 1.0000000000000000001 * (N:ℝ) by
    unfold effective; ring]
  refine le_trans ?_ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨hb,ht⟩ := mem_filter.mp ht
  obtain ⟨hr,pt,hbig⟩ := mem_filter.mp hb
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,pt,
    (rpow_le_rpow_of_exponent_le hN (by norm_num : (371/1149:ℝ) ≤ 0.333332)).trans_lt hbig⟩,ht⟩


namespace Small
open A90N15.Low (ys row reduction row_nonneg)
open private Article169.A90N15.Low.den Article169.A90N15.Low.Q Article169.A90N15.Low.kernel_bound Article169.A90N15.Low.den_pos Article169.A90N15.Low.T Article169.A90N15.Low.area Article169.A90N15.Low.area_lower Article169.A90N15.Low.strip_mass_low Article169.A90N15.Low.inner Article169.A90N15.Low.node Article169.A90N15.Low.charge Article169.A90N15.Low.node_bounds Article169.A90N15.Low.corrections Article169.A90N15.Low.rounded Article169.A90N15.Low.acc0 Article169.A90N15.Low.acc1 Article169.A90N15.Low.acc2 from A90N15
private lemma pointwise (hn : threshold ≤ N) (ha : 0.043 ≤ a) (hu : b ≤ 0.10)
    (hr : r ∈ strip N a b) (hs : s ∈ ys N r) :
    Article169.A90N15.Low.den a * count N (r*s) ≤
      (1.00002 * effective N / log N) * (W N r * (W N s * Article169.A90N15.Low.Q a (size N s))) := by
  obtain ⟨hr,hl,hb⟩ := mem_filter.mp hr
  obtain ⟨hs,hy,ht⟩ := mem_filter.mp hs
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hz : 1/3 ≤ 1-size N r-size N s := by linarith only [hb,hu,ht]
  have hd := Article169.A90N15.Low.kernel_bound ha hl (hb.trans hu) hy ht
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  refine (mul_le_mul_of_nonneg_right hd (show 0 ≤ count N (r*s)
    from Nat.cast_nonneg _)).trans ?_
  have hd0 := (Article169.A90N15.Low.den_pos ha (hl.trans (hb.trans hu))).le.trans hd
  refine (mul_le_mul_of_nonneg_left (partner hn pr ps hz) hd0).trans_eq ?_
  rw [Nat.cast_mul,W,W]
  field_simp



private lemma strip_bound (hn : threshold ≤ N) (ha : 0.043 ≤ a)
    (hab : a ≤ b) (hu : b ≤ 0.10) :
    Article169.A90N15.Low.den a * (∑ r ∈ strip N a b, row N r) ≤
      (1.00002 * effective N / log N) * ((b-a+eps)*(Article169.A90N15.Low.area a+eps)) := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hp : 0 ≤ 1.00002 * effective N / log N := by have := eff_nn N; positivity
  have ht : 0.334 ≤ Article169.A90N15.Low.T a := by unfold Article169.A90N15.Low.T; linarith only [hab,hu]
  have hs : 0 ≤ Article169.A90N15.Low.area a + eps := by
    linarith only [Article169.A90N15.Low.area_lower (hab.trans hu),ht,show 0 ≤ eps by norm_num [eps]]
  unfold row
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Article169.A90N15.Low.strip_mass_low hn ha hab) hs) hp)
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_sum]
  refine (sum_le_sum (s := ys N r) fun s h => pointwise hn ha hu hr h).trans ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Article169.A90N15.Low.inner hn ha (hab.trans hu) (mem_filter.mp hr).2.1) (W_nn _ _)) hp



private lemma cell_bound (hn : threshold ≤ N) (hl : 21500 ≤ i) (hi : i < 50000) :
    ∑ r ∈ strip N (Article169.A90N15.Low.node i) (Article169.A90N15.Low.node (i+1)), row N r ≤
      ((Article169.A90N15.Low.charge i:ℝ) / 10^12) * (effective N / log N) := by
  obtain ⟨ha,hab,hu⟩ := Article169.A90N15.Low.node_bounds hl hi
  apply le_of_mul_le_mul_left _ (Article169.A90N15.Low.den_pos ha (hab.trans hu))
  refine (strip_bound hn ha hab hu).trans ?_
  have h := mul_le_mul_of_nonneg_right ((Article169.A90N15.Low.corrections hl hi).trans (Article169.A90N15.Low.rounded hl hi))
    (div_nonneg (eff_nn N) (log_natCast_nonneg N))
  rw [mul_div_assoc]
  linarith only [h]

private lemma grid (hn : threshold ≤ N) (l n : ℕ)
    (hl : 21500 ≤ l) (hu : l+n ≤ 50000) (hn' : 0 < n) :
    ((region (box N (Article169.A90N15.Low.node l) (Article169.A90N15.Low.node (l+n))) (lastBand N) N).card : ℝ) ≤
      ((A88N15.accumulate (fun i => Article169.A90N15.Low.charge (l+i)) n : ℝ) / 10^12) * (effective N/log N) := by
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  have h := Article169.A88N15.cover (row_nonneg N)
    (fun i => Article169.A90N15.Low.node (l+i)) (strip N) hsub n hn'
  refine ((reduction N _ _).trans h).trans ?_
  have hh := sum_le_sum (s := range n) fun i hi =>
    cell_bound hn (i:=l+i) (by omega) (by have := mem_range.mp hi; omega)
  rw [← sum_mul,← sum_div,Article169.A88N15.sum_acc] at hh
  exact hh


theorem volume0 (hn : threshold ≤ N) :
    ((region (box N 0.043 0.058) (lastBand N) N).card : ℝ) ≤
      0.192773215051 * (effective N/log N) := by
  have h := grid hn 21500 7500 (by decide) (by decide) (by decide)
  rw [Article169.A90N15.Low.acc0,show Article169.A90N15.Low.node 21500 = 0.043 by norm_num [Article169.A90N15.Low.node],
    show Article169.A90N15.Low.node (21500+7500) = 0.058 by norm_num [Article169.A90N15.Low.node]] at h
  norm_num at h ⊢
  exact h

theorem volume1 (hn : threshold ≤ N) :
    ((region (box N 0.058 0.078) (lastBand N) N).card : ℝ) ≤
      0.185301106366 * (effective N/log N) := by
  have h := grid hn 29000 10000 (by decide) (by decide) (by decide)
  rw [Article169.A90N15.Low.acc1,show Article169.A90N15.Low.node 29000 = 0.058 by norm_num [Article169.A90N15.Low.node],
    show Article169.A90N15.Low.node (29000+10000) = 0.078 by norm_num [Article169.A90N15.Low.node]] at h
  norm_num at h ⊢
  exact h

theorem volume2 (hn : threshold ≤ N) :
    ((region (box N 0.078 0.100) (lastBand N) N).card : ℝ) ≤
      0.149223633944 * (effective N/log N) := by
  have h := grid hn 39000 11000 (by decide) (by decide) (by decide)
  rw [Article169.A90N15.Low.acc2,show Article169.A90N15.Low.node 39000 = 0.078 by norm_num [Article169.A90N15.Low.node],
    show Article169.A90N15.Low.node (39000+11000) = 0.100 by norm_num [Article169.A90N15.Low.node]] at h
  norm_num at h ⊢
  exact h


end Small

namespace Outer
open B90N15 (node V L U charge start stop ends band_mem points)
open A90N15.Out (row ys row_nn)
open A90N15 (support)
open private Article169.B90N15.den Article169.B90N15.Q Article169.B90N15.kernel_bound Article169.B90N15.den_lower Article169.B90N15.d_lower Article169.B90N15.T Article169.B90N15.area Article169.B90N15.area_nn Article169.B90N15.inner Article169.B90N15.rounded from B90N15
private lemma pointwise (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hu : b ≤ 1/3)
    (hc : 0.21 ≤ l) (hlo : l ≤ max a c)
    (hr : r ∈ strip N a b) (hs : s ∈ ys N r c e) :
    Article169.B90N15.den a l * count N (r*s) ≤
      (1.00002 * effective N / log N) * (W N r * (W N s * Article169.B90N15.Q a l (size N s))) := by
  obtain ⟨hr,hl,hb⟩ := mem_filter.mp hr
  obtain ⟨hs,hy',ht'⟩ := mem_filter.mp hs
  have hy := hlo.trans ((max_le_max hl le_rfl).trans hy')
  have ht := ht'.trans (min_le_left _ _)
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hz : 1/3 ≤ 1-size N r-size N s := by linarith only [hb,hu,ht]
  have hd := Article169.B90N15.kernel_bound ha hl (hb.trans hu) hc hy ht
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  refine (mul_le_mul_of_nonneg_right hd (show 0 ≤ count N (r*s)
    from Nat.cast_nonneg _)).trans ?_
  have hd0 : 0 ≤ Article169.B90N15.den a l := le_trans (by norm_num) (Article169.B90N15.den_lower ha (hl.trans (hb.trans hu))
    (Article169.B90N15.d_lower (hl.trans (hb.trans hu)) hc (by unfold Article169.B90N15.T; linarith only [hy,ht,hl])))
  refine (mul_le_mul_of_nonneg_left (partner hn pr ps hz) (hd0.trans hd)).trans_eq ?_
  rw [Nat.cast_mul,W,W]
  field_simp



private lemma strip_bound (hn : threshold ≤ N) (ha : 0.10 ≤ a)
    (hab : a ≤ b) (hu : b ≤ 1/3) (hc : 0.21 ≤ l) (hlo : l ≤ max a c)
    (hlu : l ≤ u) (hut : u ≤ Article169.B90N15.T a) (hm : min (Article169.B90N15.T a) e ≤ u) :
    Article169.B90N15.den a l * (∑ r ∈ strip N a b, row N c e r) ≤
      (1.00002 * effective N / log N) * ((b-a+eps)*(Article169.B90N15.area a l u+eps)) := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hp : 0 ≤ 1.00002 * effective N / log N := by have := eff_nn N; positivity
  have hs : 0 ≤ Article169.B90N15.area a l u + eps := add_nonneg
    (Article169.B90N15.area_nn (Article169.B90N15.d_lower (hab.trans hu) hc (hlu.trans hut)) hlu hut) (by norm_num [eps])
  unfold row
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (C86N05.strip_mass hn ha hab) hs) hp)
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_sum]
  refine (sum_le_sum (s := ys N r c e) fun s h => pointwise hn ha hu hc hlo hr h).trans ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Article169.B90N15.inner hn ha (hab.trans hu) hc hlo hlu hut hm (mem_filter.mp hr).2.1) (W_nn _ _)) hp

private lemma cell (hn : threshold ≤ N) {C E : ℕ}
    (hC : 70560 ≤ C) (hl : 33600 ≤ i) (hi : i < 112000) :
    ∑ r ∈ strip N (node i) (node (i+1)), row N (node C) (node E) r ≤
      ((charge C E i:ℝ) / 10^12) * (effective N / log N) := by
  have h1 : 141120 ≤ L i C := by unfold L V; omega
  have h2 : L i C ≤ U i C E := by unfold U L; omega
  have h3 : U i C E ≤ V i := min_le_left _ _
  have h4 : L i C ≤ max (2*i) (2*C) := min_le_right _ _
  have h5 : min (V i) (2*E) ≤ U i C E := min_le_min le_rfl (le_max_right _ _)
  have hV : (V i:ℝ) = 336000-i := by
    unfold V; rw [Nat.cast_sub (show i ≤ 336000 by omega)]; norm_num
  have hx : (33600:ℝ) ≤ i := by exact_mod_cast hl
  have hy : (i:ℝ) ≤ 111999 := by exact_mod_cast (show i ≤ 111999 by omega)
  have ha : 0.10 ≤ node i := by unfold node; linarith
  have hab : node i ≤ node (i+1) := by unfold node; push_cast; linarith
  have hb : node (i+1) ≤ 1/3 := by unfold node; push_cast; linarith
  have hc : (0.21:ℝ) ≤ (L i C:ℝ)/672000 := by
    linarith only [show (141120:ℝ) ≤ L i C by exact_mod_cast h1]
  have hlu : (L i C:ℝ)/672000 ≤ (U i C E:ℝ)/672000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h2) (by norm_num)
  have hut : (U i C E:ℝ)/672000 ≤ Article169.B90N15.T (node i) := by
    unfold Article169.B90N15.T node
    linarith only [hV,Nat.cast_le (α:=ℝ) |>.mpr h3]
  have hlo : (L i C:ℝ)/672000 ≤ max (node i) (node C) := by
    unfold node
    have h := Nat.cast_le (α:=ℝ) |>.mpr h4
    push_cast at h
    rcases max_choice (2*(i:ℝ)) (2*C) with h'|h'
    · rw [h'] at h
      exact le_max_of_le_left (by linarith only [h])
    rw [h'] at h
    exact le_max_of_le_right (by linarith only [h])
  have hm : min (Article169.B90N15.T (node i)) (node E) ≤ (U i C E:ℝ)/672000 := by
    unfold Article169.B90N15.T node
    have h := Nat.cast_le (α:=ℝ) |>.mpr h5
    push_cast at h
    rcases min_choice (V i:ℝ) (2*E) with h'|h'
    · rw [h'] at h
      exact min_le_of_left_le (by linarith only [h,hV])
    rw [h'] at h
    exact min_le_of_right_le (by linarith only [h])
  have hd := Article169.B90N15.d_lower (hab.trans hb) hc (hlu.trans hut)
  have hd' := Article169.B90N15.den_lower ha (hab.trans hb) hd
  have hA := Article169.B90N15.area_nn hd hlu hut
  have step : node (i+1)-node i = 1/336000 := by unfold node; push_cast; ring
  have hmain := Article169.B90N15.rounded hl hi h1 h2 h3
  have hcorr : 1.00002 * ((node (i+1)-node i+eps) *
      (Article169.B90N15.area (node i) ((L i C:ℝ)/672000) ((U i C E:ℝ)/672000)+eps)) ≤
      Article169.B90N15.den (node i) ((L i C:ℝ)/672000) * ((charge C E i:ℝ) / 10^12) := by
    rw [step,eps,charge]
    linarith only [hmain,hA,hd']
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by norm_num) hd')
  refine (strip_bound hn ha hab hb hc hlo hlu hut hm).trans ?_
  have h := mul_le_mul_of_nonneg_right hcorr
    (div_nonneg (eff_nn N) (log_natCast_nonneg N))
  rw [mul_div_assoc]
  linarith only [h]

theorem grid (hn : threshold ≤ N) {C E : ℕ} (hC : 70560 ≤ C) (l n : ℕ)
    (hl : 33600 ≤ l) (hu : l+n ≤ 112000) (hn' : 0 < n) :
    ∑ r ∈ strip N (node l) (node (l+n)), row N (node C) (node E) r ≤
      ((points C E l n : ℝ) / 10^12) * (effective N/log N) := by
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  refine (Article169.A88N15.cover (row_nn N (node C) (node E))
    (fun i => node (l+i)) (strip N) hsub n hn').trans ?_
  have hh := sum_le_sum (s := range n) fun i hi =>
    cell hn (E:=E) hC (i:=l+i) (by omega) (by have := mem_range.mp hi; omega)
  rw [← sum_mul,← sum_div,Article169.A88N15.sum_acc] at hh
  exact hh

theorem volume (hn : threshold ≤ N) {z : Key} (hz : z ∈ outerKeys) :
    ((region (support N z) (lastBand N) N).card : ℝ) ≤
      ((areaUnits z:ℝ) / 10^12) * (effective N/log N) := by
  obtain ⟨hk,hi,hu⟩ := mem_filter.mp hz
  obtain ⟨hr,_,hj,_⟩ := mem_filter.mp hk
  obtain ⟨ha,hb,hc⟩ := ends.1 z.1 (mem_range.mpr (by omega)) hi
  have hd := ends.2 z.2 (mem_product.mp hr).2 hj
  have hg := grid hn (E:=start (z.2+1)) hd (start z.1) (stop z.1-start z.1) ha
    (by omega) (by omega)
  rw [Nat.add_sub_of_le hb.le] at hg
  refine le_trans ?_ hg
  let F (r : ℕ) := ys N r (node (start z.2)) (node (start (z.2+1)))
  let D := (strip N (node (start z.1)) (node (stop z.1))).sigma F
  have hs : support N z ⊆ D.image C86N05.mulPair := by
    intro m hm
    obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,h1,h2,hlow,h3,h4⟩ := mem_filter.mp h
    change 0.043 ≤ size N r at hlow
    change size N r ≤ size N s at h3
    change size N r + 2 * size N s ≤ 1 at h4
    have hx := band_mem (N:=N) (r:=r) hi h1 (by linarith only [hlow,h3,h4])
    have hy := band_mem (N:=N) (r:=s) (show 3 ≤ z.2 by omega) h2 (by linarith only [hlow,h3,h4])
    have hh : size N r ≤ node (stop z.1) := by
      unfold stop
      rcases min_choice 112000 (start (z.1+1)) with h5|h5
      · rw [h5]; unfold node; push_cast; linarith only [hlow,h3,h4]
      rw [h5]; exact hx.2
    exact mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hp).1,hx.1,hh⟩,
      mem_filter.mpr ⟨(mem_product.mp hp).2,max_le h3 hy.1,
        le_min (by linarith only [h4]) hy.2⟩⟩,rfl⟩
  have heq : (region (support N z) (lastBand N) N).card =
      ∑ m ∈ support N z, (A88N05.partners (lastBand N) N m).card := by
    unfold region A88N05.partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ support N z, count N m) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  refine (sum_image_le_of_nonneg (f := count N) (fun _ _ => Nat.cast_nonneg _)).trans ?_
  unfold D
  rw [sum_sigma]
  exact le_rfl


end Outer

open Article169.A92N15.Small (volume0 volume1 volume2)
open Outer (volume)
theorem price_bound {v : ℝ}
    (h : ((region S (lastBand N) N).card : ℝ) ≤ v * (effective N/log N)) :
    price N S ≤ (tariff * v + 1/10^99) * H N := by
  have hh := mul_le_mul_of_nonneg_left h (rate_nn N)
  rw [show rate N * (v * (effective N/log N)) = tariff * v * H N by
    unfold rate H effective tariff; ring] at hh
  unfold price
  linarith only [hh]


namespace Corner
open B90N15 (node points charge)
open A90N15 (pairs Witness)
open A90N15.Out (ys row)
open C89N08 (kept value tags units)
variable {t : ℕ}

def key : Key := (11,11)
def delta : ℝ := 0.208898838
theorem key_mem : key ∈ outerKeys := by decide +kernel

def short (N : ℕ) : Finset ℕ :=
  ((pairs N key).filter fun v => size N v.1 ≤ 0.333).image fun v => v.1*v.2

theorem valid (hn : threshold ≤ N) : Valid N (short N) := by
  intro m hm
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  exact valid_outer hn key_mem _ (mem_image.mpr ⟨v,(mem_filter.mp hv).1,rfl⟩)

def partialUnits := points 107520 112224 107520 4368

/-- Only the final 112 increments need a new integer check. -/
private theorem tail :
    A88N15.accumulate (fun i => charge 107520 112224 (107520+(4368+i))) 112 = 2270303 := by
  decide +kernel

private theorem add_part (f : ℕ → ℕ) (a b : ℕ) :
    A88N15.accumulate f (a+b) = A88N15.accumulate f a +
      A88N15.accumulate (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [A88N15.accumulate]
  | succ b ih =>
    rw [← Nat.add_assoc,A88N15.accumulate,ih,Nat.add_assoc]
    rfl

theorem split_units : areaUnits key = partialUnits + 2270303 := by
  change A88N15.accumulate (fun i => charge 107520 112224 (107520+i)) (4368+112) = _
  rw [add_part,tail]
  rfl

theorem short_volume (hn : threshold ≤ N) :
    ((region (short N) (lastBand N) N).card : ℝ) ≤
      ((partialUnits:ℝ)/10^12) * (effective N/log N) := by
  have hg := Outer.grid hn (E:=112224) (C:=107520) (by decide) 107520 4368
    (by decide) (by decide) (by decide)
  rw [show node 107520 = 0.320 by norm_num [node],
    show node (107520+4368) = 0.333 by norm_num [node],
    show node 112224 = 0.334 by norm_num [node]] at hg
  refine le_trans ?_ hg
  let F (r : ℕ) := ys N r 0.320 0.334
  let X := (strip N 0.320 0.333).sigma F
  have sub : short N ⊆ X.image C86N05.mulPair := by
    intro m hm
    obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hm
    obtain ⟨h,hr⟩ := mem_filter.mp h
    obtain ⟨hp,h1,h2,hl,h3,h4⟩ := mem_filter.mp h
    change 0.043 ≤ size N r at hl
    change size N r ≤ size N s at h3
    change size N r + 2 * size N s ≤ 1 at h4
    have hx := B90N15.band_mem (N:=N) (r:=r) (i:=11) (by decide) h1 (by linarith only [h3,h4])
    have hy := B90N15.band_mem (N:=N) (r:=s) (i:=11) (by decide) h2 (by linarith only [hl,h4])
    norm_num [B90N15.node_start,B90N15.edge,List.getD] at hx hy
    exact mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hp).1,
      by linarith only [hx.1],hr⟩,mem_filter.mpr ⟨(mem_product.mp hp).2,
      max_le h3 (by linarith only [hy.1]),le_min (by linarith only [h4])
        (by linarith only [hy.2])⟩⟩,rfl⟩
  have heq : (region (short N) (lastBand N) N).card =
      ∑ m ∈ short N, (A88N05.partners (lastBand N) N m).card := by
    unfold region A88N05.partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ short N, count N m) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  refine (sum_image_le_of_nonneg (f := count N) (fun _ _ => Nat.cast_nonneg _)).trans ?_
  unfold X
  rw [sum_sigma]
  exact le_rfl

lemma label11 (ha : 0.320 ≤ size N t) (hb : size N t < 0.334) :
    label N t = 11 := by
  have hu := A90N15.below_edge (N:=N) (r:=t) (b:=334) (by push_cast; linarith only [hb])
  norm_num [C89N08.edges] at hu
  refine le_antisymm hu ?_
  unfold label
  refine le_min (by decide) ?_
  calc
    11 = (((C89N08.edges : List ℝ).filter fun a => a ≤ (320:ℝ)).length) := by
      norm_num [C89N08.edges]
    _ ≤ _ := by
      refine A90N15.filter_le _ _ ?_ (C89N08.edges : List ℝ)
      intro a h
      simp only [decide_eq_true_eq] at h ⊢
      linarith only [ha,h]

lemma full_fee : pay 11 11 = 0.582202324 := by
  have h : cents 11 11 = 582202324 := by decide +kernel
  norm_num [pay,h]

lemma reduced (h : Witness N p r s t) (h1 : label N r = 11) (h2 : label N s = 11)
    (hx : 0.333 ≤ size N r) :
    tripleAt N (N-p) ≤ 0.373303486 := by
  by_cases hk : kept N (N-p)
  · have hxy : size N (N-p) = size N r + size N s + size N t := by
      have hr0 := h.pr.pos
      have hs0 := h.ps.pos
      have ht0 := h.pt.pos
      rw [← h.eq]
      simp only [size,Nat.cast_mul,log_mul (by positivity : (r:ℝ)*s ≠ 0)
        (by positivity : (t:ℝ) ≠ 0),log_mul (by positivity : (r:ℝ) ≠ 0)
        (by positivity : (s:ℝ) ≠ 0),add_div]
    have h3 : label N t = 11 := label11 (by linarith only [h.high])
      (by linarith only [hx,h.order,hxy,hk.2.2.1])
    have same : ∀ i ∈ tags N (N-p), i = 11 := by
      intro i hi
      rw [tags,List.mem_insertionSort] at hi
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
      have pq := Nat.prime_of_mem_primeFactorsList hq
      have hd := Nat.dvd_of_mem_primeFactorsList hq
      rw [← h.eq] at hd
      rcases pq.dvd_mul.mp hd with hh|hh
      · rcases pq.dvd_mul.mp hh with hd'|hd'
        · exact ((Nat.prime_dvd_prime_iff_eq pq h.pr).mp hd') ▸ h1
        · exact ((Nat.prime_dvd_prime_iff_eq pq h.ps).mp hd') ▸ h2
      exact ((Nat.prime_dvd_prime_iff_eq pq h.pt).mp hh) ▸ h3
    by_cases hl : (N-p).primeFactorsList.length = 3
    · have ht : (tags N (N-p)).length = 3 := by simpa [tags] using hl
      have eq : tags N (N-p) = [11,11,11] := by
        generalize tags N (N-p) = w at ht same ⊢
        match w with
        | [x,y,z] => rw [same x (by simp),same y (by simp),same z (by simp)]
        | [] | [_] | [_,_] | _::_::_::_::_ => simp at ht
      have hu : units [11,11,11] = 373303486 := by decide +kernel
      norm_num [tripleAt,hl,value,hk,eq,hu]
    norm_num [tripleAt,hl]
  unfold tripleAt
  split <;> norm_num [value,hk]
end Corner

theorem tiny_bound (hn : threshold ≤ N) (he : Even N) :
    smallSum N ≤ 0.606877338373544492 * H N := by
  have hw : smallSum N ≤ ∑ i ∈ range 3, debit i * price N (panel N i) := by
    refine weighted hn he _ _ _ (fun p => if tiny N p then tripleAt N (N-p) else 0)
      ?_ (fun i _ => debit_nn i) ?_
    · intro i hi
      unfold panel
      split <;> apply valid_low hn <;> norm_num
    intro p hp hf
    by_cases ht : tiny N p
    · rw [ite_eq_left ht] at hf ⊢
      obtain ⟨r,s,t,h⟩ := extract hp hf
      exact select_panel hn hp h (h.isTiny.mp ht)
    simp [ht] at hf
  simp only [sum_range_succ,sum_range_zero,zero_add,panel,debit] at hw
  have h0 := price_bound (volume0 hn)
  have h1 := price_bound (volume1 hn)
  have h2 := price_bound (volume2 hn)
  unfold tariff at h0 h1 h2
  linarith only [hw,h0,h1,h2,P13.hpos (above hn)]



open Corner (key key_mem delta short partialUnits)

def quote (N : ℕ) (a : Key) : ℝ :=
  (tariff * ((areaUnits a:ℝ)/10^12) + 1/10^99) * H N

def fare (a : Key) : ℝ := pay a.1 a.2 - if a = key then delta else 0
def premium (N p : ℕ) := if p ∈ imagePrimes N (short N) then delta else 0

lemma fare_nn (a : Key) : 0 ≤ fare a := by
  by_cases h : a = key
  · subst a
    simp only [fare,ite_true]
    change 0 ≤ pay 11 11 - delta
    rw [Corner.full_fee]
    norm_num [delta]
  rw [fare,ite_eq_right h,sub_zero]
  unfold pay
  positivity

lemma premium_nn (N p : ℕ) : 0 ≤ premium N p := by
  unfold premium
  split <;> norm_num [delta]

lemma charge_split {t : ℕ} (hn : threshold ≤ N) (hp : p ∈ primes N)
    (h : A90N15.Witness N p r s t) :
    tripleAt N (N-p) - premium N p ≤ fare (label N r,label N s) := by
  unfold fare
  split
  · rename_i hk
    have h1 : label N r = 11 := congrArg Prod.fst hk
    have h2 : label N s = 11 := congrArg Prod.snd hk
    change tripleAt N (N-p) - premium N p ≤ pay (label N r) (label N s) - delta
    rcases le_total (size N r) 0.333 with hx|hx
    · have hm := h.membership hp
      rw [hk] at hm
      have hmem : p ∈ imagePrimes N (short N) :=
        A90N15.enter043 hn hp h.pr h.ps h.pt h.low (by linarith only [h.mid]) h.high h.eq
          (mem_image.mpr ⟨(r,s),mem_filter.mpr ⟨hm,hx⟩,rfl⟩)
      rw [premium,ite_eq_left hmem]
      exact sub_le_sub h.fee le_rfl
    rw [h1,h2,Corner.full_fee,delta]
    linarith only [Corner.reduced h h1 h2 hx,premium_nn N p]
  rw [sub_zero]
  exact (sub_le_self _ (premium_nn N p)).trans h.fee

lemma premium_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ primes N, premium N p) + 0.000003794033388195 * H N ≤ delta * quote N key := by
  have hd : 0 ≤ delta := by norm_num [delta]
  have sub : ((primes N).filter fun p => p ∈ imagePrimes N (short N)) ⊆
      imagePrimes N (short N) := fun _ hp => (mem_filter.mp hp).2
  have h := mul_le_mul_of_nonneg_left (((Nat.cast_le (α:=ℝ)).mpr (card_le_card sub)).trans
    ((cap hn he (Corner.valid hn)).trans (price_bound (Corner.short_volume hn)))) hd
  unfold premium
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  refine (add_le_add h le_rfl).trans ?_
  rw [quote,Corner.split_units,Nat.cast_add]
  unfold delta tariff
  linarith only [P13.hpos (above hn)]

def cost (N : ℕ) (a : Key) := pay a.1 a.2 * quote N a
def outerPrice (N : ℕ) := ∑ a ∈ outerKeys, cost N a

lemma split_prices (hn : threshold ≤ N) :
    (∑ a ∈ outerKeys, fare a * price N (A90N15.support N a)) ≤
      outerPrice N - delta * quote N key := by
  have hs : (∑ a ∈ outerKeys, fare a * price N (A90N15.support N a)) ≤
      ∑ a ∈ outerKeys, fare a * quote N a :=
    sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (price_bound (volume hn ha)) (fare_nn a)
  refine hs.trans_eq ?_
  simp only [fare,sub_mul,sum_sub_distrib,ite_mul,zero_mul]
  rw [sum_ite_eq' _ key,ite_eq_left key_mem]
  rfl

theorem outer_bound (hn : threshold ≤ N) (he : Even N) :
    triples N - smallSum N + 0.000003794033388195 * H N ≤ outerPrice N := by
  have hcore : triples N - smallSum N - (∑ p ∈ primes N, premium N p) ≤
      ∑ a ∈ outerKeys, fare a * price N (A90N15.support N a) := by
    unfold triples signed smallSum
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine weighted hn he outerKeys (A90N15.support N) fare
      _ (fun _ ha => valid_outer hn ha) (fun a _ => fare_nn a) ?_
    intro p hp hf
    by_cases ht : tiny N p
    · rw [ite_eq_left ht,sub_self] at hf
      linarith only [hf,premium_nn N p]
    rw [ite_eq_right ht,sub_zero] at hf ⊢
    have hf' : 0 < tripleAt N (N-p) := by linarith only [hf,premium_nn N p]
    obtain ⟨r,s,t,h⟩ := extract hp hf'
    have hx := le_of_not_gt (fun hx => ht (h.isTiny.mpr hx))
    have hi : label N r ≤ 11 := by
      have hu := mem_range.mp (label_mem N r)
      by_contra! hh
      have hl := last (N:=N) (s:=r) (by omega)
      linarith only [hl,h.top,h.order]
    have hpos := lt_of_lt_of_le hf' h.fee
    have hc : 0 < cents (label N r) (label N s) := by
      unfold pay at hpos
      exact_mod_cast (div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 1000000000)).mp hpos
    exact ⟨(label N r,label N s),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨label_mem _ _,label_mem _ _⟩,mono_label h.order,h.index,hc⟩,
      index_high hx,hi⟩,h.output hn hp,charge_split hn hp h⟩
  
  linarith only [hcore,split_prices hn,premium_bound hn he]

theorem outer_total (hn : threshold ≤ N) :
    outerPrice N ≤ 2.683676522779688574 * H N := by
  let g (a : Key) := cents a.1 a.2
  have h (a : Key) (_ha : a ∈ outerKeys) : cost N a ≤
      ((↑(g a * areaUnits a) : ℝ) * (tariff / 10^21) + (g a:ℝ) / 10^108) * H N := by
    unfold cost quote
    apply le_of_eq
    rw [Nat.cast_mul]
    unfold g pay
    ring
  have hs := sum_le_sum h
  rw [← sum_mul,sum_add_distrib,← sum_mul,← sum_div,← Nat.cast_sum,← Nat.cast_sum] at hs
  unfold g at hs
  rw [evaluation.1,evaluation.2.1] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num [tariff]) (P13.hpos (above hn)).le)



theorem triples_bound (hn : threshold ≤ N) (he : Even N) :
    triples N ≤ 3.290550067119844871 * H N := by
  linarith only [outer_bound hn he,outer_total hn,tiny_bound hn he]

theorem loss_bound (hn : threshold ≤ N) (he : Even N) :
    C89N08.switchLoss N ≤ -0.000743264372155129 * H N := by
  unfold C89N08.switchLoss C89N08.switchRate
  linarith only [triples_bound hn he]

theorem balance (hn : threshold ≤ N) (he : Even N) :
    1.014876528934155129 * H N + B90N07.recovery N ≤
      (D b170 N:ℝ) + B b170 N + linearLoss N := by
  have h := B90N07.exact_transfer N
  rw [P01.split b170,Nat.cast_add] at h
  unfold linearLoss C89N08.mainRate
  linarith only [h,triples_bound hn he]

theorem strong (hn : threshold ≤ N) (he : Even N) :
    1.01487652894597663080577459 * H N + B90N07.side3 N / 2000000000 +
      0.00000000000100475563326 * (H N / log N) <
      (D b170 N:ℝ) + B b170 N + linearLoss N := by
  linarith only [B90N07.strong hn he,B90N07.recovery_ge N,balance hn he]

/-- A counterexample at the original threshold must violate the joint budget. -/
theorem alternative (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    1.01487308968797663080577459 * H N + B90N07.side3 N / 2000000000 +
      0.00000000000100475563326 * (H N / log N) <
      (B b170 N:ℝ) + linearLoss N := by
  rcases lt_or_ge ((3439258:ℝ)/10^12 * H N) (D b170 N:ℝ) with hd|hd
  · exact Or.inl hd
  · exact Or.inr (by linarith only [strong hn he,hd])

#print axioms alternative
#print axioms Corner.split_units
#print axioms Corner.reduced
#print axioms premium_bound
#print axioms cap
#print axioms tiny_bound
#print axioms outer_total
#print axioms triples_bound
#print axioms loss_bound
#print axioms balance
#print axioms strong
end Article169.A92N15
