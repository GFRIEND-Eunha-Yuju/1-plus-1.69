import Close79
import A79N01
import Route57.G10

/-! Local payment of the rank-four remainder in the two intermediate
bands. Reuse the error partition of A79N16 and the incidence return of
A79N01 before estimating the remaining, disjoint charges. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000
open scoped Classical
namespace Article169.A80N01
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve Anchor57 Base59
open A79N01 (gain block residualFour restCost blockBill excess)
open A79N16 (debit orient fee fee_nn lower_error split_error)
open Window78 (shortNet shortCredit)
open Window79 (shortGain)
open private Article169.A77N16.shared Article169.A77N16.loss Article169.A77N16.loss_nn
  Article169.A77N16.shared_nn Article169.A77N16.exact0 from A77N16
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A76N13.family from A76N13
variable {N p i r q : ℕ} {z : ℕ × ℕ}

private theorem raw (hn : threshold ≤ N) (he : Even N) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / log N) +
      3 * Base58.triples N - debit N -
      0.6142 * Article169.A77N16.shared N - Short76.cost N + A78N16.rebate N + orient N + gain N <
      ((Band59.short N).card:ℝ) := by
  have ha := A79N16.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold debit Article169.A77N16.shared
  linarith only [ha,A79N01.aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    A79N16.fourth hn he,A79N16.priced hn he,P13.hpos (above hn),hq]


/-- Retain both branches of the new short gain and keep a separate
allowance for the two-prime moduli used below. -/
theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - shortNet N + shortGain N + gain N +
      0.3638 * A79N16.fee N 2 < ((Band59.short N).card:ℝ) := by
  have hb : debit N + 1.9758 * A79N16.fee N 2 + 3.00000000000003 * A79N16.fee N 3 ≤
      4.00000000000004 * totalErr N := by
    unfold debit
    linarith only [split_error N,fee_nn N 1,fee_nn N 2,fee_nn N 3]
  unfold shortNet shortCredit A78N16.saved
  rw [shortGain,add_max,max_add,max_add]
  apply max_lt
  · linarith only [raw hn he,Article169.A77N16.exact0 hn he,Article169.A77N16.shared_nn N,
      lower_error hn he,A79N16.strip_price hn he,hb,
      div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]
  · linarith only [raw hn he,Article169.A77N16.exact0 hn he,Article169.A77N16.shared_nn N,
      lower_error hn he,A79N08.strip_price hn he,hb,fee_nn N 2,
      div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

#print axioms short

open private Article169.A79N01.block_data Article169.A79N01.misses from A79N01
open private Article169.BG10.block Article169.BG10.inside from Route57.G10
open private Article169.BN15.local_pos from Route58.N15
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.A76N11.range_s Article169.A76N11.factor Article169.A76N11.rect_sub from A76N11
open private Article169.B76N03.side Article169.B76N03.factor Article169.B76N03.gap from B76N03
open private Article169.BQ11.product_eq from Route60.Q11
open private Article169.R64A03.price_pair from R64A03
open private Article169.A79N16.bag_card from A79N16
open private Article169.R70A13.bag_label from R70A13
attribute [local irreducible] Mertens52.eps

def tailRate (N : ℕ) (z : ℕ × ℕ) :=
  (1877/6000 - V04.size N z.1 - V04.size N z.2) / (0.178 + V04.size N z.1)

theorem rate_eq (hz : z ∈ A79N01.block N) :
    R70A04.price N z - Panel74.residue N z = tailRate N z ∧
    0 ≤ tailRate N z ∧ tailRate N z ≤ 0.22281 := by
  obtain ⟨_,hl,hu⟩ := Article169.A79N01.block_data hz
  have hr := BM19.band_size (mem_product.mp
    (mem_filter.mp (mem_filter.mp (A79N01.outer_sub N (A79N01.block_sub N hz))).1).1).1
  unfold ordinary at hr
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith only [hr.1]
  unfold tailRate
  refine ⟨?_,div_nonneg (by linarith only [hu,hr.2]) hd.le,
    (div_le_iff₀ hd).mpr (by linarith only [hl,hr.1])⟩
  unfold Panel74.residue R70A01.fee BN11.price Base57.pay Base57.y
    R70A04.price R70A04.share R66A12.high
  rw [max_eq_left (show V04.size N z.2 - 0.2945 ≤ 0 by linarith only [hu]),
    max_eq_right (show (0:ℝ) ≤ 0.2945/3 - 0 by norm_num),
    max_eq_right (show (0:ℝ) ≤ 0.2945 - V04.size N z.2 by linarith only [hu]),
    ← sub_div,max_eq_right (div_nonneg (by linarith only [hl,hr.1]) hd.le)]
  ring

open Range52 (edge)

private def W (N i : ℕ) := ∑ p ∈ J12a.band N i, Z13.a p
private def M (N i : ℕ) (b : ℝ) := ∑ p ∈ J12a.band N i, (b - V04.size N p) * Z13.a p

private theorem widths (hn : threshold ≤ N) (hi : i < 16) :
    0 ≤ W N i ∧ W N i ≤ (BL09.width i : ℝ) :=
  ⟨sum_nonneg fun _ hp ↦ Article169.BN15.local_pos hn hp,BL09.band_numeric hn hi⟩

private theorem upper_moment (hn : threshold ≤ N) (hi : i < 16)
    {b : ℝ} (hb : edge (i+1) ≤ b) :
    0 ≤ M N i b ∧ M N i b ≤ b * ((BL09.width i:ℝ) + 3/10^12) -
      (edge (i+1) - edge i - 1/10^12) := by
  obtain ⟨ha,hab⟩ := BL09.endpoints hi
  let S := Article169.BG10.block N (edge i) (edge (i+1))
  have sub : J12a.band N i ⊆ S := BL09.band_subset hn hi
  have h0 : (∑ q ∈ S, 1 / ((q:ℝ)-1)) ≤ (BL09.width i:ℝ) + 3/10^12 := by
    refine (BL09.interval_sharp hn ha hab).trans ?_
    linarith only [BD11.band_lower hn hi, BL09.band_numeric hn hi]
  have h1 : edge (i+1) - edge i - 1/10^12 ≤
      ∑ q ∈ S, V04.size N q / ((q:ℝ)-1) := BG10.moment_lower hn ha hab
  have pos (q : ℕ) (hq : q ∈ S) : 0 ≤ (b - V04.size N q) * Z13.a q := by
    obtain ⟨hp,hx⟩ := Article169.BG10.inside hn hq
    exact mul_nonneg (sub_nonneg.mpr (hx.trans hb)) (div_nonneg (by norm_num) hp)
  refine ⟨sum_nonneg fun _ hp ↦ pos _ (sub hp),?_⟩
  unfold M
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun q hq _ ↦ pos q hq)) ?_
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  simp only [Z13.a,mul_one_div]
  exact sub_le_sub (mul_le_mul_of_nonneg_left h0 (show 0 ≤ b by linarith only [ha,hab,hb])) h1

private def a (i : ℕ) : ℝ := if i = 6 then 0.085725098 else 0.073815389
private def b (i : ℕ) : ℝ := if i = 6 then 4.494794120 else 5.026534069
private def c (i : ℕ) : ℝ := if i = 6 then 3.906498859 else 4.446561796
private def d (i : ℕ) : ℝ := if i = 6 then 14.739725237 else 16.777452519

private def plane (i : ℕ) (x y : ℝ) := a i + b i*x + c i*y + d i*x*y
private def tangent (i : ℕ) := if i = 6 then (0.2290513:ℝ) else 0.2146913

/-- The tangent to 1 - D/u, followed by the chord for the anchor denominator. -/
private theorem major (i : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.017968) (hy : 0 ≤ y) :
    ((1877/6000 - 0.105 - 0.1953125 + x+y) / (0.283-x)) *
      (0.310059879/(0.1995865+x+y)) ≤ plane i x y := by
  let u := 0.1995865+x+y
  let D := (0.499899 - 1877/6000:ℝ)
  have hu : 0 < u := by unfold u; linarith
  have h0 : 0 < 0.283-x := by linarith
  have ht : 0 < tangent i := by unfold tangent; split <;> norm_num
  have h1 : 0.310059879 * (u-D) ≤
      0.283*(a i+c i*(x+y)) * u := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    have hs := sq_nonneg (u - tangent i)
    have hv := mul_nonneg (add_nonneg hx hy) hu.le
    unfold D
    by_cases h : i = 6 <;> simp only [tangent,a,c,h,ite_true,ite_false] at hs ⊢ <;>
      unfold u at hu hs hv ⊢ <;> linarith only [hs,hv,hu]
  have h2 : 0.283*(a i+c i*(x+y)) ≤ plane i x y * (0.283-x) := by
    have h := mul_nonneg hx (sub_nonneg.mpr hx')
    have hy' := mul_nonneg h hy
    have hxy := mul_nonneg hx hy
    unfold plane
    by_cases hi : i = 6 <;> simp only [a,b,c,d,hi,ite_true,ite_false] <;>
      linarith only [hx,h,hy',hxy]
  have hh := h1.trans (mul_le_mul_of_nonneg_right h2 hu.le)
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos h0 hu)]
  unfold u D at hh
  unfold u
  linarith only [hh]

private def dy (N q : ℕ) := 0.1953125 - V04.size N q
private def term (N i : ℕ) (z : ℕ × ℕ) :=
  plane i (BN15.gap N z.1) (dy N z.2) * Z13.a z.1 * Z13.a z.2

private theorem ranges (hn : threshold ≤ N) (hi : i = 6 ∨ i = 7) (hz : z ∈ pairs N i) :
    0 ≤ BN15.gap N z.1 ∧ BN15.gap N z.1 ≤ 0.017968 ∧ 0 ≤ dy N z.2 ∧
    BN15.actual N z.1 z.2 ≤ 0.310059879 / (0.1995865 + BN15.gap N z.1 + dy N z.2) := by
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
  have h := BM19.band_size hr
  unfold ordinary at h
  have h0 : 0 ≤ BN15.gap N z.1 := sub_nonneg.mpr h.2.le
  refine ⟨h0,by unfold BN15.gap; linarith only [h.1],?_⟩
  rcases hi with rfl|rfl
  · refine ⟨by unfold dy; linarith only [(Article169.A76N11.range_s hn hq).2],?_⟩
    rw [show 0.1995865 + BN15.gap N z.1 + dy N z.2 =
      0.499899 - (V04.size N z.1 + V04.size N z.2) by unfold dy BN15.gap; ring]
    exact Article169.A76N11.factor hn hr hq
  · have hy : 0 ≤ dy N z.2 := (Article169.B76N03.side hn hq).1
    refine ⟨hy,(Article169.B76N03.factor hn hr hq).trans ?_⟩
    exact div_le_div_of_nonneg_right (by norm_num) (by unfold dy at hy; unfold Article169.B76N03.gap; linarith only [h0,hy])

private theorem estimate_key (hn : threshold ≤ N) (hi : i = 6 ∨ i = 7) (hz : z ∈ pairs N i)
    (hs : z ∈ A79N01.block N) :
    tailRate N z * BN15.actual N z.1 z.2 ≤ plane i (BN15.gap N z.1) (dy N z.2) := by
  obtain ⟨h0,h1,h2,h3⟩ := ranges hn hi hz
  refine (mul_le_mul_of_nonneg_left h3 (rate_eq hs).2.1).trans ?_
  rw [show tailRate N z = (1877/6000 - 0.105 - 0.1953125 + BN15.gap N z.1 + dy N z.2) /
      (0.283-BN15.gap N z.1) by unfold tailRate BN15.gap dy; ring]
  exact major i h0 h1 h2

private theorem term_nn (hn : threshold ≤ N) (hi : i = 6 ∨ i = 7) (hz : z ∈ pairs N i) :
    0 ≤ term N i z := by
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨hx,_,hy,_⟩ := ranges hn hi hz
  refine mul_nonneg (mul_nonneg ?_ (Article169.BN15.local_pos hn hr))
    (Article169.BN15.local_pos hn hq)
  unfold plane a b c d
  split <;> positivity

private theorem integrate (N : ℕ) (hi : 1 ≤ i) :
    (∑ z ∈ pairs N i, term N i z) =
      a i * (W N 0 * W N i) + b i * (M N 0 0.105 * W N i) +
      c i * (W N 0 * M N i 0.1953125) + d i * (M N 0 0.105 * M N i 0.1953125) := by
  rw [Article169.BQ11.product_eq N hi]
  unfold W M
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun q _ ↦ ?_
  unfold term plane BN15.gap dy
  ring

private theorem numeric (hn : threshold ≤ N) (hi : i = 6 ∨ i = 7) :
    (∑ z ∈ pairs N i, term N i z) ≤
      if i = 6 then 0.003808730386 else 0.001686615533 := by
  have hw := widths hn (by decide : 0 < 16)
  have hx := upper_moment hn (by decide : 0 < 16)
    (show edge (0+1) ≤ 0.105 by norm_num [edge,Tables.edges,List.getD])
  have hv := widths hn (show i < 16 by omega)
  have hy := upper_moment hn (show i < 16 by omega)
    (show edge (i+1) ≤ 0.1953125 by rcases hi with rfl|rfl <;>
      norm_num [edge,Tables.edges,List.getD])
  have h0 := mul_le_mul hw.2 hv.2 hv.1 (hw.1.trans hw.2)
  have h1 := mul_le_mul hx.2 hv.2 hv.1 (hx.1.trans hx.2)
  have h2 := mul_le_mul hw.2 hy.2 hy.1 (hw.1.trans hw.2)
  have h3 := mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)
  rw [integrate _ (by omega)]
  rcases hi with rfl|rfl <;>
    norm_num [edge,Tables.edges,List.getD,BL09.width,a,b,c,d] at h0 h1 h2 h3 ⊢ <;>
    linarith only [h0,h1,h2,h3]

/-- Total positive charge left on the two bands before the ordered
prime quotients and the two-small-side rows are removed. -/
def gross (N : ℕ) := ∑ z ∈ A79N01.block N, tailRate N z * Anchor57.actual N z

private def costAt (N i : ℕ) (z : ℕ × ℕ) := BE11.base N * term N i z
private def gapAt (N i : ℕ) (z : ℕ × ℕ) :=
  max 0 (costAt N i z - tailRate N z * Anchor57.actual N z)

def returned (N : ℕ) := (∑ z ∈ A76N11.strip N true, gapAt N 6 z) +
  ∑ z ∈ B76N03.strip N, gapAt N 7 z

theorem returned_nonneg (N : ℕ) : 0 ≤ returned N :=
  add_nonneg (sum_nonneg fun _ _ ↦ le_max_left _ _) (sum_nonneg fun _ _ ↦ le_max_left _ _)

private theorem sieve_point (hn : threshold ≤ N) (he : Even N)
    (hi : i = 6 ∨ i = 7) (hz : z ∈ pairs N i) (hs : z ∈ A79N01.block N) :
    tailRate N z * Anchor57.actual N z + gapAt N i z ≤ costAt N i z +
      0.22281 * Article169.BM15.discrepancy N {z.1,z.2} := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  unfold gapAt costAt
  rw [add_max,add_zero,add_sub_cancel]
  have hdisc : 0 ≤ Article169.BM15.discrepancy N {z.1,z.2} := abs_nonneg _
  refine max_le ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num) hdisc))
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
  have hne := (mem_filter.mp hz).2
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  have hlev : Kernel53.factor true N ordinary (BE07.radius N {z.1,z.2}) ≤
      BN15.actual N z.1 z.2 := by
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have ha : Anchor57.actual N z ≤
      Ideal53.price true N (modulus {z.1,z.2}) ordinary (BE07.radius N {z.1,z.2}) (T09.X N) +
        Article169.BM15.discrepancy N {z.1,z.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {z.1,z.2}) (BE07.radius N {z.1,z.2})).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  have hp := Article169.R64A03.price_pair he pr pq hne hlev
  refine (mul_le_mul_of_nonneg_left (ha.trans (add_le_add hp le_rfl)) (rate_eq hs).2.1).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (rate_eq hs).2.2 hdisc)
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (estimate_key hn hi hz hs) (Article169.BN15.local_pos hn hr))
    (Article169.BN15.local_pos hn hq)) hb
  exact le_trans (le_of_eq (by unfold Z13.a; ring)) h

private def bandErr (N i : ℕ) := ∑ t ∈ bag N i, Article169.BM15.discrepancy N t

private theorem sieve_sum (hn : threshold ≤ N) (he : Even N)
    (hi : i = 6 ∨ i = 7) {S : Finset (ℕ × ℕ)} (hs : S ⊆ A79N01.block N)
    (ht : S ⊆ pairs N i) :
    (∑ z ∈ S, tailRate N z * Anchor57.actual N z) + (∑ z ∈ S, gapAt N i z) ≤
      (if i = 6 then 0.003808730386 else 0.001686615533) * BE11.base N +
        0.22281 * bandErr N i := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [← sum_add_distrib]
  refine (sum_le_sum (s := S) fun z hz ↦ sieve_point hn he hi (ht hz) (hs hz)).trans ?_
  unfold costAt bandErr
  rw [sum_add_distrib,← mul_sum,← mul_sum,bag,sum_image (R70A01.pair_inj (show i ≠ 0 by omega)),
    mul_comm _ (BE11.base N)]
  refine add_le_add (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg ht
    (fun z hz _ ↦ term_nn hn hi hz)).trans (numeric hn hi)) hb) ?_
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ ↦ abs_nonneg _)) (by norm_num)

private theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    bandErr N 6 + bandErr N 7 ≤ 1.00000000000001 * A79N16.fee N 2 := by
  have hd : Disjoint (bag N 6) (bag N 7) := by
    refine disjoint_left.mpr fun t ht ht' ↦ ?_
    have a := Article169.R70A13.bag_label hn (by decide : 6 < 16) ht
    have b := Article169.R70A13.bag_label hn (by decide : 7 < 16) ht'
    exact (by decide : (6:ℕ) ≠ 7) (by simpa using a.symm.trans b)
  have mem (t : Finset ℕ) (ht : t ∈ bag N 6 ∪ bag N 7) :
      ∃ i < 16, t ∈ bag N i :=
    (mem_union.mp ht).elim (fun h ↦ ⟨6,by decide,h⟩) (fun h ↦ ⟨7,by decide,h⟩)
  unfold bandErr
  rw [← sum_union hd]
  refine A79N16.localized (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl ?_ ?_ ?_ true
  · intro t ht
    obtain ⟨i,hi,hm⟩ := mem t ht
    exact ⟨[0,i],BM06.eligible hn hi hm⟩
  · intro t ht
    obtain ⟨i,hi,hm⟩ := mem t ht
    exact Article169.A79N16.bag_card hn hi hm
  · intro t ht
    obtain ⟨i,hi,hm⟩ := mem t ht
    exact BM15.support hn hi hm

theorem sieve (hn : threshold ≤ N) (he : Even N) :
    gross N + returned N ≤
      0.070902819 * H N + 0.222810000000003 * A79N16.fee N 2 := by
  have hd : Disjoint (A76N11.strip N true) (B76N03.strip N) :=
    disjoint_left.mpr fun _ hx hy ↦ (mem_filter.mp hx).2.2.2.not_ge (mem_filter.mp hy).2.1
  have h6 := sieve_sum hn he (Or.inl rfl : (6:ℕ) = 6 ∨ 6 = 7)
    (show A76N11.strip N true ⊆ A79N01.block N from subset_union_left)
    ((A76N11.strip_sub hn).trans (Article169.A76N11.rect_sub N true))
  have h7 := sieve_sum hn he (Or.inr rfl : (7:ℕ) = 6 ∨ 7 = 7)
    (show B76N03.strip N ⊆ A79N01.block N from subset_union_right) (B76N03.strip_sub hn)
  norm_num at h6 h7
  rw [gross,A79N01.block,sum_union hd,returned]
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  linarith only [h6,h7,hb,P13.hpos (above hn),joint_error hn he,fee_nn N 2]

#print axioms sieve

/-- net price of the hard_pair events after the two-side returns. -/
def hard (N : ℕ) := ∑ z ∈ A79N01.block N, tailRate N z * ((residualFour N z).card:ℝ)

def ordered (N : ℕ) := ∑ z ∈ A79N01.block N, tailRate N z * BP03.orderedActual N z

def live (N : ℕ) (z : ℕ × ℕ) := BP03.orderedHits N z ∩ active N 3
def primeCost (N : ℕ) := ∑ z ∈ A79N01.block N, Panel74.residue N z * ((live N z).card:ℝ)

/-- These are the unused keys at the residual rate. Both parts are
disjoint from the large-pair event, and neither term uses residualFour. -/
def other (N : ℕ) := ∑ z ∈ A79N01.block N, tailRate N z *
    (((A79N01.dropped N z).card:ℝ) + ((A79N01.targets N z).card:ℝ))

theorem other_nonneg (N : ℕ) : 0 ≤ other N :=
  sum_nonneg fun _ hz ↦ mul_nonneg (rate_eq hz).2.1 (by positivity)

theorem hard_upper (hn : threshold ≤ N) (he : Even N) :
    hard N + ordered N + returned N ≤
      0.070902819 * H N + 0.222810000000003 * A79N16.fee N 2 := by
  refine le_trans (add_le_add ?_ le_rfl) (sieve hn he)
  unfold hard ordered gross
  rw [← sum_add_distrib]
  refine sum_le_sum fun z hz ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp ?_) (rate_eq hz).2.1
  exact le_trans (Nat.cast_le.mpr (card_le_card sdiff_subset))
    (Article169.A79N01.misses (A79N01.outer_sub N (A79N01.block_sub N hz)))

private theorem hit_count (hn : threshold ≤ N) (hz : z ∈ A79N01.block N) :
    Anchor57.actual N z = ((live N z).card:ℝ) + ((residualFour N z).card:ℝ) +
      (((A79N01.dropped N z).card:ℝ) + ((A79N01.targets N z).card:ℝ)) := by
  have hkey := A79N01.outer_sub N (A79N01.block_sub N hz)
  have hs := (Article169.A79N01.block_data hz).2.1
  have hd : Disjoint (live N z) (A79N01.marked N 4 z) :=
    disjoint_left.mpr fun _ h3 h4 ↦ A79N01.four_misses hkey h4 (mem_inter.mp h3).1
  let S := (V20.survivors N).filter fun p ↦ modulus {z.1,z.2} ∣ N-p
  have split : S = A79N01.retained N z ∪ A79N01.dropped N z := by
    ext p
    simp only [S,A79N01.retained,A79N01.dropped,A79N01.inactive,mem_filter,mem_sdiff,
      mem_union,hs.not_gt,and_false,or_false]
    tauto
  have dis : Disjoint (A79N01.retained N z) (A79N01.dropped N z) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    exact hs.not_gt (A79N01.multi_only hkey hp (mem_sdiff.mp (mem_filter.mp hq).1).2).2.2
  rw [Anchor57.actual,← Prime55.count_eq,S14.count]
  change (S.card:ℝ) = _
  unfold live at hd
  rw [split,card_union_of_disjoint dis,A79N01.high_split hn hkey hs,
    card_union_of_disjoint hd,Nat.cast_add,Nat.cast_add,A79N01.four_split]
  unfold live
  ring

theorem bill_eq (hn : threshold ≤ N) :
    blockBill N + other N = gross N + primeCost N := by
  unfold A79N01.blockBill other gross primeCost
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [hit_count hn hz,← (rate_eq hz).1]
  unfold live
  ring

theorem remove_hard (hn : threshold ≤ N) (he : Even N) :
    blockBill N + other N + returned N ≤ primeCost N +
      0.070902819 * H N + 0.222810000000003 * A79N16.fee N 2 := by
  linarith only [bill_eq hn,sieve hn he]

theorem short_sieved (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - (restCost N + primeCost N + 0.070902819 * H N) +
      shortGain N + A79N01.excess N + other N + returned N + 0.140989999999997 * A79N16.fee N 2 <
      ((Band59.short N).card:ℝ) := by
  linarith only [short hn he,A79N01.splice hn,remove_hard hn he]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - (restCost N + primeCost N + 0.070902819 * H N) +
      shortGain N + other N + returned N + 0.140989999999997 * A79N16.fee N 2 <
      (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (show Band59.index ≤ b170 by norm_num [Band59.index,b170])))
  linarith only [short_sieved hn he,A79N01.excess_nonneg N]

#print axioms hard_upper
#print axioms bill_eq
#print axioms short_sieved
#print axioms count

/-! The same hard complements can appear again, indexed by one or both
of the larger primes. Remove their whole rows from the outside sum.
First keep the unused discrepancy allowance on bands six and seven. -/
section Refine
open private Article169.A79N16.errors Article169.A79N16.lossAt from A79N16
open private Article169.A76N03.err Article169.A76N03.ep Article169.A76N03.previous
  Article169.A76N03.raw from A76N03
open A79N16 (orient_nn inner_price shared_middle)
private def spare (N : ℕ) :=
  0.46 * A76N11.bandError N + 0.049 * B76N03.bandError N
private theorem full_budget (hn : threshold ≤ N) (he : Even N) :
    505/3396 * (Article169.A76N03.err N 3 + Article169.A76N03.err N 4) +
      685/3396 * Article169.A76N03.err N 5 + 889/3396 * A76N11.bandError N +
      (4111/13584 + 0.370396) * B76N03.bandError N + 409/566 * B76N08.error N + spare N ≤
        0.723 * orient N := by
  have h6 : 0 ≤ A76N11.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  have h7 : 0 ≤ B76N03.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  have ht := orient_nn N
  have h := Article169.A79N16.errors hn he
  unfold Article169.A79N16.lossAt at h
  unfold spare
  linarith only [h,h6,h7,ht,Article169.A76N03.ep N 3,Article169.A76N03.ep N 4,
    Article169.A76N03.ep N 5]

open A78N03 (refund)
open Next75A18 (tailFrom)
open A77N03 (fifth_saving)
private theorem outerPrice (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + tailFrom N 0.1345 + A76N11.missed N true +
      B76N03.missed N + B76N08.missed N + refund N (B76N08.strip N) +
        max 0 (A77N03.Left.base N - 0.076584186333421 * H N) + spare N ≤
    B76N08.outside N + 0.45177782992097 * H N +
      0.723 * orient N + tailFrom N 0.216 := by
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have benefit : max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
      0.370396 * B76N03.bandError N + 0.000000000000001 * H N := by
    refine max_le (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) ?_
    linarith only [A77N03.Left.base_price hn he,hb,P13.hpos (above hn)]
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,B76N03.split]
  linarith only [benefit,A77N03.Seventh.shared hn he,A78N03.common hn he,hb,P13.hpos (above hn),full_budget hn he,A76N11.full_shared hn he,
    B76N08.split_bill hn,B76N08.split_tail N,Article169.A76N03.previous hn he,
    Article169.A76N03.raw hn he,mul_le_mul_of_nonneg_left (fifth_saving hn) hp]

open Middle76 (charge region)
private theorem reduce (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + refund N (B76N08.strip N) +
      max 0 (A77N03.Left.base N - 0.076584186333421 * H N) + spare N ≤
       Middle76.charge N + 0.46293004069097 * H N + 0.723 * orient N + 0.123 * A79N16.fee N 2 := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hx : Next75A18.tailFrom N 0.216 ≤
      (∑ x ∈ region N, Panel74.residue N x * BP03.orderedActual N x) +
        Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom region
    rw [← sum_filter_add_sum_filter_not _ (fun x => R70A01.level N x < 0.55249),
      filter_filter]
    refine add_le_add le_rfl ?_
    unfold Side75A05.highTail
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hd]⟩,hb⟩
  unfold Short76.cost Count75.cost Reduction74.cost Middle76.charge
  linarith only [h,hx,inner_price hn he,outerPrice hn he,B76N05.corner hn he,fee_nn N 2]


private theorem both_strips {t : ℝ} (hn : threshold ≤ N) (he : Even N) (ht : A77N08.Valid t) :
    Short76.cost N + 0.5 * A78N15.pairBudget N + A78N03.credit N t + spare N ≤
      A77N08.remaining N t - max 0 (A77N03.Left.base N - 0.076584186333421 * H N) -
      (409/566) * B76N08.error N + (0.46293004069097 + 0.999874663 * A77N08.cost t) * H N +
      0.723 * orient N + (0.123 + 1.00000000000001 * A77N08.jointFee t) * A79N16.fee N 2 := by
  unfold A78N03.credit
  linarith only [reduce hn he,shared_middle hn he ht]

private theorem strip_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + 0.5 * A78N15.pairBudget N + A78N03.credit N 0.22808 + spare N ≤
      Strip77.rest N + 0.62809243463708 * H N + 0.723 * orient N + 0.889 * A79N16.fee N 2 := by
  have h := both_strips hn he (show A77N08.Valid 0.22808 by norm_num [A77N08.Valid])
  have hc := mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.2.2.2 (P13.hpos (above hn)).le
  unfold A77N08.jointFee at h
  unfold Strip77.rest
  linarith only [h,hc,P13.hpos (above hn),fee_nn N 2]


private theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - shortNet N + shortGain N + gain N +
      0.3638 * A79N16.fee N 2 + spare N < ((Band59.short N).card:ℝ) := by
  have hb : debit N + 1.9758 * A79N16.fee N 2 + 3.00000000000003 * A79N16.fee N 3 ≤
      4.00000000000004 * totalErr N := by
    unfold debit
    linarith only [split_error N,fee_nn N 1,fee_nn N 2,fee_nn N 3]
  have hs : spare N ≤ 0.461 * A79N16.fee N 2 := by
    have h := joint_error hn he
    change A76N11.bandError N + B76N03.bandError N ≤ _ at h
    unfold spare
    linarith only [h,fee_nn N 2,show 0 ≤ B76N03.bandError N from sum_nonneg fun _ _ ↦ abs_nonneg _]
  unfold shortNet shortCredit A78N16.saved
  rw [shortGain,add_max,max_add,max_add,max_add]
  apply max_lt
  · linarith only [raw hn he,Article169.A77N16.exact0 hn he,Article169.A77N16.shared_nn N,
      lower_error hn he,strip_price hn he,hb,
      div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]
  · linarith only [raw hn he,Article169.A77N16.exact0 hn he,Article169.A77N16.shared_nn N,
      lower_error hn he,A79N08.strip_price hn he,hb,hs,fee_nn N 2,
      div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]
end Refine

def fullBill (N : ℕ) := ∑ z ∈ A79N01.block N, R70A04.price N z * Anchor57.actual N z
def sixthReturn (N : ℕ) := ∑ z ∈ A76N11.strip N true, gapAt N 6 z

private theorem fullBill_bound (hn : threshold ≤ N) (he : Even N) :
    fullBill N + sixthReturn N ≤ 0.191398789 * H N + spare N + 0.321397 * A79N16.fee N 2 := by
  have hd : Disjoint (A76N11.strip N true) (B76N03.strip N) :=
    disjoint_left.mpr fun _ hx hy ↦ (mem_filter.mp hx).2.2.2.not_ge (mem_filter.mp hy).2.1
  have h6 := sieve_sum hn he (Or.inl rfl : (6:ℕ) = 6 ∨ 6 = 7)
    (show A76N11.strip N true ⊆ A79N01.block N from subset_union_left)
    ((A76N11.strip_sub hn).trans (Article169.A76N11.rect_sub N true))
  rw [ite_eq_left rfl] at h6
  have h := A76N11.full_shared hn he
  rw [A76N11.actual_eq] at h
  have eq : fullBill N = (∑ z ∈ A76N11.strip N true, tailRate N z * Anchor57.actual N z) +
      (∑ z ∈ A76N11.strip N true, Panel74.residue N z * Anchor57.actual N z) +
      A77N03.Left.base N := by
    rw [fullBill,A79N01.block,sum_union hd,← sum_add_distrib]
    refine congrArg (fun y ↦ y + A77N03.Left.base N) (sum_congr rfl fun z hz ↦ ?_)
    rw [← add_mul,← (rate_eq (mem_union_left _ hz)).1,sub_add_cancel]
  have hj := joint_error hn he
  change A76N11.bandError N + B76N03.bandError N ≤ _ at hj
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  unfold spare sixthReturn
  unfold bandErr at h6
  unfold A76N11.bandError at h hj ⊢
  linarith only [h6,h,eq,A77N03.Left.base_price hn he,hj,hb,P13.hpos (above hn),fee_nn N 2,
    show 0 ≤ ∑ t ∈ bag N 6, Article169.BM15.discrepancy N t from sum_nonneg fun _ _ ↦ abs_nonneg _]
#print axioms fullBill_bound
#print axioms improved

open private Article169.A79N01.cofactor Article169.A79N01.factors
  Article169.A79N01.divisor from A79N01

/-- All four-factor rows meeting either strip, including both low-side cells. -/
def hardRows (N : ℕ) := (A79N01.block N).biUnion (A79N01.marked N 4)
def elsewhere (N : ℕ) := A79N01.outer N \ A79N01.block N
def secondary (N p : ℕ) := ∑ y ∈ elsewhere N,
  if p ∈ A79N01.retained N y then R70A04.price N y else 0

private theorem hit_anchor (hz : z ∈ A79N01.keys N) (hp : p ∈ active N 4)
    (hd : modulus {z.1,z.2} ∣ N-p) : start N p = {z.1} := by
  have h : z.1 ∈ start N p := mem_filter.mpr ⟨(Article169.A79N01.factors hz).1,
    dvd_trans (dvd_mul_right _ _) (Article169.A79N01.divisor hz hd)⟩
  obtain ⟨a,ha⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  rw [ha,mem_singleton] at h
  rw [ha,h]

private theorem support (hz : z ∈ A79N01.block N) (hp : p ∈ A79N01.marked N 4 z) :
    p ∈ active N 4 ∧ start N p = {z.1} ∧ z.2 ∈ rest N p := by
  obtain ⟨ha,hd⟩ := mem_filter.mp hp
  have hk := A79N01.outer_sub N (A79N01.block_sub N hz)
  exact ⟨ha,hit_anchor hk ha hd,(Article169.A79N01.cofactor hk ha hd).1⟩

private theorem to_rest (hz : z ∈ A79N01.block N) (hp : p ∈ A79N01.marked N 4 z) :
    secondary N p ≤ ∑ q ∈ (rest N p).erase z.2, R70A04.price N (z.1,q) := by
  obtain ⟨ha,hr,_⟩ := support hz hp
  let S := (elsewhere N).filter fun y ↦ p ∈ A79N01.retained N y
  have h (y : ℕ × ℕ) (hy : y ∈ S) : y.1 = z.1 ∧ y.2 ∈ (rest N p).erase z.2 := by
    obtain ⟨he,hm⟩ := mem_filter.mp hy
    have hk := A79N01.outer_sub N (mem_sdiff.mp he).1
    have hd := (mem_filter.mp hm).2.1
    have heq : y.1 = z.1 := singleton_inj.mp ((hit_anchor hk ha hd).symm.trans hr)
    refine ⟨heq,mem_erase.mpr ⟨fun hq ↦ ?_,(Article169.A79N01.cofactor hk ha hd).1⟩⟩
    exact (mem_sdiff.mp he).2 ((Prod.ext heq hq).symm ▸ hz)
  have hinj : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)) :=
    fun x hx y hy he ↦ Prod.ext ((h x hx).1.trans (h y hy).1.symm) he
  have hsub : S.image Prod.snd ⊆ (rest N p).erase z.2 := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact (h x hx).2
  rw [secondary,← sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ ↦ ?_))
  · rw [sum_image hinj]
    refine sum_le_sum fun x hx ↦ ?_
    rw [← (h x hx).1]
  exact div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))

/-- One block incidence suffices to pay all secondary marks of the same
four-factor complement. This holds even if another side is below 0.2945. -/
theorem repeated_row (hz : z ∈ A79N01.block N) (hp : p ∈ A79N01.marked N 4 z) :
    secondary N p ≤ Panel74.residue N z + R70A04.surplus N p := by
  obtain ⟨ha,hr,hl⟩ := support hz hp
  have hf := (BP18.mem_active.mp ha).1
  have hcount : ((rest N p).erase z.2).card = 2 := by
    rw [card_erase_of_mem hl,BP01.rest_card ha]
  have hsum := (BP18.sides hf).2
  rw [BN19.anchorSum,hr,sum_singleton,← sum_erase_add _ _ hl] at hsum
  have hh := (BM19.start_size (show z.1 ∈ start N p by simp [hr])).1
  unfold ordinary at hh
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith
  have he (q : ℕ) (_ : q ∈ (rest N p).erase z.2) :
      R70A04.share N q ≤ 589/1500 - V04.size N q +
        max 0 (R66A12.high N q - 0.2945/3) := by
    have h1 : V04.size N q - 0.2945 ≤ R66A12.high N q := le_max_right _ _
    have h2 := le_max_right (0:ℝ) (R66A12.high N q - 0.2945/3)
    have h3 := le_max_left (0:ℝ) (R66A12.high N q - 0.2945/3)
    exact max_le (by linarith only [h1,h2]) (by linarith only [h1,h3])
  have hs : (∑ q ∈ (rest N p).erase z.2, max 0 (R66A12.high N q - 0.2945/3)) ≤
      ∑ q ∈ rest N p, max 0 (R66A12.high N q - 0.2945/3) :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ ↦ le_max_left _ _)
  have hz' := (Article169.A79N01.block_data hz).2.2
  have hlower : (V04.size N z.1 + V04.size N z.2 - 161/750) /
      (0.178 + V04.size N z.1) ≤ Panel74.residue N z := by
    refine le_max_of_le_right ?_
    unfold R70A01.fee BN11.price Base57.pay Base57.y R70A04.price R70A04.share R66A12.high
    rw [max_eq_left (show V04.size N z.2 - 0.2945 ≤ 0 by linarith only [hz']),
      max_eq_right (show (0:ℝ) ≤ 0.2945/3 - 0 by norm_num),
      max_eq_right (show (0:ℝ) ≤ 0.2945 - V04.size N z.2 by linarith only [hz']),← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  refine (to_rest hz hp).trans (le_trans ?_ (add_le_add hlower le_rfl))
  unfold R70A04.price R70A04.surplus R66A11.cap
  simp only [hr,sum_singleton,← sum_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hcount]
  norm_num
  linarith only [hs,hsum]
#print axioms repeated_row

def again (N : ℕ) := ∑ p ∈ hardRows N, secondary N p


def incidences (N p : ℕ) :=
  (A79N01.block N).filter fun z ↦ p ∈ A79N01.marked N 4 z

def repeats (N : ℕ) := ∑ p ∈ hardRows N, (((incidences N p).card - 1 : ℕ):ℝ)
def untouched (N : ℕ) := ∑ p ∈ active N 4 \ hardRows N, R70A04.surplus N p
def offRank (N : ℕ) := ∑ z ∈ A79N01.block N, Panel74.residue N z *
  (Anchor57.actual N z - BP03.orderedActual N z - ((A79N01.marked N 4 z).card:ℝ))

def balance (N : ℕ) := untouched N + offRank N + 0.14758785 * repeats N

theorem balance_nonneg (N : ℕ) : 0 ≤ balance N := by
  have h0 : 0 ≤ untouched N := sum_nonneg fun _ hp ↦
    (R70A04.surplus_pos (mem_sdiff.mp hp).1).le
  have h1 : 0 ≤ offRank N := sum_nonneg fun _ hz ↦ mul_nonneg (le_max_left _ _)
    (sub_nonneg.mpr (Article169.A79N01.misses (A79N01.outer_sub N (A79N01.block_sub N hz))))
  have h2 : 0 ≤ repeats N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact add_nonneg (add_nonneg h0 h1) (mul_nonneg (by norm_num) h2)

private theorem residual_floor (hz : z ∈ A79N01.block N) :
    0.14758785 ≤ Panel74.residue N z := by
  have h := (BM19.band_size (Article169.A79N01.factors
    (A79N01.outer_sub N (A79N01.block_sub N hz))).1).1
  unfold ordinary at h
  obtain ⟨_,hl,hu⟩ := Article169.A79N01.block_data hz
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith only [h]
  refine le_max_of_le_right ?_
  unfold R70A01.fee BN11.price Base57.pay Base57.y R70A04.price R70A04.share R66A12.high
  rw [max_eq_left (show V04.size N z.2 - 0.2945 ≤ 0 by linarith only [hu]),
      max_eq_right (show (0:ℝ) ≤ 0.2945/3 - 0 by norm_num),
      max_eq_right (show (0:ℝ) ≤ 0.2945 - V04.size N z.2 by linarith only [hu]),
      ← sub_div,le_div_iff₀ hd]
  linarith only [hl,h]

/-- Pay the secondary incidences once per complement. Keep the full
surplus outside these rows, the unused nonordered hits, and a floor
for each additional mark of a complement already paid. -/
theorem paid_elsewhere (N : ℕ) : again N + balance N ≤
    Panel74.surplus N + A76N11.missed N true + B76N03.missed N := by
  have sub : hardRows N ⊆ active N 4 := by
    intro p hp
    obtain ⟨z,_,hh⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hh).1
  have hs : untouched N = Panel74.surplus N - ∑ p ∈ hardRows N, R70A04.surplus N p := by
    rw [untouched,sum_sdiff_eq_sub sub,Panel74.surplus]
  let f (p : ℕ) (z : ℕ × ℕ) := if p ∈ A79N01.marked N 4 z then Panel74.residue N z else 0
  have h : again N + 0.14758785 * repeats N ≤ ∑ p ∈ hardRows N,
      (R70A04.surplus N p + ∑ z ∈ A79N01.block N, f p z) := by
    rw [again,repeats,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨z,hz,hm⟩ := mem_biUnion.mp hp
    have hx : z ∈ incidences N p := mem_filter.mpr ⟨hz,hm⟩
    have hc := sum_le_sum (s := (incidences N p).erase z)
      (fun y hy ↦ residual_floor (mem_filter.mp (mem_of_mem_erase hy)).1)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hx] at hc
    have eq : (∑ y ∈ A79N01.block N, f p y) =
        (∑ y ∈ (incidences N p).erase z, Panel74.residue N y) + Panel74.residue N z := by
      unfold f
      rw [← sum_filter,sum_erase_add _ _ hx]
      rfl
    linarith only [hc,eq,repeated_row hz hm]
  rw [sum_add_distrib,sum_comm] at h
  have hd : Disjoint (A76N11.strip N true) (B76N03.strip N) :=
    disjoint_left.mpr fun _ hx hy ↦ (mem_filter.mp hx).2.2.2.not_ge (mem_filter.mp hy).2.1
  have hm : offRank N + (∑ z ∈ A79N01.block N, ∑ p ∈ hardRows N, f p z) =
      A76N11.missed N true + B76N03.missed N := by
    rw [A76N11.missed,B76N03.missed,← sum_union hd,offRank,← sum_add_distrib]
    refine sum_congr rfl fun z hz ↦ ?_
    have eq : ((hardRows N).filter fun p ↦ p ∈ A79N01.marked N 4 z) =
        A79N01.marked N 4 z := by
      ext p
      exact ⟨fun hp ↦ (mem_filter.mp hp).2,fun hp ↦ mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨z,hz,hp⟩,hp⟩⟩
    unfold f
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul]
    ring
  unfold balance
  linarith only [h,hs,hm]
#print axioms paid_elsewhere

open private Article169.BP03.shape from Route59.P03

theorem ordered_free (hz : z ∈ A77N08.region N 0.22808) :
    Disjoint (BP03.orderedHits N z) (hardRows N) := by
  refine disjoint_left.mpr fun p h hp ↦ ?_
  obtain ⟨x,_,hm⟩ := mem_biUnion.mp hp
  have h4 := (mem_filter.mp (mem_filter.mp hm).1).2
  rw [(Article169.BP03.shape (mem_filter.mp (mem_filter.mp hz).1).1 h).1] at h4
  exact (by decide : (3:ℕ) ≠ 4) h4

/-- Neither positive sum charges a four-factor row with a side on
[0.16675,0.1953125). The ordered sum is disjoint by ordered_free. -/
def outside (N : ℕ) :=
  (∑ x ∈ elsewhere N, R70A04.price N x * (((A79N01.retained N x \ hardRows N).card):ℝ)) +
    (∑ x ∈ A77N08.region N 0.22808, Panel74.residue N x * BP03.orderedActual N x) -
    0.13074 * ((Side75A15.collisions N).card:ℝ) - 0.10597 * Next75A15.singlePairs N -
    Next75A01.missed N 0.1345 - B76N08.missed N - A77N08.missed N 0.22808 -
    max 0 (A77N03.Left.base N - 0.076584186333421 * H N) - (409/566) * B76N08.error N -
    Window78.shortCredit N - A78N03.credit N 0.22808 - A79N01.insideGain N

private theorem outside_eq (N : ℕ) : restCost N = outside N + again N := by
  have h : (∑ x ∈ elsewhere N, R70A04.price N x * ((A79N01.retained N x).card:ℝ)) =
      (∑ x ∈ elsewhere N, R70A04.price N x * ((A79N01.retained N x \ hardRows N).card:ℝ)) +
        again N := by
    rw [again,show (∑ p ∈ hardRows N, secondary N p) =
        ∑ x ∈ elsewhere N, ∑ p ∈ hardRows N,
          if p ∈ A79N01.retained N x then R70A04.price N x else 0 from
            by unfold secondary; rw [sum_comm],← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    have eq : ((hardRows N).filter fun p ↦ p ∈ A79N01.retained N x) =
        A79N01.retained N x ∩ hardRows N := by ext p; simp [and_comm]
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_comm _ (R70A04.price N x),← mul_add,
      ← Nat.cast_add,card_sdiff_add_card_inter]
  unfold A79N01.restCost outside
  unfold elsewhere at h ⊢
  rw [h]
  ring

def unusedBase (N : ℕ) := ∑ z ∈ A79N01.block N,
  R70A04.price N z * ((A79N01.dropped N z).card:ℝ)

theorem unusedBase_nn (N : ℕ) : 0 ≤ unusedBase N := by
  refine sum_nonneg fun z hz ↦ mul_nonneg ?_ (Nat.cast_nonneg _)
  exact (mem_filter.mp (A79N01.outer_sub N (A79N01.block_sub N hz))).2.le

private theorem settle (hn : threshold ≤ N) :
    blockBill N + A79N01.residualCredit N + A79N01.covered N + unusedBase N = fullBill N := by
  unfold A79N01.blockBill A79N01.residualCredit A79N01.covered unusedBase fullBill
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [hit_count hn hz]
  unfold live
  ring

/-- The entire block and all repeated incidences, with no fourth-rank
payment left on those complements. -/
theorem eliminate (hn : threshold ≤ N) :
    shortNet N - gain N + unusedBase N + balance N ≤ outside N + fullBill N := by
  have h := A79N01.splice hn
  unfold A79N01.excess at h
  linarith only [h,outside_eq N,settle hn,paid_elsewhere N]

theorem short_outside (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - (outside N + 0.191398789 * H N) + shortGain N +
      unusedBase N + balance N + sixthReturn N + 0.042403 * A79N16.fee N 2 <
      ((Band59.short N).card:ℝ) := by
  linarith only [improved hn he,eliminate hn,fullBill_bound hn he]

theorem count_outside (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - (outside N + 0.191398789 * H N) + shortGain N +
      unusedBase N + balance N + sixthReturn N + 0.042403 * A79N16.fee N 2 < (D b170 N:ℝ) :=
  (short_outside hn he).trans_le (Nat.cast_le.mpr (Band59.lower_count hn
    (show Band59.index ≤ b170 by norm_num [Band59.index,b170])))

#print axioms ordered_free
#print axioms eliminate
#print axioms short_outside
#print axioms count_outside

#print axioms balance_nonneg
end Article169.A80N01
