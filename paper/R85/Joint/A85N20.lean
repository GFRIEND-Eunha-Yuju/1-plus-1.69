import Close84
import Select83
import A81N18

/-! Combine the observed-triple and tilted estimates on the same short
section. Pay for the narrow strip only once, at its actual signed price.
The four-mark error is localized before applying the common budget. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.A85N20
open Finset Real Charge55 Window78
open A79N16 (fee_nn orient debit)
open A80N14.Exclusion (released)
open A80N14 (leftTotal cornerGain)
open A80N16 (pairBill correction tripleCredit reverseCredit)
open A81N16 (improvement kept)
open A81N18.Reserve (spare)
open A79N08 (choice returned)
open Select83 (refunds)
open private Article169.A80N16.floor Article169.A80N16.before from A80N16
open private Article169.A81N16.booked Article169.A81N16.paid
  Article169.A81N16.pair_price Article169.A81N16.priced
  Article169.A81N16.qsmall from A81N16
open private Article169.A80N14.Exclusion.aggregate from A80N14
open private Article169.A77N16.loss Article169.A77N16.loss_nn
  Article169.A77N16.shared Article169.A77N16.shared_nn Article169.A77N16.exact0 from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.R71A12.family from R71A12
open private Article169.A76N13.family from A76N13
variable {N : ℕ}

section Signed
open Anchor57 BM19 Sift GoldbachBelowTwo.Sieve
open A79N16 (anchors)
open private Article169.A81N16.rate Article169.A81N16.buffer Article169.A81N16.weighted_error from A81N16
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R64A03.price_pair from R64A03
open private Article169.R66A11.model Article169.R66A11.cost Article169.R66A11.fee_bounds from R66A11
open private Article169.A76N04.combined_model from A76N04
variable {i : ℕ}

/- The signed test residual is charged at the actual fraction paid by
the ordered pair. This also returns the full slack on a negative test. -/
open Kernel53 Scheme53 Ideal53 Ux17 in
def signedDiff (N : ℕ) (t : Finset ℕ) :=
  test true N (modulus t) ordinary (BE07.radius N t) (realAP N) -
    price true N (modulus t) ordinary (BE07.radius N t) (T09.X N)

def pairSaving (N i : ℕ) (x : ℕ × ℕ) :=
  (Article169.A81N16.rate i) * Article169.BM15.discrepancy N {x.1,x.2} -
    R66A11.fee N i x.1 x.2 * signedDiff N {x.1,x.2}

def signedReturn (N : ℕ) := ∑ i ∈ range 16, ∑ x ∈ pairs N i, pairSaving N i x

theorem item_lower {x : ℕ × ℕ} (hx : x ∈ pairs N i) :
    (if i = 0 then (0:ℝ) else 0.0009) * Article169.BM15.discrepancy N {x.1,x.2} ≤
      pairSaving N i x := by
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have hf := (Article169.R66A11.fee_bounds i x.2 hr).1
  have ht : R66A11.fee N i x.1 x.2 ≤ Article169.A81N16.rate i - (if i = 0 then (0:ℝ) else 0.0009) := by
    by_cases hi : i = 0
    · simp [R66A11.fee,Article169.A81N16.rate,hi]
    have hq' := (mem_filter.mp hq).2
    have hs := (V18.le_level_iff (N := N) (q := x.2) (j := 1) (by decide) (by decide)).mp
      (show 1 ≤ Tables.level N x.2 by omega)
    change (((21/200:ℚ):ℝ)) ≤ V04.size N x.2 at hs
    norm_num at hs
    have hl := (band_size hr).1
    unfold ordinary at hl
    rw [R66A11.fee,ite_eq_right hi,Article169.A81N16.rate,ite_eq_right hi,ite_eq_right hi,
      div_le_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N x.1)]
    unfold Base57.pay Base57.y
    exact max_le (by linarith only [hl]) (by linarith only [hl,hs])
  have he : signedDiff N {x.1,x.2} ≤ Article169.BM15.discrepancy N {x.1,x.2} := le_abs_self _
  have ha : 0 ≤ Article169.BM15.discrepancy N {x.1,x.2} := abs_nonneg _
  unfold pairSaving
  linarith only [mul_le_mul_of_nonneg_left he hf,mul_le_mul_of_nonneg_right ht ha]

theorem signed_lower (N : ℕ) : 0.0009 * orient N ≤ signedReturn N := by
  rw [orient,mul_sum,signedReturn]
  refine sum_le_sum fun i hi => le_trans ?_ (sum_le_sum fun _ hx => item_lower hx)
  by_cases h : i = 0
  · simp only [ite_eq_left h,mul_zero,zero_mul,sum_const_zero,le_refl]
  · simp only [ite_eq_right h,bag,sum_image (R70A01.pair_inj h),mul_sum,le_refl]

private theorem signed_row (hn : threshold ≤ N) (he : Even N) (i : ℕ) :
    R66A11.debit N i + (∑ x ∈ pairs N i, pairSaving N i x) ≤
      BE11.base N * (∑ x ∈ pairs N i, Article169.R66A11.model N i x) +
      Article169.A81N16.rate i * (∑ z ∈ pairs N i, Article169.BM15.discrepancy N {z.1,z.2}) := by
  rw [R66A11.debit,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  let t : Finset ℕ := {x.1,x.2}
  have hlev : Kernel53.factor true N ordinary (BE07.radius N t) ≤ BN15.actual N x.1 x.2 := by
    unfold t
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have hc := Article169.R64A03.price_pair he pr pq hne hlev
  have ha : actual N x ≤
      Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N) +
      signedDiff N t := by
    unfold signedDiff
    rw [add_sub_cancel]
    exact (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (BE07.radius N t)).2
  have hf := (Article169.R66A11.fee_bounds i x.2 hr).1
  have hp : R66A11.fee N i x.1 x.2 *
      Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N) ≤
      BE11.base N * Article169.R66A11.model N i x :=
    (mul_le_mul_of_nonneg_left hc hf).trans_eq (by unfold Article169.R66A11.model Article169.R66A11.cost Z13.a; ring)
  unfold pairSaving
  unfold t at ha hp
  linarith only [mul_le_mul_of_nonneg_left ha hf,hp]

private theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, R66A11.debit N i) + signedReturn N ≤
      BE11.base N * 0.139869777641510 + (2.00000000000002 * A79N16.fee N 2 - 1.284 * orient N - Article169.A81N16.buffer N) := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [signedReturn,← sum_add_distrib]
  refine le_trans (sum_le_sum fun i _ ↦ signed_row hn he i) ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (Article169.A76N04.combined_model hn) hb)
    (Article169.A81N16.weighted_error hn he)

open Base59 Finish67
open private Article169.Recovery67.active_extra from Recovery67
private theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.04697083843134451 * BE11.base N - 1.00000000000001 * A79N16.fee N 1 - 2.00000000000002 * A79N16.fee N 2 + 1.284 * orient N + Article169.A81N16.buffer N + signedReturn N - 2 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,anchors hn he,pair_bound hn he,BN09.exceptional_card hn]

/-- Use the full lower mass after debiting the pairs, retaining the
logarithmic contribution from R71A08. -/
private theorem normalized_lower (hn : threshold ≤ N) (he : Even N) :
    0.6060336773473268 * H N + 0.60603367734672079 * (H N / log N) -
      1.00000000000001 * A79N16.fee N 1 - 2.00000000000002 * A79N16.fee N 2 + 1.284 * orient N + Article169.A81N16.buffer N + signedReturn N + 198 * (H N / 10^150) <
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hb : 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  linarith only [clean_lower hn he,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

private theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.6060336773473268 * H N + 0.60603367734672079 * (H N / log N) + 0.6 * Base58.triples N - 1.00000000000001 * A79N16.fee N 1 - 2.00000000000002 * A79N16.fee N 2 + 1.284 * orient N + Article169.A81N16.buffer N + signedReturn N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := Coupled69.clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,normalized_lower hn he,R66A11.accounting N]

private theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.6060336773473268 * H N + 0.60603367734672079 * (H N / log N) + 0.6 * Base58.triples N - 1.00000000000001 * A79N16.fee N 1 - 2.00000000000002 * A79N16.fee N 2 + 1.284 * orient N + Article169.A81N16.buffer N + signedReturn N - Finish67.charge N <
      ((Band59.short N).card:ℝ) := by
  have h := positive hn he
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [Finish67.charge,spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [h,BQ19.support_card hn]

end Signed
open private Article169.A81N16.buffer from A81N16

#print axioms signed_lower
#print axioms short_raw

/-- Positive residuals on the mixed triples. The coefficients are
simultaneously available at both tilts and at the reverse endpoint. -/
def mixedReturn (N : ℕ) :=
  0.94 * (A77N16.mixed N - 0.00868087869162575 * (H N + 0.99999999999 * (H N / log N)) +
    0.6142 * Article169.A77N16.loss N (Article169.R71A12.family N)) +
  0.49 * (Side75A13.missed003 N + Next75A02.missed004 N + A76N13.missed005 N -
    (0.0003709963429726 + 0.0000306568604246 + 0.0000000000000007954090205) *
      (H N + 0.99999999999 * (H N / log N)) +
    Article169.A77N16.loss N (Article169.A76N13.family N 3) +
    Article169.A77N16.loss N (Article169.A76N13.family N 4) +
    Article169.A77N16.loss N (Article169.A76N13.family N 5)) +
  0.00003 * (Fine66.tri N 0 1 - 0.002009511266547 * (H N + 0.99999999999 * (H N / log N)) +
    1.00000000000001 * A79N16.fee N 3)

def fourthReturn (N : ℕ) := 0.0018127252336441469372391 * H N +
  1.00000000000001 * A79N16.fee N 4 - Quartic70.fourth N

theorem fourth_return (hn : threshold ≤ N) (he : Even N) :
    1.00000000000001 * spare N ≤ fourthReturn N := by
  unfold spare fourthReturn
  linarith only [A81N18.Reserve.fourth_sharp hn he]

theorem triple_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ tripleCredit N := by
  unfold tripleCredit
  linarith only [Article169.A77N16.exact0 hn he]

theorem mixed_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ mixedReturn N := by
  unfold mixedReturn
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  linarith only [h3,h4,h5,Article169.A78N16.mixed_exact hn he,A79N16.lower011 hn he]

private theorem observed (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + Article169.A81N16.booked N + mixedReturn N + signedReturn N + 0.00000000000000079 * H N +
      (released N + tripleCredit N + 4 * fourthReturn N) < ((Band59.short N).card:ℝ) := by
  unfold Article169.A80N16.floor Article169.A81N16.booked mixedReturn tripleCredit fourthReturn
  have ha := short_raw hn he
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
  have h := Article169.A80N14.Exclusion.aggregate hn
  linarith only [ha,h,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    A79N16.fourth hn he,Article169.A81N16.priced hn he,P13.hpos (above hn),hq,Article169.A81N16.qsmall hn,
    Article169.A77N16.loss_nn N (Article169.R71A12.family N),
    Article169.A77N16.loss_nn N (Triple67.window N),Article169.A77N16.exact0 hn he]

private theorem tilt (t : Bool) (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + Article169.A81N16.booked N + mixedReturn N + signedReturn N + 0.00000000000000079 * H N +
      (released N + 0.925 * tripleCredit N + 3.47 * fourthReturn N +
      (if t then (0.5264800000000052648 * A79N16.fee N 4 - 0.0005756094 * H N) else (0.514800000000005148 * A79N16.fee N 4 - 0.00050863738 * H N))) < ((Band59.short N).card:ℝ) := by
  unfold Article169.A80N16.floor Article169.A81N16.booked mixedReturn tripleCredit fourthReturn
  have ha := short_raw hn he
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
  have h := A81N16.aggregate t hn
  cases t <;> simp only [A81N16.fourthCut,A81N16.thirdCut,A81N16.sideCut,Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;>
    linarith only [ha,h,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    A79N16.fourth hn he,Article169.A81N16.priced hn he,P13.hpos (above hn),hq,Article169.A81N16.qsmall hn,
    Article169.A77N16.loss_nn N (Article169.R71A12.family N),
    Article169.A77N16.loss_nn N (Triple67.window N),Article169.A77N16.exact0 hn he]

private theorem legacy (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + Article169.A81N16.booked N + mixedReturn N + signedReturn N + 0.00000000000000079 * H N +
      (0.987 * tripleCredit N + 3.89 * fourthReturn N +
      (0.100700000000001007 * A79N16.fee N 4 - 0.00009949454 * H N)) < ((Band59.short N).card:ℝ) := by
  unfold Article169.A80N16.floor Article169.A81N16.booked mixedReturn tripleCredit fourthReturn
  have ha := short_raw hn he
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
  have h := A80N16.aggregate hn
  linarith only [ha,h,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    A79N16.fourth hn he,Article169.A81N16.priced hn he,P13.hpos (above hn),hq,Article169.A81N16.qsmall hn,
    Article169.A77N16.loss_nn N (Article169.R71A12.family N),
    Article169.A77N16.loss_nn N (Triple67.window N),Article169.A77N16.exact0 hn he]

private theorem reverse (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + Article169.A81N16.booked N + mixedReturn N + signedReturn N + 0.00000000000000079 * H N +
      (reverseCredit N + 2 * Article169.A77N16.loss N (Triple67.window N)) < ((Band59.short N).card:ℝ) := by
  unfold Article169.A80N16.floor Article169.A81N16.booked mixedReturn reverseCredit
  have ha := short_raw hn he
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
  have h := A80N16.reverse_aggregate hn
  linarith only [ha,h,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    A79N16.fourth hn he,Article169.A81N16.priced hn he,P13.hpos (above hn),hq,Article169.A81N16.qsmall hn,
    Article169.A77N16.loss_nn N (Article169.R71A12.family N),
    Article169.A77N16.loss_nn N (Triple67.window N),Article169.A77N16.exact0 hn he]

open private Article169.A80N14.settle from A80N14

private theorem booked_nn (N : ℕ) : 0 ≤ Article169.A81N16.booked N := by
  have hl (j : ℕ) : 0 ≤ Anchor57.loss N j := sum_nonneg fun _ _ => abs_nonneg _
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  unfold Article169.A81N16.booked Article169.A81N16.buffer
  linarith only [hl 1,hl 2,A79N16.orient_nn N,hb,fee_nn N 2]

private theorem quartic_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ fourthReturn N := by
  linarith only [fourth_return hn he,A81N18.Reserve.spare_nn N]

/-- The reverse and shallow tilts did not exclude the left edge.
Only the first two alternatives may receive the exclusion refund. -/
def moment (N : ℕ) := max
    (released N + tripleCredit N + 4 * fourthReturn N)
    (max (released N + 0.925 * tripleCredit N + 3.47 * fourthReturn N + improvement N)
      (max (reverseCredit N + 2 * Article169.A77N16.loss N (Triple67.window N))
        (0.987 * tripleCredit N + 3.89 * fourthReturn N +
          (0.100700000000001007 * A79N16.fee N 4 - 0.00009949454 * H N))))

theorem correction_le (hn : threshold ≤ N) (he : Even N) : correction N ≤ moment N := by
  have h := triple_nn hn he
  have q := quartic_nn hn he
  have r := A80N14.Exclusion.released_nn N
  unfold correction moment
  refine max_le ((le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Article169.A77N16.loss_nn N (Triple67.window N)))).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) ?_
  refine max_le ((max_le ?_ ?_).trans (le_max_left _ _)) ?_
  · linarith only [h,q,r]
  · linarith only [q,r]
  exact (le_add_of_nonneg_left (by linarith only [h,q] :
    0 ≤ 0.987 * tripleCredit N + 3.89 * fourthReturn N)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem tilt_le (N : ℕ) :
    released N + 0.925 * tripleCredit N + 3.47 * fourthReturn N + improvement N ≤ moment N :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem short (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + Article169.A81N16.booked N + mixedReturn N + signedReturn N + 0.00000000000000079 * H N +
      moment N < ((Band59.short N).card:ℝ) := by
  rw [moment,add_max,add_max,add_max]
  refine max_lt (observed hn he) (max_lt ?_ (max_lt (reverse hn he) (legacy hn he)))
  have h1 := tilt true hn he
  have h2 := tilt false hn he
  simp only [ite_true,Bool.false_eq_true,ite_false] at h1 h2
  simp only [improvement,add_max,add_zero]
  refine max_lt (max_lt ?_ h2) h1
  linarith only [observed hn he,triple_nn hn he,quartic_nn hn he]

/-- The part of the three-factor fee not used by either the shared
families or the anchor triple. The reported window credit already
contains 1.3858 times the shared loss. -/
def thirdReturn (N : ℕ) := 2 * (1.00000000000001 * A79N16.fee N 3 -
    Article169.A77N16.shared N - Article169.A77N16.loss N (Triple67.window N))

theorem third_return (hn : threshold ≤ N) (he : Even N) :
    2 * A81N18.Reserve.third N ≤ thirdReturn N := by
  unfold thirdReturn
  linarith only [A81N18.Reserve.third_joint hn he]

theorem third_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ thirdReturn N := by
  unfold thirdReturn
  linarith only [A79N16.lower_error hn he]

/-- All three strip prices are now measured above the same 0.54340661260073 H. -/
def strip (N : ℕ) := min
  (Article169.A81N16.paid N - leftTotal N - cornerGain N - 0.00047613494462 * H N)
  (min (A80N14.paid N - leftTotal N - cornerGain N - 0.00047498456662 * H N)
    (A80N16.stripBill N - returned N))

theorem strip_upper (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + A78N03.credit N 0.222 + choice N ≤
      Pair77.rest N + 0.54340661260073 * H N + strip N := by
  rw [strip,← sub_le_iff_le_add']
  refine le_min ?_ (le_min ?_ ?_)
  · linarith only [Article169.A81N16.pair_price hn he]
  · linarith only [A80N14.pair_price hn he]
  · linarith only [A80N16.adaptive_pair hn he]

/-- Choose the strip and the short-section estimate independently.
Keep the actual selected endpoint in the account, so pairGain is
credited exactly once. -/
def charge (N : ℕ) :=
  pairBill N + 0.00000000000001 * R70A12.markedErr N + 0.00040694316204 * H N +
    strip N + Window79.pairGain N - choice N - orient N -
    Article169.A81N16.booked N - mixedReturn N - moment N - thirdReturn N

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.201648998011964599836547621716121422 * H N +
      6.191978599049586524147227031460674157 * (H N / log N) -
      charge N - cost N + refunds N + signedReturn N < (D b170 N:ℝ) := by
  have h := short hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold charge thirdReturn pairBill cost refunds credit shortCredit A78N16.saved
  linarith only [B81N20.balance hn he,A79N04.book hn,Balance78.separate hn,h,
    strip_upper hn he,B81N19.off_diagonal hn he,hp,hh]

/-- Price of the same fourth-moment strip under either version of
the original fixed or moving pair budget. -/
def original (N : ℕ) := A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N +
    0.00047498456662 * H N

def sharedReturn (N : ℕ) := mixedReturn N + thirdReturn N +
  0.925 * tripleCredit N + 3.47 * fourthReturn N

theorem shared_lower (hn : threshold ≤ N) (he : Even N) :
    mixedReturn N + 2 * A81N18.Reserve.third N + 0.925 * tripleCredit N +
      3.4700000000000347 * spare N ≤ sharedReturn N := by
  unfold sharedReturn
  linarith only [third_return hn he,fourth_return hn he]

theorem shared_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ sharedReturn N := by
  unfold sharedReturn
  linarith only [mixed_nn hn he,third_nn hn he,triple_nn hn he,quartic_nn hn he]

theorem original_upper (hn : threshold ≤ N) (he : Even N) :
    charge N + mixedReturn N + thirdReturn N + Article169.A81N16.booked N +
      (moment N - correction N) ≤ original N := by
  have hs : strip N ≤ A80N16.stripBill N - returned N :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hl := le_max_left (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  have hr := le_max_right (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  unfold original charge A80N16.pairErr Window79.pairGain
  rcases max_choice (0.277 * orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + orient N + returned N + choice N -
      1.812721 * totalErr N) with h|h <;> rw [h]
  · linarith only [hs,hl,A80N16.fixed_bill hn he,A79N08.choice_nonneg N]
  · linarith only [hs,hr,A80N16.moving_bill hn he,Band55.total_nonneg N]

theorem excluded_upper (N : ℕ) :
    charge N + mixedReturn N + thirdReturn N + Article169.A81N16.booked N +
      (moment N - released N) ≤ 4.00000000000005 * totalErr N - A80N14.bonus N := by
  have hs : strip N ≤ A80N14.paid N - leftTotal N - cornerGain N -
      0.00047498456662 * H N := (min_le_right _ _).trans (min_le_left _ _)
  unfold charge pairBill A80N14.bonus A80N14.simultaneous
  linarith only [hs,Article169.A80N14.settle N]

theorem charge80_le (hn : threshold ≤ N) (he : Even N) :
    charge N + mixedReturn N + thirdReturn N + Article169.A81N16.booked N ≤ Select80.charge N := by
  have h0 : released N + tripleCredit N + 4 * fourthReturn N ≤ moment N := le_max_left _ _
  refine le_min ?_ ?_
  · linarith only [excluded_upper N,h0,triple_nn hn he,quartic_nn hn he]
  change _ ≤ original N
  linarith only [original_upper hn he,correction_le hn he]

open A79N08 (early earlyPrice err err_nn)
open private Article169.A81N16.strip_data from A81N16
open private Article169.A79N08.early_price from A79N08
/-- Receipts from orientation and from unused labels after the
.1953125-.22975 strip. The common part is paid at either endpoint. -/
def stripReturn (N : ℕ) :=
  0.674 * early N - earlyPrice N + 0.06 * B76N08.error N +
    0.766 * (orient N - early N - B76N08.error N - err N 0.216 0.22975) +
  min (choice N + 0.186 * early N + 0.594 * err N 0.216 0.22975 +
    0.5 * (1.00000000000001 * A79N16.fee N 2 - A78N15.pairBudget N -
      B76N08.error N - err N 0.216 0.22975))
    (0.00149 * A79N16.fee N 2 + 0.086 * B76N08.error N + 0.000000999999321 * totalErr N)

theorem strip_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ stripReturn N := by
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  unfold stripReturn
  refine add_nonneg ?_ (le_min ?_ ?_) <;>
    linarith only [Article169.A81N16.strip_data hn,Article169.A79N08.early_price N,hb,
      A80N14.disjoint_price hn he,err_nn N 0.216 0.22975,err_nn N 0.22975 0.2945,
      A79N08.early_nn N,fee_nn N 2,A79N08.choice_nonneg N,Band55.total_nonneg N]

theorem tilted_upper (hn : threshold ≤ N) (he : Even N) :
    charge N + sharedReturn N + stripReturn N ≤
      A81N16.pairErr N + 0.00047498456662 * H N - kept N := by
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : strip N ≤ Article169.A81N16.paid N - leftTotal N - cornerGain N -
      0.00047613494462 * H N := min_le_left _ _
  have hl := le_max_left ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  have hr := le_max_right ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  unfold charge sharedReturn A81N16.pairErr kept Window79.pairGain stripReturn
  unfold Article169.A81N16.paid at hs
  unfold Article169.A81N16.booked Article169.A81N16.buffer
  rw [add_min,add_min]
  rcases max_choice (0.277 * orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + orient N + returned N + choice N -
      1.812721 * totalErr N) with h|h <;> rw [h]
  · refine min_le_of_left_le ?_
    linarith only [hs,hl,tilt_le N,Article169.A81N16.strip_data hn,hb,err_nn N 0.216 0.22975,
      A79N08.early_nn N]
  · refine min_le_of_right_le ?_
    unfold returned
    linarith only [hs,hr,tilt_le N,Article169.A81N16.strip_data hn,hb,fee_nn N 2,
      A80N16.orient_le hn he,Band55.total_nonneg N]

theorem charge83_le (hn : threshold ≤ N) (he : Even N) :
    charge N + sharedReturn N + min (Article169.A81N16.booked N) (stripReturn N) ≤
      Select83.charge N := by
  refine le_min (le_trans (add_le_add le_rfl (min_le_left _ _)) ?_)
    (le_trans (add_le_add le_rfl (min_le_right _ _)) (tilted_upper hn he))
  have h : released N + tripleCredit N + 4 * fourthReturn N ≤ moment N := le_max_left _ _
  unfold sharedReturn
  linarith only [excluded_upper N,h,triple_nn hn he,quartic_nn hn he]

/-- Signed payment on the pair window in the same units as Select83. -/
def net (N : ℕ) := charge N - signedReturn N

/-- Actual quantities that remain after taking the cheaper Select83 bill. -/
def retained (N : ℕ) := sharedReturn N + min (Article169.A81N16.booked N) (stripReturn N) +
    signedReturn N

theorem retained_lower (hn : threshold ≤ N) (he : Even N) :
    mixedReturn N + 2 * A81N18.Reserve.third N + 0.925 * tripleCredit N +
      3.4700000000000347 * spare N + 0.0009 * orient N ≤ retained N := by
  unfold retained
  linarith only [shared_lower hn he,signed_lower N,le_min (booked_nn N) (strip_nn hn he)]

theorem retained_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retained N := by
  unfold retained
  linarith only [shared_nn hn he,signed_lower N,A79N16.orient_nn N,
    le_min (booked_nn N) (strip_nn hn he)]

theorem charge_le (hn : threshold ≤ N) (he : Even N) :
    net N ≤ min (Select80.charge N) (Select83.charge N - retained N) := by
  unfold net retained
  refine le_min ?_ ?_
  · linarith only [charge80_le hn he,booked_nn N,mixed_nn hn he,third_nn hn he,
      signed_lower N,A79N16.orient_nn N]
  linarith only [charge83_le hn he]

/-- The fixed and moving endpoints have the same retained receipts
but distinct intercepts. Keep the latter when taking an upper bound. -/
def allowance (N : ℕ) := retained N + kept N + A80N14.unused N +
    improvement N + 0.5 * A79N16.fee N 2

theorem allowance_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ allowance N := by
  have hi : 0 ≤ improvement N := (le_max_left _ _).trans (le_max_left _ _)
  unfold allowance
  linarith only [retained_nn hn he,A81N16.kept_nn hn he,A80N14.unused_nn N,hi,fee_nn N 2]

theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    net N + allowance N ≤
      max (4.00000000000005 * totalErr N - 0.00006919178258 * H N)
          (2.99643 * totalErr N - 0.000001150378 * H N) := by
  have h := (charge_le hn he).trans (min_le_right _ _)
  have h' : Select83.charge N ≤ A81N16.pairErr N +
      0.00047498456662 * H N - kept N := min_le_right _ _
  unfold allowance
  refine le_trans (b := A81N16.pairErr N + 0.00047498456662 * H N +
    A80N14.unused N + improvement N + 0.5 * A79N16.fee N 2)
    (by linarith only [h,h']) ?_
  unfold A81N16.pairErr A80N16.pairBill A79N16.debit A80N14.unused
  rw [add_max,max_add,max_add,max_add,max_add]
  apply max_le_max <;> linarith only [
    A79N16.split_marked N,R70A12.marked_le N,fee_nn N 1,fee_nn N 2,
    fee_nn N 3,fee_nn N 4,Band55.total_nonneg N]

/-- Separate the guaranteed B81N20 reserve from its variable part.
The full reserve was already included in Select83.refunds. -/
def rest (N : ℕ) := refunds N - B81N20.margin N

theorem residual_nn (hn : threshold ≤ N) : 0 ≤ B81N20.recovered N - B81N20.margin N := by
  refine sub_nonneg.mpr ?_
  unfold B81N20.recovered
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (A81N13.extra_nonneg hn)
    (mul_nonneg (by norm_num) (A81N04.earlyRebate_nonneg N))))
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (A81N04.retainedRebate_nonneg N))) (le_max_left _ _)

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.201863185361234262757895936322862995 * H N +
      6.19219278639885597288122607640449438 * (H N / log N) -
      net N - cost N + rest N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold rest net B81N20.margin
  linarith only [effective hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem plain (hn : threshold ≤ N) (he : Even N) (hm : Choice81.Valid N Choice81.plain) :
    0.2011849378858142534 * H N + 6.1921927863988559728 * (H N / log N) +
      rest N + allowance N - cost N + (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have herr := Floor82.plain_error hn he hm
  have hc : net N + allowance N ≤ 0.0006748082174200093 * H N :=
    le_trans (net_upper hn he) (max_le (by linarith only [herr,hp]) (by linarith only [herr,hp]))
  linarith only [count hn he,hc,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem alternative (hn : threshold ≤ N) (he : Even N) :
    (∃! t : A80N05.Pair × ℂ, Range83.Window N t.1 t.2) ∨
    0.2007889378858142485 * H N + 6.1921927863988559728 * (H N / log N) +
      rest N + allowance N - cost N + (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases Range83.unique hn he with herr|hs
  · right
    have hp := P13.hpos (above hn)
    have hc : net N + allowance N ≤ 0.00107080821742001425 * H N :=
      le_trans (net_upper hn he) (max_le (by linarith only [herr,hp]) (by linarith only [herr,hp]))
    linarith only [count hn he,hc,hp,div_nonneg hp.le (log_natCast_nonneg N)]
  exact Or.inl hs

#print axioms short
#print axioms effective
#print axioms charge_le
#print axioms net_upper
#print axioms retained_lower
#print axioms count
#print axioms plain
#print axioms alternative
end Article169.A85N20
