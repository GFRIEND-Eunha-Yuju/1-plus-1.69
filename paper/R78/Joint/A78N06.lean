import Pair77

/-! Cancel the common pair counts on the signed and paid sides before
using either sieve. Retain the R76 credits and the R77 marked residual.
The algebra below adapts A77N17.shared and A77N06.budget. The pooled
modulus estimate uses the window exclusion of A77N10.joint_error. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open scoped Classical
namespace Article169.A78N06
open Filter Finset Real Sift Thin Tables Angle Pricing Charge55 GoldbachBelowTwo.Sieve BQ16
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr single_price)
variable {N i j p q : ℕ} {t : Finset ℕ}
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject
  Article169.BQ16.acts from Route60.Q16
open private Article169.B76N06.pr Article169.B76N06.cross_eq Article169.B76N06.fits
  Article169.B76N06.support Article169.B76N06.hd Article169.B76N06.mixed_eq
  Article169.B76N06.coeff Article169.B76N06.mulFee Article169.B76N06.prices
  Article169.B76N06.fee Article169.B76N06.unitsDue
  Article169.B76N06.point from B76N06
open private Article169.BQ12.counts from Route60.Q12
open private Article169.BQ12.single Article169.BQ12.labels
  Article169.BQ12.incl from Route60.Q12
open R66A20

open private Article169.R66A20.label from R66A20
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.fee
  Article169.Next75A17.price00 Article169.Next75A17.full Article169.Next75A17.price_loss
  from Next75A17
open private Article169.A77N17.new04 Article169.A77N17.new05 Article169.A77N17.new06
  Article169.A77N17.new07 Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22
  Article169.A77N17.root_lower from A77N17

/-- The six early cells and the overlapping part of the four reserve cells. -/
def common (N : ℕ) :=
  1.146204 * Duo55.moments N + 0.3396227 * Base60.sidePairs N +
  (1.8370622 * BQ16.cross N 0 4 + 1.1751768 * BQ16.cross N 0 5 +
    1.0163717 * BQ16.cross N 0 6 + 1.9815046 * BQ16.cross N 0 7)

private theorem block_cross (hj : j ∈ Ico 3 12) (N : ℕ) :
    Anchor57.block N j = BQ16.cross N 0 j := by
  obtain ⟨hi,hj',hne⟩ := Article169.B76N06.hd (by decide : 0 ∈ range 3) hj
  rw [Article169.B76N06.cross_eq hi hj' hne, Article169.BQ16.keys,
    sum_image (Article169.BQ16.inject hne N),Anchor57.block,Anchor57.pairs,
    filter_true_of_mem (fun x hx ↦ Article169.BQ16.apart hne
      (mem_product.mp hx).1 (mem_product.mp hx).2)]
  rfl

private theorem fee_nonneg (N k : ℕ) : 0 ≤ Article169.Next75A17.fee N k := by
  unfold Article169.Next75A17.fee
  exact sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Pair prices are subtracted before taking absolute values. The
04 error disappears and each remaining fee uses its own coefficient. -/
def pairSaving (N : ℕ) := 11.6603773 * pairErr N - (
    10.5141733 * Article169.Next75A17.fee N 0 +
    9.7217205 * Article169.Next75A17.fee N 1 +
    8.9292677 * Article169.Next75A17.fee N 4 +
    8.5896450 * Article169.Next75A17.fee N 2 +
    7.7971922 * Article169.Next75A17.fee N 5 +
    7.0047393 * Article169.Next75A17.fee N 8 +
    3.0555520 * Article169.Next75A17.fee N 15 +
    4.0779679 * Article169.Next75A17.fee N 16 +
    2.8675520 * Article169.Next75A17.fee N 17)

open private Article169.Next75A17.tag from Next75A17
theorem pairSaving_lower (N : ℕ) : 1.146204 * pairErr N ≤ pairSaving N := by
  have h : (∑ k ∈ ({0,1,4,2,5,8,14,15,16,17} : Finset ℕ), Article169.Next75A17.fee N k)
      ≤ pairErr N := by
    unfold Article169.Next75A17.fee pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  norm_num [sum_insert] at h
  unfold pairSaving
  linarith only [h,fee_nonneg N 1,fee_nonneg N 2,fee_nonneg N 4,fee_nonneg N 5,
    fee_nonneg N 8,fee_nonneg N 14,fee_nonneg N 15,fee_nonneg N 16,fee_nonneg N 17]

def tripleSlack (N : ℕ) :=
  0.025164090197377 * (T09.X N * Q11.density (small N ordinary)) + tripleErr N -
    (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ))

theorem tripleSlack_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ tripleSlack N :=
  sub_nonneg.mpr (Article169.Next75A17.full hn he)

def splitSaving (N : ℕ) :=
  35.7946184 * (Next75A17.cap N - Base58.triples N + pureErr N) +
  23.3520287 * (tripleErr N - pureErr N)

theorem splitSaving_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ splitSaving N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  unfold splitSaving
  linarith only [h',(le_max_right _ _).trans h]

private theorem shared (hn : threshold ≤ N) (he : Even N) :
    8.9391567900117044360978 * Article169.Next75A17.base N +
      (12.566663142153200335250102176 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      35.7946184 * (Next75A17.cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N +
      pairSaving N + 4.709434 * tripleSlack N ≤ Budget64.S N - common N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    Article169.Next75A17.price00 hn he
  unfold Next75A17.cap Budget64.S pairSaving tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  have hTail := Tail74.moments hn
  unfold Tail74.reserve at hTail
  unfold common
  rw [← BQ07.identity hn,BQ16.mixed_eq,BQ16.sidePairs_eq,
    ← block_cross (by decide : 4 ∈ Ico 3 12),← block_cross (by decide : 5 ∈ Ico 3 12),
    ← block_cross (by decide : 6 ∈ Ico 3 12),← block_cross (by decide : 7 ∈ Ico 3 12)]
  linarith only [hTail,Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,h00,
    fee_nonneg N 0,fee_nonneg N 1,fee_nonneg N 2,fee_nonneg N 4,fee_nonneg N 5,
    fee_nonneg N 8,fee_nonneg N 14,fee_nonneg N 15,fee_nonneg N 16,fee_nonneg N 17,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    Article169.A77N17.root_lower hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.Next75A17.price_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    62.98560591477861154 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 18 * R70A12.markedErr N - 14.8301887 * singleErr N +
      35.7946184 * (Next75A17.cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N +
      pairSaving N + 4.709434 * tripleSlack N ≤ Budget64.S N - common N := by
  have h := shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]



open B76N06

open private Article169.A77N06.boundQ Article169.A77N06.blocks Article169.A77N06.doubles
  Article169.A77N06.triples Article169.A77N06.separate Article169.A77N06.loss_mono
  Article169.A77N06.unique_cell Article169.A77N06.grid Article169.A77N06.fibers
  Article169.A77N06.cross_charge Article169.A77N06.support_dynamic Article169.A77N06.diag_charge
  Article169.A77N06.mid_charge Article169.A77N06.sectionLoss Article169.A77N06.middle_sum from A77N06

private def deduction (i j : ℕ) : ℚ :=
  if i = 0 then
    if j = 4 then 1.8370622 else if j = 5 then 1.1751768 else
    if j = 6 then 1.0163717 else if j = 7 then 1.9815046 else 0
  else 0
private def net (i j : ℕ) := Article169.B76N06.coeff j - deduction i j

private theorem reprice (N : ℕ) :
    (∑ p ∈ V20.survivors N, (Article169.B76N06.mulFee (word N p):ℝ) / 10^7) +
      1.146204 * Duo55.moments N + 0.3396227 * Base60.sidePairs N - common N =
        ∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (net i j:ℝ) * cross N i j := by
  have hd : (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (deduction i j:ℝ) * cross N i j) =
      1.8370622 * cross N 0 4 + 1.1751768 * cross N 0 5 +
        1.0163717 * cross N 0 6 + 1.9815046 * cross N 0 7 := by
    rw [sum_eq_single_of_mem 0 (by decide : 0 ∈ range 3)]
    · rw [show Ico 3 12 = ({3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
      norm_num [sum_insert,deduction]; ring
    · intro i hi hn
      simp [deduction,hn]
  simp only [net,Rat.cast_sub,sub_mul,sum_sub_distrib]
  rw [hd,Article169.B76N06.mixed_eq,common]
  ring

private theorem mixed (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (net i j:ℝ) * cross N i j) ≤
      4.63393903360991 * H N + 2.6436559 * Article169.A77N06.loss N (Article169.A77N06.doubles N) := by
  have h : (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, net i j * Article169.A77N06.boundQ i j) ≤
      4.63393903360991 := by decide +kernel
  have cap : ∀ i ∈ range 3, ∀ j ∈ Ico 3 12, 0 ≤ net i j ∧ net i j ≤ 2.6436559 := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h1
  have h2 : Article169.A77N06.loss N (Article169.A77N06.blocks N) ≤ Article169.A77N06.loss N (Article169.A77N06.doubles N) := Article169.A77N06.loss_mono subset_union_left
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h1 (P13.hpos (above hn)).le)
    (mul_le_mul_of_nonneg_left h2 (by norm_num)))
  unfold Article169.A77N06.loss Article169.A77N06.blocks
  rw [sum_biUnion (Article169.A77N06.unique_cell N),Article169.A77N06.grid,sum_product]
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
  have hc := (Rat.cast_le (K := ℝ)).mpr (cap i hi j hj).2
  push_cast at hc
  have hh := mul_le_mul_of_nonneg_left (Article169.A77N06.cross_charge hn he hi hj)
    (show 0 ≤ (net i j:ℝ) by exact_mod_cast (cap i hi j hj).1)
  have hx := mul_le_mul_of_nonneg_right hc (show 0 ≤ ∑ t ∈ Article169.BQ16.keys N i j,
    BG17.err N t from sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [mul_add,← mul_assoc] at hh
  exact hh.trans (add_le_add le_rfl (by rw [← mul_sum]; exact hx))

open private Article169.BG17.fits from Route57.G17
open private Article169.BQ12.fits from Route60.Q12
open private Article169.R64A09.support from R64A09
open private Article169.A77N10.mixed_abs_sum from A77N10
open private Article169.BE15.level_lt from Route56.E15
open private Article169.R70A11.late Article169.R70A11.last_le from R70A11

def oneErr (N : ℕ) := ∑ q ∈ G19.late N, Charge55.excess N (BL18.radius N) q

private theorem one_nn (N : ℕ) : 0 ≤ oneErr N := sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem prefix_le (hn : threshold ≤ N) : R70A11.localErr N ≤ oneErr N :=
  sum_le_sum_of_subset_of_nonneg (Article169.R70A11.late hn Article169.R70A11.last_le)
    fun _ _ _ ↦ abs_nonneg _

/-- The R76 upper tests with one, two and three prime marks have one
common support apart from the large-prime window. -/
private theorem pool (hn : threshold ≤ N) (he : Even N) :
    oneErr N + (Article169.A77N06.loss N (Article169.A77N06.doubles N) + Article169.A77N06.loss N (BQ12.pairs N) + Article169.A77N06.loss N (Article169.A77N06.triples N)) ≤
      1.00000000000001 * A77N10.restErr N := by
  have ok : ∀ t ∈ Article169.A77N06.doubles N, t.card = 2 ∧ (∃ k, t ∈ Scheme53.eligible N k) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨⟨i,j⟩,hz,ht'⟩ := mem_biUnion.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      have hs := (Article169.B76N06.support hn hi hj ht').1
      exact ⟨(mem_powersetCard.mp hs).2,Article169.B76N06.fits hn hs,Article169.A77N06.support_dynamic hn hi hj ht'⟩
    · exact ⟨(mem_powersetCard.mp h).2,BD08.fits_some hn h,BE07.support hn h⟩
  have ok2 : ∀ t ∈ Article169.A77N06.doubles N ∪ BQ12.pairs N, t.card = 2 ∧ (∃ k, t ∈ Scheme53.eligible N k) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact ok t h
    · exact ⟨(mem_powersetCard.mp h).2,Article169.BQ12.fits hn h,Article169.R64A09.support hn h⟩
  have hd : Disjoint (Article169.A77N06.doubles N ∪ BQ12.pairs N) (Article169.A77N06.triples N) := by
    refine disjoint_left.mpr fun t ht hu ↦ ?_
    exact (by decide : (2:ℕ) ≠ 3) ((ok2 t ht).1.symm.trans (mem_powersetCard.mp hu).2)

  let U := (Article169.A77N06.doubles N ∪ BQ12.pairs N) ∪ Article169.A77N06.triples N
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  have ha : Disjoint A U := by
    refine disjoint_left.mpr fun t h h' ↦ ?_
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    rcases mem_union.mp h' with h|h
    · have := (ok2 _ h).1
      simp at this
    · have := (mem_powersetCard.mp h).2
      simp at this
  have info (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ Scheme53.eligible N l) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_⟩
      simpa only [BE07.radius,modulus,prod_singleton,BL18.radius] using BD19.admissible hn q hq
    rcases mem_union.mp h with h|h
    · exact ⟨by rw [(ok2 t h).1]; decide,(ok2 t h).2⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,⟨l,hl⟩,BG17.support hn h⟩
  have hu (t : Finset ℕ) (ht : t ∈ A ∪ U) : (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hl : 1 ≤ Kernel53.level N ordinary (BE07.radius N t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      ((info t ht).2.2.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta true N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := Article169.A77N10.mixed_abs_sum (s := A ∪ U) (D := BE07.radius N) hn
    (fun t ht ↦ Ux17.width_le hn (info t ht).2.2)
    (fun t ht ↦ (info t ht).1) (fun t ht ↦ (info t ht).2.1) hu
    (fun _ ↦ true) (by norm_num) hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_union (Article169.A77N06.separate N),
    sum_image (by intro a _ b _ hab; simpa using hab)] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_) le_rfl
    rw [show BE07.radius N {q} = BL18.radius N q by simp [BE07.radius,BL18.radius,modulus],
      show modulus {q} = q by simp [modulus]]
    exact le_rfl
  · unfold A77N10.restErr
    ring


open Band55 Reprice56 in
private theorem single_band (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    J12a.bandCount N i ≤ (T09.X N * Q11.density (small N ordinary)) * (BE15.budget i:ℝ)
      + oneErr N := by
  have hs : J12a.band N i ⊆ G19.late N := filter_subset _ _
  have herr : (∑ q ∈ J12a.band N i, excess N (BL18.radius N) q) ≤ oneErr N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ abs_nonneg _)
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [count_band]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (BE15.band_mass hn hi) hp) herr)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq =>
    (Charge55.pointwise hn he (hs hq) (BL18.radius N)).trans (add_le_add ?_ le_rfl)
  unfold scalar
  exact le_of_eq (by ring)

private theorem singleton_cost (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, Article169.BQ12.single (Article169.B76N06.fee ∘ BG12.bin)
      (Article169.BQ12.labels N p)) ≤
      12.902339539813 * H N * 0.012988371 + 0.2264149 * oneErr N := by
  let w := Article169.B76N06.fee ∘ BG12.bin
  have eq : (∑ p ∈ V20.survivors N, Article169.BQ12.single w (Article169.BQ12.labels N p)) =
      ∑ i ∈ range 16, (w i:ℝ) / 10^7 * J12a.bandCount N i := by
    rw [BD13.by_level hn]
    simp only [S14.count,← sum_boole,mul_sum]
    rw [sum_comm (s := latePrimes N)]
    refine sum_congr rfl fun p hp ↦ ?_
    have hr := (mem_filter.mp hp).2
    have h := ((F09.low_perm hn hr).map w).sum_eq
    have ht : ((N-p).primeFactors.filter fun q ↦ q ∈ latePrimes N) =
        (latePrimes N).filter fun q ↦ q ∣ N-p := by
      ext q
      simp only [mem_filter]
      exact ⟨fun h ↦ ⟨h.2,Nat.dvd_of_mem_primeFactors h.1⟩,fun h ↦
        ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp h.1).1,h.2,(zero_lt_one.trans hr.1).ne'⟩,h.1⟩⟩
    rw [Article169.BQ12.single,Article169.BQ12.labels,h,ht,List.map_map,sum_map_toList,Nat.cast_sum,sum_div,sum_filter]
    simp only [Function.comp_apply,mul_ite,mul_one,mul_zero]
  rw [eq,sum_eq_single_of_mem 12 (by decide : 12 ∈ range 16)]
  · have hw : w 12 = 2264149 := by unfold w; decide +kernel
    have hb : (2264149:ℚ) / 10^7 * BE15.budget 12 ≤ 0.012988371 := by decide +kernel
    have hr := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at hr
    have h0 := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
    rw [hw]
    push_cast
    linarith only [single_band hn he (by decide : 12 < 16),
      mul_le_mul_of_nonneg_left hr h0, R66A10.scale hn he]
  · intro i hi hne
    have hz : ∀ j ∈ range 16, j ≠ 12 → w j = 0 := by unfold w; decide +kernel
    rw [hz i hi hne,Nat.cast_zero,zero_div,zero_mul]


/-- At most 3.7493065 is paid on any non-triple in the upper tests.
Only the triples require the multiplier 5.0519545. -/
def room (N : ℕ) := 1.00000000000001 * A77N10.restErr N - tripleErr N

private theorem local_pool (hn : threshold ≤ N) (he : Even N) :
    oneErr N + Article169.A77N06.loss N (Article169.A77N06.doubles N) +
      Article169.A77N06.loss N (BQ12.pairs N) ≤ room N := by
  have h := pool hn he
  have eq : Article169.A77N06.loss N (Article169.A77N06.triples N) = tripleErr N := rfl
  unfold room
  linarith only [h,eq]

theorem room_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ room N :=
  le_trans (add_nonneg (add_nonneg (one_nn N) (show 0 ≤ Article169.A77N06.loss N
    (Article169.A77N06.doubles N) from sum_nonneg fun _ _ ↦ abs_nonneg _))
    (show 0 ≤ Article169.A77N06.loss N (BQ12.pairs N) from sum_nonneg fun _ _ ↦ abs_nonneg _))
    (local_pool hn he)

def upperSaving (N : ℕ) := 1.302648 * room N + 5.0519545 * tripleSlack N

theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, due N p) - common N + 1.5849056 * oneErr N + upperSaving N ≤
      8.392906832068040195973 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  have eq : (∑ p ∈ V20.survivors N, due N p) = tariff Article169.B76N06.prices (10^7) N +
      (∑ p ∈ V20.survivors N, Article169.BQ12.single (Article169.B76N06.fee ∘ BG12.bin) (Article169.BQ12.labels N p)) +
        1.146204 * Duo55.moments N + 0.3396227 * Base60.sidePairs N +
        (∑ p ∈ V20.survivors N, (Article169.B76N06.mulFee (word N p):ℝ) / 10^7) := by
    rw [← sum_price,Duo55.moments,Base60.sidePairs,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hh : Duo55.hits (word N p) = Base60.h N p := (Article169.BQ12.counts _).1
    have ha : (word N p).count 0 = Base60.a N p :=
      Article169.R66A20.label hp (by decide : 0 < 8)
    rw [due,Article169.B76N06.unitsDue,hh,ha]
    simp only [Base60.b,Base60.h,word,Article169.BQ12.single,Article169.BQ12.labels,
      List.map_map,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [eq]
  have h33 := Article169.A77N06.diag_charge hn he (by decide : 3 ∈ Ico 3 7)
    (B := 0.0318441432791) (by decide +kernel)
  have h34 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516254061) (by decide +kernel)
  have h35 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1112169099745) (by decide +kernel)
  have h36 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1244715089469) (by decide +kernel)
  have h44 := Article169.A77N06.diag_charge hn he (by decide : 4 ∈ Ico 3 7)
    (B := 0.0364166838088) (by decide +kernel)
  have h45 := Article169.A77N06.mid_charge hn he (by decide : 4 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1193395074008) (by decide +kernel)
  have h46 := Article169.A77N06.mid_charge hn he (by decide : 4 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1340894113131) (by decide +kernel)
  have h55 := Article169.A77N06.diag_charge hn he (by decide : 5 ∈ Ico 3 7)
    (B := 0.0981721468833) (by decide +kernel)
  have h56 := Article169.A77N06.mid_charge hn he (by decide : 5 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.2220103335908) (by decide +kernel)
  have h66 := Article169.A77N06.diag_charge hn he (by decide : 6 ∈ Ico 3 7)
    (B := 0.1267595576599) (by decide +kernel)
  push_cast at h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  have hn0 (i j : ℕ) : 0 ≤ Article169.A77N06.sectionLoss N i j := by
    unfold Article169.A77N06.sectionLoss Article169.A77N06.loss
    exact sum_nonneg fun _ _ ↦ abs_nonneg _
  have hd : 0 ≤ Article169.A77N06.loss N (Article169.A77N06.doubles N) := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm := mixed hn he
  rw [← reprice N] at hm
  have hu := local_pool hn he
  unfold upperSaving tripleSlack room
  unfold room at hu
  norm_num [tariff,Article169.B76N06.prices]
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,hm,R66A10.scale hn he,
    Article169.A77N06.middle_sum N, hu,hd,one_nn N,
    hn0 3 3,hn0 3 4,hn0 3 5,hn0 3 6,hn0 4 4,hn0 4 5,hn0 4 6,hn0 5 5,hn0 5 6,hn0 6 6,
     singleton_cost hn he, P13.hpos (above hn)]

/-- B76N06.unused is supported outside these ranks. This sum keeps the
unspent part on ranks 5, 6, 7 as well. -/
def rankSaving (N : ℕ) := ∑ p ∈ B76N06.rows N,
  (B76N06.due N p - (V17.positive N (N-p) + B76N06.bonus N p))

theorem rankSaving_nonneg (N : ℕ) : 0 ≤ rankSaving N :=
  sum_nonneg fun _ hp ↦ sub_nonneg.mpr (Article169.B76N06.point hp)

theorem ranks (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 5 8, reduced N (charge N) i) + refund N + rankSaving N +
      B76N06.unused N - common N + 1.5849056 * oneErr N + upperSaving N ≤
      8.392906832068040195973 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  have hs : rows N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  refine le_trans (add_le_add (add_le_add (sub_le_sub ?_ le_rfl) le_rfl) le_rfl) (budget hn he)
  rw [← sum_sdiff hs,add_comm (∑ p ∈ V20.survivors N \ rows N, due N p)]
  refine add_le_add ?_ le_rfl
  unfold reduced
  rw [sum_fiberwise_eq_sum_filter (live N) (Ico 5 8) (fun p ↦ (N-p).primeFactorsList.length)
    (fun p ↦ max (W N (N-p) - pay (charge N) (N-p)) 0)]
  change (∑ p ∈ rows N, U20.residual N (N-p)) + refund N + rankSaving N ≤ _
  rw [refund,rankSaving,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← add_assoc (U20.residual N (N-p)),V17.residual_add_min,add_sub_cancel]

theorem high (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + B76N06.credits N - common N + upperSaving N + rankSaving N ≤
      9.739905298838040195973 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total,← hv,← sum_Ico_consecutive _ (by decide : 3 ≤ (5:ℕ)) (by decide : 5 ≤ (8:ℕ))]
  unfold low Next75A10.low B76N06.credits
  linarith only [ranks hn he,R70A11.all_fees_local hn he,prefix_le hn]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    Sharp54.bill N + B76N06.credits N - common N + upperSaving N + rankSaving N ≤ low N + 18 * (OffDiagonal.count N : ℝ) -
      J07a.credit N - V17.saving N + 9.739905298838040195973 * H N + 5.051954500000050519545 * A77N10.restErr N := by
  unfold Sharp54.bill
  linarith only [high hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    62.98560591477861154 * (H N + 0.999999999999 * (H N / Real.log N)) +
      5.3207547 * Third58.refund N + 28.8436751 * pairErr N + 25.6738637 * singleErr N +
      40.504052400000405040524 * A77N10.windowErr N -
      18.00000000000018 * totalErr N - 22.504052400000405040524 * R70A12.markedErr N +
      pairSaving N + 4.709434 * tripleSlack N + splitSaving N ≤
      Budget64.S N - common N := by
  unfold splitSaving
  linarith only [directional hn he,A77N10.joint_error hn he,A77N10.partition N]


private theorem log_upper (hn : threshold ≤ N) :
    H N / log N ≤ H N / 10^240 :=
  div_le_div_of_nonneg_left (P13.hpos (above hn)).le (by positivity) (K15.huge hn)

/-- Additional savings on top of the unchanged R77 bonus. -/
def saving (N : ℕ) :=
  pairSaving N + splitSaving N + 4.709434 * tripleSlack N + upperSaving N + rankSaving N

theorem saving_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ saving N := by
  have h : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold saving upperSaving
  linarith only [h,pairSaving_lower N,splitSaving_nonneg hn he,tripleSlack_nonneg hn he,
    room_nonneg hn he, rankSaving_nonneg N]

theorem marked_local (hn : threshold ≤ N) (he : Even N) :
    20.615005372490571334027 * H N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N -
      Sieve76.marked N + Ledger77.refund N + A77N10.bonus N + saving N < 18 * (Article169.D b170 N:ℝ) := by
  have h := bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  have ht := Ledger77.account hn
  unfold Pool76.bill at ht
  unfold A77N10.bonus Sieve76.marked saving
  linarith only [joint hn he,A77N10.empty_local hn he,ht,h,P13.hpos (above hn),log_upper hn]

/-- The 3.7493065 coefficient covers all marks except early triples.
The latter alone incur the additional 1.302648. -/
theorem by_degree (hn : threshold ≤ N) (he : Even N) :
    20.615005372490571334027 * H N - 40.504052400000585040524 * totalErr N -
      3.749306500000037493065 * A77N10.restErr N - 1.302648 * tripleErr N -
      Sieve76.marked N + Ledger77.refund N + A77N10.bonus N +
      1.146204 * pairErr N + 9.7613885 * tripleSlack N + splitSaving N + rankSaving N <
        18 * (Article169.D b170 N:ℝ) := by
  have h := marked_local hn he
  unfold saving upperSaving room at h
  linarith only [h,pairSaving_lower N]

/-- Drop-in replacement for Sieve77.marked, with the original marked
sum, the original refund, and the original bonus. -/
theorem marked (hn : threshold ≤ N) (he : Even N) :
    20.615005372490571334027 * H N - 45.556006900000635560069 * totalErr N -
      Sieve76.marked N + Ledger77.refund N + A77N10.bonus N < 18 * (Article169.D b170 N:ℝ) := by
  linarith only [marked_local hn he,saving_nonneg hn he,A77N10.partition N,A77N10.window_nonneg N,
    R70A12.marked_le N]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    20.615005372490571334026 * H N - Sieve76.marked N + Ledger77.refund N +
      A77N10.bonus N + saving N < 18 * (Article169.D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [marked_local hn he,A77N10.partition N,A77N10.window_nonneg N,
    R70A12.marked_le N,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms rankSaving_nonneg
#print axioms by_degree
#print axioms saving_nonneg
#print axioms directional
#print axioms pool
#print axioms budget
#print axioms high
#print axioms bill
#print axioms marked_local
#print axioms marked
#print axioms eventual
end Article169.A78N06
