import Close84
import A81N08
import A77N11
import A81N14
import A79N14
import A80N14
import A80N16
import A81N07

/-! Joint payment of the ordered .222 strip and the remaining base.
The right-oriented pairs of labels 12 to 15 were unused in the earlier
orientation inequality. All factors and discrepancies are for the
same N. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.A85N02
open Finset Real Charge55 Sift Anchor57
open A79N08 (early earlyPrice choice err err_nn slice)
open A79N16 (orient fee_nn)
open A77N14 (paidError)
open private Article169.A79N08.early_price Article169.A79N08.right_error from A79N08
open private Article169.A76N03.err from A76N03
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.Side75A18.pair from Side75A18
local notation "lossAt" => Article169.A76N03.err
variable {N : ℕ}

/-- The unused end of the orientation budget covers the suffix in full. -/
theorem suffix (hn : threshold ≤ N) :
    err N 0.22975 0.2945 ≤ lossAt N 12 + lossAt N 13 + lossAt N 14 + lossAt N 15 := by
  have sub : slice N 0.22975 0.2945 ⊆ ((pairs N 12 ∪ pairs N 13) ∪ pairs N 14) ∪ pairs N 15 := by
    intro z hz
    obtain ⟨hp,hl,hu⟩ := mem_filter.mp hz
    simp only [mem_union]
    by_cases h2 : V04.size N z.2 < 0.24125
    · refine Or.inl (Or.inl (Or.inl (Article169.Side75A18.pair hn hp (by decide) ?_ ?_))) <;>
        norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [hl,h2]
    by_cases h3 : V04.size N z.2 < 0.25575
    · refine Or.inl (Or.inl (Or.inr (Article169.Side75A18.pair hn hp (by decide) ?_ ?_))) <;>
        norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [h2,h3]
    by_cases h4 : V04.size N z.2 < 0.26275
    · refine Or.inl (Or.inr (Article169.Side75A18.pair hn hp (by decide) ?_ ?_)) <;>
        norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [h3,h4]
    refine Or.inr (Article169.Side75A18.pair hn hp (by decide) ?_ ?_) <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [h4,hu]
  let f (z : ℕ × ℕ) := Article169.BM15.discrepancy N {z.1,z.2}
  have h (s t : Finset (ℕ × ℕ)) : (∑ z ∈ s ∪ t, f z) ≤ (∑ z ∈ s, f z) + ∑ z ∈ t, f z :=
    (le_add_of_nonneg_right (sum_nonneg (s := s ∩ t) (f := f)
      (fun _ _ => abs_nonneg _))).trans_eq sum_union_inter
  exact (sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => abs_nonneg _)).trans
    ((h _ _).trans (add_le_add ((h _ _).trans (add_le_add (h _ _) le_rfl)) le_rfl))

/-- The early labels are kept disjoint from both right-hand intervals.
Extend the label sum of A80N16.labels through the final band. -/
theorem orientation_full (hn : threshold ≤ N) :
    lossAt N 1 + lossAt N 2 + early N + B76N08.error N + err N 0.216 0.22975 + err N 0.22975 0.2945 ≤ orient N := by
  unfold early
  let S : Finset ℕ := {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}
  have hi (i : ℕ) (h : i ∈ S) : i < 16 ∧ i ≠ 0 := by
    simp only [S,mem_insert,mem_singleton] at h
    omega
  have h : (∑ i ∈ S, ∑ t ∈ bag N i, Article169.BM15.discrepancy N t) ≤ orient N := by
    unfold orient
    refine le_trans (b := ∑ i ∈ S, if i = 0 then (0:ℝ) else
      ∑ t ∈ bag N i, Article169.BM15.discrepancy N t) ?_ ?_
    · exact le_of_eq (sum_congr rfl fun i hj => (ite_eq_right (hi i hj).2).symm)
    · refine sum_le_sum_of_subset_of_nonneg (fun i h => mem_range.mpr (hi i h).1) ?_
      intro i _ _
      split
      · exact le_rfl
      · exact sum_nonneg fun _ _ => abs_nonneg _
  have heq (i : ℕ) (h : i ∈ S) :
      (∑ t ∈ bag N i, Article169.BM15.discrepancy N t) = lossAt N i := by
    rw [bag,sum_image (R70A01.pair_inj (hi i h).2)]
    rfl
  have h6 : A76N11.bandError N = lossAt N 6 := heq 6 (by simp [S])
  have h7 : B76N03.bandError N = lossAt N 7 := heq 7 (by simp [S])
  rw [sum_congr rfl heq] at h
  simp [S] at h
  rw [h6,h7]

  have hr := Article169.A79N08.right_error hn
    (show A79N08.Valid 0.1953125 0.22975 by norm_num [A79N08.Valid])
  have e : err N 0.1953125 0.22975 = B76N08.error N + err N 0.216 0.22975 :=
    A79N08.split_sum (by norm_num : (0.1953125:ℝ) ≤ 0.216) (by norm_num) N _
  linarith only [h,hr,e,suffix hn]

open private Article169.A76N03.ep from A76N03

theorem orientation (hn : threshold ≤ N) :
    early N + B76N08.error N + err N 0.216 0.22975 + err N 0.22975 0.2945 ≤ orient N := by
  linarith only [orientation_full hn,Article169.A76N03.ep N 1,Article169.A76N03.ep N 2]

/-- A shorter interval near .222 needs only 0.424323 per discrepancy.
The 0.653122 rate is restricted to the part after .22975. -/
theorem split_paid (hn : threshold ≤ N) :
    paidError N 0.222 0.2945 + 0.424322733 * err N 0.216 0.222 ≤
      0.424322733 * err N 0.216 0.22975 + 0.653121320 * err N 0.22975 0.2945 := by
  have h₁ := A77N14.paid_le hn (by norm_num : (0.216:ℝ) ≤ 0.222)
    (by norm_num : (0.22975:ℝ) ≤ 0.2945)
  have h₂ := A77N14.paid_le hn (by norm_num : (0.216:ℝ) ≤ 0.22975) (le_refl 0.2945)
  have he : err N 0.216 0.22975 = err N 0.216 0.222 + err N 0.222 0.22975 :=
    A79N08.split_sum (by norm_num : (0.216:ℝ) ≤ 0.222) (by norm_num) N _
  unfold A77N14.supFee at h₁ h₂
  change _ ≤ _ * err N 0.222 0.22975 at h₁
  change _ ≤ _ * err N 0.22975 0.2945 at h₂
  have e : paidError N 0.222 0.2945 = paidError N 0.222 0.22975 + paidError N 0.22975 0.2945 :=
    A77N14.split N _ (by norm_num : (0.222:ℝ) ≤ 0.22975) (by norm_num)
  linarith only [h₁,h₂,e,he,err_nn N 0.222 0.22975,err_nn N 0.22975 0.2945]

/-- Use 0.190322733 of the shared error to pay the overlap of the
two adjacent estimates. The large coefficient after .22975 costs
nothing from this budget, as the tail has its own orientation. -/
def spare (N : ℕ) :=
  0.66298021164 * A79N16.fee N 2 + 0.190322733 * A78N15.pairBudget N +
  0.326 * early N + 0.467707892 * B76N08.error N +
  0.424322733 * err N 0.216 0.222 + 0.537201413 * err N 0.22975 0.2945

private theorem b_nn (N : ℕ) : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _

theorem spare_floor (N : ℕ) : 0.66298021164 * A79N16.fee N 2 ≤ spare N := by
  unfold spare
  linarith only [A78N15.pairBudget_nn N,A79N08.early_nn N,b_nn N,
    err_nn N 0.216 0.222,err_nn N 0.22975 0.2945]

theorem absorb (hn : threshold ≤ N) (he : Even N) :
    paidError N 0.222 0.2945 + spare N + choice N + 0.00006804140458 * H N ≤
      A80N14.simultaneous N + (409/566) * B76N08.error N := by
  unfold A80N14.simultaneous A80N14.paid spare
  linarith only [orientation hn,split_paid hn,A80N14.disjoint_price hn he,
    b_nn N,Article169.A79N08.early_price N,fee_nn N 2]

/-- Alternatively leave the entire (409/566) credit in baseRest. -/
theorem absorb_separate (hn : threshold ≤ N) (he : Even N) :
    paidError N 0.222 0.2945 + 0.40807326266 * A79N16.fee N 2 +
      0.44522968197 * A78N15.pairBudget N + 0.326 * early N +
      0.25490694897 * err N 0.216 0.22975 + 0.424322733 * err N 0.216 0.222 +
      0.79210836197 * err N 0.22975 0.2945 + choice N + 0.00006804140458 * H N ≤
      A80N14.simultaneous N := by
  unfold A80N14.simultaneous A80N14.paid
  linarith only [orientation hn,split_paid hn,A80N14.disjoint_price hn he,
    b_nn N,Article169.A79N08.early_price N,fee_nn N 2,A78N15.pairBudget_nn N,
    err_nn N 0.216 0.22975,err_nn N 0.22975 0.2945]

/-- Local net cost of the remaining panel, prior to removing excluded rows. -/
def released (N : ℕ) := A80N14.leftTotal N + A80N14.unused N +
  A80N14.Exclusion.released N + A79N14.extra N + choice N

theorem rest_net (hn : threshold ≤ N) (he : Even N) :
    Pair77.rest N + Select83.charge N - Window79.pairGain N + released N + spare N ≤
      A78N14.baseRest N 0.222 + (409/566) * B76N08.error N +
        4.88238222080612 * H N + 4.00000000000005 * totalErr N := by
  have h : Select83.charge N ≤ 4.00000000000005 * totalErr N - A80N14.bonus N :=
    min_le_left _ _
  unfold A80N14.bonus A80N14.cornerGain at h
  unfold released
  linarith only [h,A79N14.rest_local hn he,absorb hn he]


open Panel74 (residue)
open A79N08 (ceilingAt)
open private Article169.A79N14.term Article169.A79N14.g Article169.A79N14.shift
  Article169.A79N14.orderedMesh Article169.A79N14.raised from A79N14
open private Article169.A77N14.rect Article169.A77N14.payment Article169.A77N14.qpos
  Article169.A77N14.sub from A77N14
open private Article169.BN15.local_pos from Route58.N15
local notation "box" => Article169.A77N14.rect
local notation "meshTerm" => Article169.A79N14.term
local notation "toBox" => Article169.A77N14.sub

/-- Charge only the actual excess above the pointwise sieve ceiling. -/
def excess (N : ℕ) (a b : ℝ) := ∑ z ∈ A77N14.strip N a b,
  residue N z * max 0 (Anchor57.actual N z - ceilingAt N z)

theorem excess_le (hn : threshold ≤ N) (he : Even N) {a b : ℝ}
    (ha : 0.1953125 ≤ a) (hb : b ≤ 0.2945) :
    excess N a b ≤ paidError N a b := by
  refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)
  obtain ⟨hr,hq⟩ := mem_product.mp (toBox hn ha hb hz)
  obtain ⟨hq',hl,hu⟩ := mem_filter.mp hq
  have h := Article169.A79N14.raised hn he hr hq' (ha.trans hl) (hu.trans_le hb)
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2 (Article169.A77N14.qpos hn hq)
  refine max_le (abs_nonneg _) ?_
  unfold ceilingAt
  linarith only [h,show 0 ≤ A78N03.gap N z from le_max_left _ _]

private theorem ceiling_sum (hn : threshold ≤ N) :
    (∑ z ∈ A77N14.strip N 0.222 0.2945, residue N z * ceilingAt N z) ≤
      0.75554192063813 * H N := by
  have sub := toBox hn (by norm_num : (0.1953125:ℝ) ≤ 0.222) (le_refl 0.2945)
  have nn (z) (hz : z ∈ box N 0.222 0.2945) : 0 ≤ ceilingAt N z := by
    obtain ⟨hr,hq⟩ := mem_product.mp hz
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (P13.hpos (above hn)).le) (div_nonneg (by norm_num) ?_))
      (Article169.BN15.local_pos hn hr)) (Article169.A77N14.qpos hn hq)
    linarith only [(BM19.band_size hr).2,(mem_filter.mp hq).2.2]
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun z hz _ =>
    mul_nonneg (le_max_left _ _) (nn z hz))) ?_
  have e : (∑ z ∈ box N 0.222 0.2945, residue N z * ceilingAt N z) =
      (12.900735856423 * H N) * ∑ z ∈ box N 0.222 0.2945, meshTerm 2 N z := by
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [(Article169.A77N14.payment (by norm_num) le_rfl hz).1]
    unfold ceilingAt Article169.A79N14.term Article169.A79N14.g
    rw [show Article169.A79N14.shift 2 = 161/750 by decide +kernel]
    push_cast
    ring
  rw [e]
  have hp := P13.hpos (above hn)
  linarith only [mul_le_mul_of_nonneg_left (Article169.A79N14.orderedMesh hn) hp.le,hp]

theorem ordered_excess (hn : threshold ≤ N) :
    A77N14.ordered N 0.222 0.2945 + A77N14.missed N 0.222 0.2945 +
      A79N14.orderedCredit N ≤ 0.75554192063813 * H N + excess N 0.222 0.2945 := by
  refine le_trans ?_ (add_le_add (ceiling_sum hn) le_rfl)
  unfold A77N14.ordered A77N14.missed A79N14.orderedCredit excess
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨hr,hq⟩ := mem_product.mp (toBox hn (by norm_num : (0.1953125:ℝ) ≤ 0.222)
    (le_refl 0.2945) hz)
  have hqle : A78N03.quoted N z ≤ ceilingAt N z := by
    have hu : 0 < 0.499899 - (V04.size N z.1 + V04.size N z.2) := by
      linarith only [(BM19.band_size hr).2,(mem_filter.mp hq).2.2]
    unfold A78N03.quoted ceilingAt
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Article169.BN15.local_pos hn hr)) (Article169.A77N14.qpos hn hq)
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hu]
    linarith only [P13.hpos (above hn)]
  rw [← mul_add,← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)
  unfold A78N03.gap
  rw [show BP03.orderedActual N z + (Anchor57.actual N z - BP03.orderedActual N z) =
    Anchor57.actual N z by ring,add_max]
  exact max_le (by linarith only [le_max_right (0:ℝ) (Anchor57.actual N z - ceilingAt N z)])
    (by linarith only [hqle,le_max_left (0:ℝ) (Anchor57.actual N z - ceilingAt N z)])

/-- The .222 to .22975 portion of the ordered sieve overrun is
already funded by the extension option, with a strict margin. -/
theorem overlap (hn : threshold ≤ N) :
    1.805 * excess N 0.222 0.22975 ≤ choice N := by
  refine le_trans ?_ (show A79N08.extra N 0.222 ≤ choice N from le_max_left _ _)
  unfold excess
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_min ?_ ?_) (le_max_left _ _)
  · have hr := (mem_product.mp (toBox hn (by norm_num : (0.1953125:ℝ) ≤ 0.222)
      (by norm_num : (0.22975:ℝ) ≤ 0.2945) hz)).1
    have hq := (mem_filter.mp hz).2.2
    have hp : 0 < 0.178 + V04.size N z.1 := add_pos_of_pos_of_nonneg (by norm_num)
      (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    have hp' : 0.34687 ≤ R70A04.price N z := by
      unfold R70A04.price R70A04.share R66A12.high
      rw [max_eq_left (show V04.size N z.2 - 0.2945 ≤ 0 by linarith only [hq]),le_div_iff₀ hp]
      exact le_trans (by linarith only [(BM19.band_size hr).2]) (le_max_right _ _)
    have h := (Article169.A77N14.payment (by norm_num) (by norm_num)
      (toBox hn (by norm_num : (0.1953125:ℝ) ≤ 0.222)
        (by norm_num : (0.22975:ℝ) ≤ 0.2945) hz)).2.2
    unfold A79N08.weight
    unfold A77N14.supFee at h
    linarith only [h,hp']
  · have h := (Article169.A77N14.payment (by norm_num) (by norm_num)
      (toBox hn (by norm_num : (0.1953125:ℝ) ≤ 0.222)
        (by norm_num : (0.22975:ℝ) ≤ 0.2945) hz)).2.2
    unfold A77N14.supFee at h
    linarith only [h]

/-- All the orientation terms before the .216 cut, with the
early rates left unrounded. -/
def front (N : ℕ) := lossAt N 1 + lossAt N 2 + (early N - earlyPrice N) +
  (1 - 409/566) * B76N08.error N

theorem front_floor (N : ℕ) :
    0.326 * early N + 0.277385159 * B76N08.error N ≤ front N := by
  unfold front
  linarith only [Article169.A76N03.ep N 1,Article169.A76N03.ep N 2,
    Article169.A79N08.early_price N,b_nn N]

/-- The part funded without spending any of the global second layer. -/
def localCredit (N : ℕ) := choice N + 0.234 * err N 0.216 0.22975 +
  err N 0.22975 0.2945 - excess N 0.222 0.2945

theorem local_floor (hn : threshold ≤ N) (he : Even N) :
    0.751505 * choice N + 0.234 * err N 0.216 0.222 + 0.34687868 * err N 0.22975 0.2945 ≤
      localCredit N := by
  have h₁ := A77N14.paid_le hn (by norm_num : (0.216:ℝ) ≤ 0.222)
    (by norm_num : (0.22975:ℝ) ≤ 0.2945)
  have h₂ := A77N14.paid_le hn (by norm_num : (0.216:ℝ) ≤ 0.22975) (le_refl 0.2945)
  unfold A77N14.supFee at h₁ h₂
  change _ ≤ _ * err N 0.222 0.22975 at h₁
  change _ ≤ _ * err N 0.22975 0.2945 at h₂
  have hf : err N 0.216 0.22975 = err N 0.216 0.222 + err N 0.222 0.22975 :=
    A79N08.split_sum (by norm_num : (0.216:ℝ) ≤ 0.222) (by norm_num) N _
  have hx : excess N 0.222 0.2945 = excess N 0.222 0.22975 + excess N 0.22975 0.2945 :=
    A77N14.split N _ (by norm_num : (0.222:ℝ) ≤ 0.22975) (by norm_num)
  have h := excess_le hn he (by norm_num : (0.1953125:ℝ) ≤ 0.222)
    (by norm_num : (0.22975:ℝ) ≤ 0.2945)
  have k := excess_le hn he (by norm_num : (0.1953125:ℝ) ≤ 0.22975) (le_refl 0.2945)
  unfold localCredit
  linarith only [h₁,h₂,h,k,hx,hf,overlap hn,err_nn N 0.222 0.22975,err_nn N 0.22975 0.2945]

def layerRate : ℝ := 0.9758 - (104/849) * 1.00000000000001
def retained (N : ℕ) := layerRate * A79N16.fee N 2 + front N + localCredit N

theorem retained_floor (hn : threshold ≤ N) (he : Even N) :
    0.85330294464075 * A79N16.fee N 2 + 0.326 * early N + 0.277385159 * B76N08.error N +
      0.751505 * choice N + 0.234 * err N 0.216 0.222 + 0.34687868 * err N 0.22975 0.2945 ≤
        retained N := by
  unfold retained layerRate
  linarith only [front_floor N,local_floor hn he,fee_nn N 2]

theorem excess_absorb (hn : threshold ≤ N) :
    excess N 0.222 0.2945 + retained N + 0.00006804140458 * H N ≤
      A80N14.simultaneous N + (409/566) * B76N08.error N := by
  unfold retained layerRate front localCredit A80N14.simultaneous A80N14.paid
  linarith only [orientation_full hn]

def deductions (N : ℕ) := A80N14.leftTotal N + A80N14.unused N +
  A80N14.Exclusion.released N + A79N14.extra N

/-- Retain the exact terminal sum when it is smaller than its analytic bound. -/
def lastCost (N : ℕ) := A78N14.tail N 0.2945 + A78N05.corner N

theorem rest_exact_tail (hn : threshold ≤ N) :
    Pair77.rest N + Select83.charge N - Window79.pairGain N + deductions N + retained N ≤
      A78N14.baseRest N 0.222 + (409/566) * B76N08.error N + lastCost N +
        0.75547370846355 * H N + 4.00000000000005 * totalErr N := by
  have hs : Select83.charge N ≤ 4.00000000000005 * totalErr N - A80N14.bonus N :=
    min_le_left _ _
  have hr := A78N14.remaining_eq N (by norm_num : (0.222:ℝ) ≤ 0.2945) le_rfl
  unfold A78N14.unpaid at hr
  unfold A80N14.bonus A80N14.cornerGain at hs
  unfold Pair77.rest deductions A79N14.extra A78N14.baseRest A78N14.baseOnly lastCost
  linarith only [hr,hs,excess_absorb hn,ordered_excess hn]

theorem rest_upper (hn : threshold ≤ N) (he : Even N) :
    Pair77.rest N + Select83.charge N - Window79.pairGain N + deductions N + retained N ≤
      A78N14.baseRest N 0.222 + (409/566) * B76N08.error N +
        4.88238222080612 * H N + 4.00000000000005 * totalErr N := by
  have h := rest_exact_tail hn
  unfold lastCost at h
  linarith only [h,A79N14.terminal hn he]

section Ranks
open Base59 BM19
open private Article169.R66A12.row from R66A12
open private Article169.A79N01.factors Article169.A79N01.divisor
  Article169.A79N01.cofactor from A79N01
local notation "chargeRow" => Article169.R66A12.row
variable {p j : ℕ} {x y : ℕ × ℕ}

def hits (N p : ℕ) := (A79N01.keys N).filter fun z => modulus {z.1,z.2} ∣ N-p

private theorem hit_start (hx : x ∈ hits N p) : x.1 ∈ start N p :=
  mem_filter.mpr ⟨(Article169.A79N01.factors (mem_filter.mp hx).1).1,
    dvd_trans (dvd_mul_right _ _) (Article169.A79N01.divisor
      (mem_filter.mp hx).1 (mem_filter.mp hx).2)⟩

private theorem hit_rest (hp : p ∈ active N j) (hx : x ∈ hits N p) : x.2 ∈ rest N p :=
  (Article169.A79N01.cofactor (mem_filter.mp hx).1 hp (mem_filter.mp hx).2).1

private theorem only_smaller (hn : threshold ≤ N) (hp : p ∈ active N 3)
    (hx : x ∈ hits N p) (hy : y ∈ hits N p) (hne : x.2 ≠ y.2) : x.2 < y.2 := by
  obtain ⟨hk,hd⟩ := mem_filter.mp hx
  have hl := A79N01.quotient_order hn hk hp hd
  obtain ⟨_,hc,he⟩ := Article169.A79N01.cofactor hk hp hd
  obtain ⟨q,hq⟩ := card_eq_one.mp hc
  have hm : y.2 ∈ (rest N p).erase x.2 := mem_erase.mpr ⟨hne.symm,hit_rest hp hy⟩
  rw [hq] at hm
  rw [he,hq,prod_singleton] at hl
  exact hl.trans_eq (mem_singleton.mp hm).symm

theorem unique_three (hn : threshold ≤ N) (hp : p ∈ active N 3) :
    (hits N p).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => Prod.ext ?_ ?_
  · exact card_le_one.mp (BP01.active_data hp).2.2.le _ (hit_start hx) _ (hit_start hy)
  · by_contra h
    exact (only_smaller hn hp hx hy h).not_ge (only_smaller hn hp hy hx (Ne.symm h)).le

def visible (N : ℕ) := (active N 3).filter fun p => (hits N p).Nonempty

private theorem reindex (N p : ℕ) :
    chargeRow N p (R70A04.price N) = ∑ z ∈ hits N p, R70A04.price N z := by
  rw [hits,sum_filter]
  rfl

theorem three_price (hn : threshold ≤ N) :
    (∑ p ∈ active N 3, chargeRow N p (R70A04.price N)) ≤
      0.370395243 * (visible N).card := by
  have h : (∑ p ∈ active N 3, chargeRow N p (R70A04.price N)) =
      ∑ p ∈ visible N, chargeRow N p (R70A04.price N) := by
    symm
    refine sum_subset (filter_subset _ _) fun p hp hnp => ?_
    have hem : ¬ (hits N p).Nonempty := fun h => hnp (mem_filter.mpr ⟨hp,h⟩)
    rw [reindex,not_nonempty_iff_eq_empty.mp hem,sum_empty]
  rw [h,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp',x,hx⟩ := mem_filter.mp hp
  have he : hits N p = {x} := eq_singleton_iff_unique_mem.mpr
    ⟨hx,fun _ hy => card_le_one.mp (unique_three hn hp') _ hy _ hx⟩
  rw [reindex,he,sum_singleton,R70A04.price,R70A04.share]
  have hs := (BM19.start_size (hit_start hx)).1
  unfold ordinary at hs
  rw [div_le_iff₀ (by linarith only [hs] : 0 < 0.178 + V04.size N x.1)]
  exact max_le (by linarith only [hs])
    (by linarith only [hs,show 0 ≤ R66A12.high N x.2 from le_max_left _ _])

/-- For rank four the full clipped excess cancels. In particular no
second copy of the large-side surplus is needed on the right. -/
theorem four_price (hp : p ∈ active N 4) :
    chargeRow N p (R70A04.price N) ≤ boosted N p / R66A11.cap N p + R70A04.surplus N p := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have hm : r ∈ start N p := by simp [hr]
  have he : (∑ q ∈ rest N p, R66A12.high N q) = BP19.excess N p := by
    rw [rest,sum_sdiff_eq_sub (BM19.start_subset (BP01.active_data hp).1),hr,sum_singleton,
      show R66A12.high N r = 0 from max_eq_left (by linarith only [(BM19.start_size hm).2]),sub_zero]
    rfl
  have hs : hits N p ⊆ start N p ×ˢ rest N p :=
    fun _ hx => mem_product.mpr ⟨hit_start hx,hit_rest hp hx⟩
  rw [reindex]
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs ?_) ?_
  · exact fun _ _ _ => div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
      (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
  rw [sum_product,hr,sum_singleton]
  have hk : (rest N p).card = 3 := BP01.rest_card hp
  have h := BP19.point (mem_filter.mp (R64A06.active_positive hp)).1
  rw [(mem_filter.mp hp).2,Nat.cast_ofNat] at h
  have hq (q : ℕ) : R70A04.share N q = 0.2945 / 3 - R66A12.high N q +
      max 0 (R66A12.high N q - 0.2945 / 3) := by
    unfold R70A04.share
    rcases le_total (R66A12.high N q) (0.2945 / 3) with h'|h'
    · rw [max_eq_right (sub_nonneg.mpr h'),max_eq_left (sub_nonpos.mpr h'),add_zero]
    · rw [max_eq_left (sub_nonpos.mpr h'),max_eq_right (sub_nonneg.mpr h')]
      ring
  unfold R70A04.surplus
  rw [← add_div]
  simp only [R70A04.price,← sum_div,R66A11.cap,hr,sum_singleton]
  refine div_le_div_of_nonneg_right ?_ (add_nonneg (by norm_num)
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
  simp only [hq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hk,Nat.cast_ofNat]
  linarith only [h,he]

theorem active_price (hn : threshold ≤ N) :
    A77N11.activeBill N - Panel74.surplus N ≤
      0.370395243 * (visible N).card + R66A11.rankWeight N 4 := by
  have h := sum_le_sum (s := active N 4) fun _ hp => four_price hp
  rw [sum_add_distrib] at h
  rw [A77N11.activeBill,R66A13.split_both]
  unfold Panel74.surplus R66A11.rankWeight
  linarith only [h,three_price hn]

end Ranks
open private Article169.A81N14.left_eq Article169.A81N14.transpose from A81N14

/-- Credits independent of the two alternative ways of charging the ranks. -/
def common (N : ℕ) :=
  0.13074 * ((Side75A15.collisions N).card:ℝ) + 0.10597 * Next75A15.singlePairs N +
  A81N14.shortfall N + A80N14.unused N +
  max 0 (A77N03.Left.base N - 0.076584186333421 * H N)

def realized (N : ℕ) := common N + B76N08.amount N false + A77N08.base N 0.222 +
  A81N14.misses N + A79N14.orderedCredit N + A77N14.missed N 0.222 0.2945

theorem base_eq (hn : threshold ≤ N) :
    A78N14.baseRest N 0.222 + (409/566) * B76N08.error N - deductions N + realized N =
      A77N11.activeBill N - Panel74.surplus N + A81N14.multi N := by
  have h := A77N08.split_base hn (by norm_num [A77N08.Valid] : A77N08.Valid 0.222)
  unfold A78N14.baseRest A78N14.baseOnly deductions realized common A81N14.misses
    A79N14.extra Rank75.credit A80N14.Exclusion.released A81N14.multi
  linarith only [h,B76N08.split_bill hn,A77N11.active_eq N,Article169.A81N14.left_eq N]

theorem base_price (hn : threshold ≤ N) :
    A78N14.baseRest N 0.222 + (409/566) * B76N08.error N - deductions N + realized N ≤
      0.370395243 * (visible N).card + R66A11.rankWeight N 4 + A81N14.multi N := by
  rw [base_eq hn]
  exact add_le_add (active_price hn) le_rfl

/-- The analytic branch releases the central payments and the actual
misses on both sides of .222. -/
def rankBill (N : ℕ) := 0.370395243 * (visible N).card + R66A11.rankWeight N 4 +
  A81N14.multi N + lastCost N + 0.75547370846355 * H N - realized N - retained N

theorem ranked (hn : threshold ≤ N) :
    Pair77.rest N + Select83.charge N - Window79.pairGain N ≤
      rankBill N + 4.00000000000005 * totalErr N := by
  unfold rankBill
  linarith only [rest_exact_tail hn,base_price hn]

/-- If the actual ordered sum is retained, there is no ordered excess
to fund. The full choice and the entire layer credit remain. -/
def uncut (N : ℕ) := layerRate * A79N16.fee N 2 + front N + choice N +
  0.234 * err N 0.216 0.22975 + err N 0.22975 0.2945

def signedBill (N : ℕ) := A81N14.residual N + A81N14.multi N + A81N14.saved N -
  A81N14.returned N - A81N14.unused N - common N - uncut N - 0.00006821217458 * H N

theorem signed_upper (hn : threshold ≤ N) :
    Pair77.rest N + Select83.charge N - Window79.pairGain N ≤
      signedBill N + 4.00000000000005 * totalErr N := by
  have hs : Select83.charge N ≤ 4.00000000000005 * totalErr N - A80N14.bonus N :=
    min_le_left _ _
  have ht := Article169.A81N14.transpose hn
  have ha := excess_absorb hn
  unfold retained localCredit at ha
  unfold A78N05.ordered A81N14.misses at ht
  unfold A80N14.bonus A80N14.cornerGain A80N14.Exclusion.released at hs
  unfold Pair77.rest A77N08.remaining Rank75.credit signedBill common A81N14.multi uncut
  linarith only [hs,ht,ha,Article169.A81N14.left_eq N,A81N14.signed_eq N]


section Multiple
open Base59 BQ16
open private Article169.A80N14.Exclusion.narrow from A80N14
open private Article169.B76N16.sides Article169.B76N16.bounds from B76N16
open private Article169.A81N08.tariff_calc from A81N08
local notation "sidesOf" => Article169.B76N16.sides

/-- Secant bound on the reciprocal anchor denominator. -/
theorem anchor_price {p r : ℕ} (hr : r ∈ start N p) (q : ℕ) :
    R70A04.price N (r,q) + 1.308 * (V04.size N r - ordinary) ≤ 0.370395243 := by
  obtain ⟨hl,hu⟩ := BM19.start_size hr
  have hx : (V04.size N r - ordinary) * (0.178 + V04.size N r) ≤
      (V04.size N r - ordinary) * 0.283 :=
    mul_le_mul_of_nonneg_left (by linarith only [hu]) (sub_nonneg.mpr hl)
  unfold ordinary at hl hx ⊢
  change R70A04.share N q / (0.178 + V04.size N r) + _ ≤ _
  rw [← le_sub_iff_add_le,div_le_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N r)]
  have ht : 0 ≤ R66A12.high N q := le_max_left _ _
  unfold R70A04.share
  apply max_le <;> linarith only [hx,hl,ht]

def anchorSaving (N p : ℕ) := ∑ r ∈ start N p,
  ∑ _ ∈ sidesOf N p, 1.308 * (V04.size N r - ordinary)

def multiples (N : ℕ) := Base57.clean N \ single N

def signedRate (N p : ℕ) :=
  0.370395243 * (start N p).card * (sidesOf N p).card -
    A78N16.refund (start N p).card (sidesOf N p).card (countAt N p 1)

def multiBill (N : ℕ) :=
  ∑ p ∈ multiples N, (signedRate N p - anchorSaving N p)

theorem multiple_price (N : ℕ) :
    A81N14.multi N - A78N16.rebate N ≤ multiBill N := by
  unfold A81N14.multi A78N16.rebate multiBill multiples
  rw [← sum_sub_distrib]
  refine sum_le_sum fun p _ => ?_
  have h := sum_le_sum (s := start N p) fun r hr =>
    sum_le_sum (s := sidesOf N p) fun q _ => anchor_price hr q
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  unfold Article169.A80N14.Exclusion.narrow signedRate anchorSaving
  simp only [sum_const,nsmul_eq_mul]
  linarith only [h]

theorem multiple_comparison (hn : threshold ≤ N) :
    multiBill N + (∑ p ∈ multiples N, anchorSaving N p) +
      0.000000757 * (∑ p ∈ multiples N, ((start N p).card:ℝ) * (sidesOf N p).card) ≤
        ∑ p ∈ multiples N, A81N08.rate N p := by
  rw [multiBill,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hk : (start N p).card ≠ 1 := fun he => hs (mem_filter.mpr ⟨hc,he⟩)
  have h := Article169.A81N08.tariff_calc (v := countAt N p 1)
    (Article169.B76N16.bounds hn (mem_inter.mp hc).1).1 hk
  unfold signedRate A81N08.rate
  linarith only [h]

end Multiple

/-- No remaining unidentified part of baseRest. The two alternatives
use precisely the same multiple-anchor and second-layer accounts. -/
def analytic (N : ℕ) := 0.370395243 * (visible N).card + R66A11.rankWeight N 4 +
  lastCost N + 0.75547370846355 * H N - realized N - retained N

def direct (N : ℕ) := A81N14.residual N + A81N14.saved N -
  A81N14.returned N - A81N14.unused N - common N - uncut N - 0.00006821217458 * H N

def otherRefunds (N : ℕ) := A78N16.saved N + A78N03.credit N 0.222 + 2 * A78N17.plus00 N +
  Window79.extra N + A80N13.uplift N + B81N19.combined N + B81N20.recovered N

def net (N : ℕ) := min (analytic N) (direct N) + multiBill N + 4.00000000000005 * totalErr N +
  (500/89) * (Balance78.charge N - Balance78.rebate N) - otherRefunds N

theorem net_price (hn : threshold ≤ N) :
    Window78.cost N + Select83.charge N - Select83.refunds N ≤ net N := by
  have h : Pair77.rest N + Select83.charge N - Window79.pairGain N -
      A81N14.multi N - 4.00000000000005 * totalErr N ≤ min (analytic N) (direct N) := by
    refine le_min ?_ ?_
    · have ha := ranked hn
      unfold rankBill at ha
      unfold analytic
      linarith only [ha]
    · have hd := signed_upper hn
      unfold signedBill at hd
      unfold direct
      linarith only [hd]
  unfold Window78.cost Select83.refunds Window78.credit Window78.shortCredit net otherRefunds
  linarith only [h,multiple_price N]

def deficit (N : ℕ) := net N - 0.201645558753963809836547621716121422 * H N -
  6.191978599049586524147227031460674157 * (H N / Real.log N)

theorem pair_limit (hn : threshold ≤ N) :
    Window78.cost N + Select83.charge N - Close83.pairLimit N ≤ deficit N := by
  unfold Close83.pairLimit deficit
  linarith only [net_price hn]

theorem count (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - deficit N < (D b170 N:ℝ) := by
  have h := pair_limit hn
  unfold Close83.pairLimit at h
  linarith only [h,Select83.effective hn he]

/-- The pointwise method keeps at least the entire earlier disjoint
allowance, including choice. Both lower bounds can be used for one N. -/
theorem dominates (hn : threshold ≤ N) (he : Even N) :
    choice N + spare N ≤ retained N := by
  have h := excess_le hn he (by norm_num : (0.1953125:ℝ) ≤ 0.222) (le_refl 0.2945)
  unfold retained localCredit layerRate spare
  linarith only [h,split_paid hn,front_floor N,A80N14.disjoint_price hn he,fee_nn N 2]

def lowerCredit (N : ℕ) := max (choice N + spare N)
  (0.85330294464075 * A79N16.fee N 2 + 0.326 * early N + 0.277385159 * B76N08.error N +
    0.751505 * choice N + 0.234 * err N 0.216 0.222 + 0.34687868 * err N 0.22975 0.2945)

theorem analytic_bound (hn : threshold ≤ N) (he : Even N) :
    analytic N + realized N + lowerCredit N +
      (1000/283) * (∑ p ∈ Base59.active N 4, A81N08.sidePay N p) ≤
    0.370395243 * (visible N).card + ((Base59.active N 4).card:ℝ) +
      4.88238222080612 * H N := by
  have h : lowerCredit N ≤ retained N := max_le (dominates hn he) (retained_floor hn he)
  unfold analytic lastCost
  linarith only [h,A79N14.terminal hn he,A81N08.fourth_side hn]

/-- A version without either ordered sum, active rank weights, or
the marked balance. No positivity assumption on the margin. -/
theorem numeric (hn : threshold ≤ N) (he : Even N) :
    Window78.cost N + Select83.charge N - Close83.pairLimit N +
      realized N + lowerCredit N + otherRefunds N +
      (1000/283) * (∑ p ∈ Base59.active N 4, A81N08.sidePay N p) +
      (500/89) * A81N07.balance N ≤
    0.370395243 * (visible N).card + ((Base59.active N 4).card:ℝ) + multiBill N +
      (4.88238222080612 + (500/89)*1.27786194765625 -
        0.201645558753963809836547621716121422) * H N +
      (4.00000000000005 + (500/89)*0.281830080001) * totalErr N -
      (6.191978599049586524147227031460674157 + (500/89)*0.13701137) * (H N / Real.log N) := by
  have h := pair_limit hn
  unfold deficit net at h
  linarith only [h,min_le_left (analytic N) (direct N),analytic_bound hn he,A81N07.net_upper hn he]

#print axioms orientation_full
#print axioms absorb
#print axioms ordered_excess
#print axioms overlap
#print axioms retained_floor
#print axioms rest_upper
#print axioms base_price
#print axioms multiple_comparison
#print axioms net_price
#print axioms pair_limit
#print axioms count
#print axioms dominates
#print axioms numeric
end Article169.A85N02
