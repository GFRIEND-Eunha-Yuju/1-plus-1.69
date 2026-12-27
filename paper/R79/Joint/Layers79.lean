import A79N04
import A79N16
import A79N13

/-! Include the additional bands in the same disjoint family as the old
singletons, pairs and triples. No such test can charge the fourth layer. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.Layers79
open Finset Sift Base57 BQ16 Anchor57 Charge55 Filter
open Real Base60 GoldbachBelowTwo.Sieve
open A79N04.Estimate (newFee signedPick ids)
open A79N16 (first_three fee)
variable {N : ℕ}

open private Article169.A79N04.Estimate.cell Article169.A79N04.Estimate.cell_key Article169.A79N04.Estimate.cell_sum Article169.A79N04.Estimate.two Article169.A79N04.Estimate.three Article169.A79N04.Estimate.idx Article169.A79N04.Estimate.support Article169.A79N04.Estimate.signed_rows from A79N04
open A78N17 (singleCost plus00)
open private Article169.A77N04.coreFee Article169.A77N04.tailFee Article169.A77N04.tail_nn
  Article169.A77N04.early_pairs Article169.A77N04.innerRows Article169.A77N04.cell
  Article169.A77N04.cell_key Article169.A77N04.cell_sum Article169.A77N04.support
  Article169.A77N04.up Article169.A77N04.levy Article169.A77N04.mixed
  Article169.A77N04.two Article169.A77N04.three from A77N04
open private Article169.R66A14.ids Article169.R66A14.idx from R66A14
open private Article169.BE15.level_lt from Route56.E15
open private Article169.Next75A17.price00 Article169.Next75A17.fee from Next75A17
open private Article169.A77N17.root_lower from A77N17
section Joint
open Duo55 Kernel53 Scheme53 Ideal53
open private Article169.BG17.fits from Route57.G17
open private Article169.Next75A17.mixed_abs_sum from Next75A17
local notation "labels" => Article169.R66A14.ids

open private Article169.A79N13.pure00 Article169.A79N13.inner Article169.A79N13.levy
  Article169.A79N13.price00 from A79N13
open private Article169.BP12.sub from Route59.P12
open A79N13 (sideErr)

theorem joint (hn : threshold ≤ N) (he : Even N) :
    singleCost N + (Article169.A79N13.pure00 N + sideErr N + Next75A17.tripleErr N + Article169.A77N04.tailFee N + newFee N) ≤ 1.00000000000001 * (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3) := by
  let old := Article169.A77N04.innerRows N ∪ (labels).biUnion (Article169.A77N04.cell N)
  let U := old ∪ ids.biUnion (Article169.A79N04.Estimate.cell N)
  have dp : (↑ids : Set ℕ).PairwiseDisjoint (Article169.A79N04.Estimate.cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (Article169.A79N04.Estimate.cell_key hn ha).1
    have h := (Article169.A79N04.Estimate.cell_key hn hb).2 q hq
    have hi' := Article169.A79N04.Estimate.idx hi
    omega
  have dd : Disjoint old (ids.biUnion (Article169.A79N04.Estimate.cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (Article169.A79N04.Estimate.cell_key hn ht).1
    have hi' := Article169.A79N04.Estimate.idx hi
    rcases mem_union.mp ha with h|h
    · have hsub : t ⊆ early N := by
        rcases mem_union.mp h with h|h <;> exact (mem_powersetCard.mp h).1
      have ht' := (mem_filter.mp (hsub hq)).2
      omega
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp h
    have h := (Article169.A77N04.cell_key ha).2 q hq
    have hj' := Article169.R66A14.idx hj
    omega
  have hd : Disjoint (Article169.A77N04.innerRows N) ((labels).biUnion (Article169.A77N04.cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
    have hsub : t ⊆ early N := by
      rcases mem_union.mp ha with h|h <;> exact (mem_powersetCard.mp h).1
    exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp (hsub hq)).2)
  have hp : (↑labels : Set ℕ).PairwiseDisjoint (Article169.A77N04.cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ha).1
    have h := (Article169.A77N04.cell_key hb).2 q hq
    have hi' := Article169.R66A14.idx hi
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
      exact Article169.A79N04.Estimate.support hn hi hit
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    exact Article169.A77N04.support hn hi hit
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let flag (t : Finset ℕ) := if t.card = 1 then true else if t ∈ (BP12.middle N).powersetCard 2 then true else Article169.A77N04.up t
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with ha|ha
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
      rcases mem_union.mp hit with h|h
      · rw [Article169.A79N04.Estimate.two h]; decide
      · rw [Article169.A79N04.Estimate.three hn hi h]; decide
    rcases mem_union.mp ha with ha|ha
    · rcases mem_union.mp ha with h|h
      · rw [(mem_powersetCard.mp h).2]; decide
      · rw [(mem_powersetCard.mp h).2]; decide
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have jointInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_⟩
      rw [BE07.radius,show modulus {q} = q by simp [modulus]]
      exact BD19.admissible hn _ hq
    exact info t h
  have sz (t : Finset ℕ) (ht : t ∈ A ∪ U) : 0 < t.card ∧ t.card ≤ 3 := by
    refine ⟨(jointInfo t ht).1,?_⟩
    rcases mem_union.mp ht with ha|ha
    · obtain ⟨q,_,rfl⟩ := mem_image.mp ha
      simp
    rcases mem_union.mp ha with h|h
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
      rcases mem_union.mp hit with h|h
      · rw [Article169.A79N04.Estimate.two h]; decide
      · rw [Article169.A79N04.Estimate.three hn hi h]
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with ht|ht
      · rw [(mem_powersetCard.mp ht).2]; decide
      · rw [(mem_powersetCard.mp ht).2]
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]
  have h := first_three (s := A ∪ U) (D := BE07.radius N) hn he
    (fun t ht ↦ (jointInfo t ht).2.1) sz (fun t ht ↦ (jointInfo t ht).2.2) flag
  rw [sum_union ha] at h
  unfold A at h
  rw [sum_image (by intro a _ b _ hab; simpa using hab)] at h
  have hb' : singleCost N + (∑ t ∈ U, Article169.A79N13.levy N t) ≤
      1.00000000000001 * (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3) := by
    refine le_trans ?_ h
    · refine add_le_add (sum_le_sum fun q _ ↦ ?_) (sum_le_sum fun t ht ↦ ?_)
      · rw [show flag {q} = true by simp [flag],BE07.radius,show modulus {q} = q by simp [modulus]]
        exact le_rfl
      · simp only [flag,ite_eq_right (nd t ht),Article169.A79N13.levy]
        split <;> exact le_rfl
  clear h
  have h := hb'
  have h23 : Disjoint (duo N) ((early N).powersetCard 3) :=
    disjoint_left.mpr fun t h₂ h₃ ↦ by
      have := (mem_powersetCard.mp h₂).2
      have := (mem_powersetCard.mp h₃).2
      omega
  unfold U old at h
  rw [sum_union dd,sum_biUnion dp,sum_union hd,sum_biUnion hp,Article169.A77N04.innerRows,sum_union h23] at h
  refine le_trans (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (Article169.A79N13.inner N) ?_) ?_) ?_)) h
  · refine sum_le_sum fun t ht ↦ ?_
    have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
      have := (mem_powersetCard.mp ht).2
      have := (mem_powersetCard.mp h2).2
      omega
    rw [Article169.A79N13.levy,ite_eq_right hn2,Article169.A77N04.levy,
      show Article169.A77N04.up t = true by simp [Article169.A77N04.up,(mem_powersetCard.mp ht).2]]
    exact le_rfl
  · refine sum_le_sum fun i hi ↦ ?_
    refine le_trans (le_of_eq (Article169.A77N04.cell_sum N hi).symm) (sum_le_sum fun t ht ↦ ?_)
    have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
      obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
      have hearly := (Article169.BP12.sub N) ((mem_powersetCard.mp h2).1 hq)
      exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp hearly).2)
    rw [Article169.A79N13.levy,ite_eq_right hn2]
  refine sum_le_sum fun i hi ↦ ?_
  refine le_trans (Article169.A79N04.Estimate.cell_sum hn hi) (sum_le_sum fun t ht ↦ ?_)
  have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
    obtain ⟨q,hq,hlev⟩ := (Article169.A79N04.Estimate.cell_key hn ht).1
    have hearly := (Article169.BP12.sub N) ((mem_powersetCard.mp h2).1 hq)
    have h1 := Article169.A79N04.Estimate.idx hi
    have h2 := (mem_filter.mp hearly).2
    omega
  rw [Article169.A79N13.levy,ite_eq_right hn2]
end Joint

section Balance
open private Article169.A79N13.pure00 Article169.A79N13.price00 from A79N13
open Base57 Anchor57
open A78N17 (plus00 singleCost netCost)
theorem net_lower (hn : threshold ≤ N) (he : Even N) :
    0.9892769601484378766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * newFee N -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤ Exact78.total N + signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    joint hn he,Article169.A79N04.Estimate.signed_rows hn he,A77N04.gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]

end Balance

#print axioms joint
#print axioms net_lower
end Article169.Layers79
