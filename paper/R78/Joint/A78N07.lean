import Pair77

/-! Pay the single-side rank-four rows with the signed Richert score.
The same polynomial absorbs every two-side row after the Pair77 fee.
Its first three moments are priced before clipping. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.A78N07
open Finset Sift BQ16 Base57 Charge55 Filter
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A76N18.counts from A76N18
open private Article169.B76N18.band1 Article169.B76N18.band2 from B76N18
variable {N p : ℕ}

def payRow (N p : ℕ) : ℝ :=
  let z := countAt N p 0
  let b := Base60.b N p
  Unified77.side N p * (1 - (z:ℝ) + z.choose 2) -
    0.1675 * (b.choose 2:ℝ) * (1 - (z:ℝ)) + 0.09125 * b.choose 3

def budget (N : ℕ) := ∑ p ∈ V20.survivors N, payRow N p

private theorem table : ∀ b ∈ range 12, 670 * b.choose 2 ≤ 640 * b + 365 * b.choose 3 := by
  decide +kernel

private theorem inclusion : ∀ z ∈ range 12, z ≤ 1 + z.choose 2 := by decide +kernel

theorem pay_nn (hp : p ∈ V20.survivors N) : 0 ≤ payRow N p := by
  have h := Clip76.cap hp
  have hb := Article169.BQ16.side_eq hp
  by_cases hz : countAt N p 0 = 0
  · have hc := table (Base60.b N p) (mem_range.mpr (by omega))
    have hd := (Nat.cast_le (α := ℝ)).mpr hc
    rw [hb] at hd
    push_cast at hd
    simp only [payRow,hz,Unified77.side,hb,Nat.choose,Nat.cast_zero]
    linarith only [hd,Nat.cast_nonneg (α := ℝ) (countAt N p 1)]
  · have ht := inclusion (countAt N p 0) (mem_range.mpr (by omega))
    have ht' := (Nat.cast_le (α := ℝ)).mpr ht
    push_cast at ht'
    have hz' : (1:ℝ) ≤ countAt N p 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hu : 0 ≤ Unified77.side N p := by unfold Unified77.side; positivity
    unfold payRow
    dsimp only
    refine add_nonneg (sub_nonneg.mpr ?_) (by positivity)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hz'))
      (mul_nonneg hu (by linarith only [ht']))

theorem moments (N : ℕ) :
    budget N =
    0.175 * (J12a.bandCount N 1 - cross N 0 1 + Fine66.tri N 1 0) +
    0.16 * (J12a.bandCount N 2 - cross N 0 2 + Fine66.tri N 2 0) -
    0.1675 * (Base60.sidePairs N - BQ14.sideTriples N) + 0.09125 * B76N18.cube N := by
  rw [Article169.A76N18.counts,Article169.A76N18.counts]
  simp only [budget,cross,Fine66.tri,Base60.sidePairs,BQ14.sideTriples,B76N18.cube,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  have h : Base60.a N p = countAt N p 0 := rfl
  rw [h]
  unfold payRow Unified77.side
  ring

theorem budget_upper (hn : threshold ≤ N) (he : Even N) :
    budget N ≤ 0.442511371233614019 * H N + 6.12 * totalErr N := by
  rw [moments]
  linarith only [Article169.B76N18.band1 hn he,Article169.B76N18.band2 hn he,
    R66A08.pair01 hn he,R66A08.pair02 hn he,R70A16.tri10 hn he,R70A16.tri20 hn he,
    B76N18.second_lower hn he,B76N18.cube_upper hn he,P13.hpos (above hn)]

def sector (N : ℕ) := (Pair77.rows N).filter fun p =>
  Base60.b N p = 1 ∧ (N-p).primeFactorsList.length = 4

def keep (N : ℕ) := (Pair77.rows N).filter fun p => Base60.b N p ≤ 1 ∧ 0 < score N p
def left (N : ℕ) := ∑ p ∈ keep N, score N p
def refund (N p : ℕ) := payRow N p + (if p ∈ keep N then score N p else 0) - Pair77.weight N p
def returned (N : ℕ) := ∑ p ∈ Pair77.rows N, refund N p
def unused (N : ℕ) := ∑ p ∈ V20.survivors N \ Pair77.rows N, payRow N p

theorem clean (hn : threshold ≤ N) (hp : p ∈ Pair77.rows N) : p ∈ Base57.clean N :=
  Support77.clean hn (mem_filter.mp hp).1

theorem light (hn : threshold ≤ N) (hp : p ∈ Pair77.rows N) (hb : Base60.b N p ≤ 1) :
    payRow N p = Unified77.side N p ∧ Pair77.weight N p = score N p + Unified77.side N p := by
  have hz := (mem_filter.mp (mem_filter.mp hp).1).2
  have he := Article169.BQ16.side_eq (mem_inter.mp (clean hn hp)).1
  have hfee : Pair77.fee N p = 0 := by
    have hx : countAt N p 1 ≤ 1 := by omega
    have hy : countAt N p 2 ≤ 1 := by omega
    unfold Pair77.fee
    interval_cases countAt N p 1 <;> interval_cases countAt N p 2 <;>
      first | omega | norm_num [Pair77.units,Nat.choose]
  refine ⟨?_,by rw [Pair77.weight,hfee,sub_zero]⟩
  simp [payRow,hz,Nat.choose_eq_zero_of_lt (show Base60.b N p < 2 by omega),
    Nat.choose_eq_zero_of_lt (show Base60.b N p < 3 by omega)]

theorem dual (hn : threshold ≤ N) (hp : p ∈ Pair77.rows N) (hb : Base60.b N p = 2) :
    Pair77.weight N p + Clip76.tail N p + 0.03 * countAt N p 1 ≤ payRow N p := by
  have hz := (mem_filter.mp (mem_filter.mp hp).1).2
  have he := Article169.BQ16.side_eq (mem_inter.mp (clean hn hp)).1
  have hw := Pair77.weight_cap hn hp
  have hx : countAt N p 1 ≤ 2 := by omega
  have hy : countAt N p 2 ≤ 2 := by omega
  rw [Pair77.fee] at hw
  simp only [payRow,hz,hb,Unified77.side]
  interval_cases countAt N p 1 <;> interval_cases countAt N p 2 <;>
    first | omega | (norm_num [Pair77.units,Nat.choose] at hw ⊢; linarith only [hw])

theorem refund_nn (hn : threshold ≤ N) (hp : p ∈ Pair77.rows N) : 0 ≤ refund N p := by
  rw [refund]
  by_cases hb : Base60.b N p ≤ 1
  · obtain ⟨h1,h2⟩ := light hn hp hb
    rw [h1,h2]
    split
    · exact le_of_eq (by ring)
    · next hx =>
      have hs : score N p ≤ 0 := le_of_not_gt fun hs => hx (mem_filter.mpr ⟨hp,hb,hs⟩)
      linarith only [hs]
  · have hc := (Pair77.labels hn hp).1
    have hg : p ∉ keep N := fun h => hb (mem_filter.mp h).2.1
    have ht : 0 ≤ Clip76.tail N p := by unfold Clip76.tail; positivity
    rw [ite_eq_right hg]
    linarith only [dual hn hp (by omega),ht,Nat.cast_nonneg (α := ℝ) (countAt N p 1)]

theorem support (hn : threshold ≤ N) (hp : p ∈ keep N) :
    (N-p).primeFactorsList.length = 3 ∧ Base60.b N p ≤ 1 ∧
      ∀ q ∈ (N-p).primeFactors, 0.1165 < V04.size N q := by
  obtain ⟨hr,hb,hs⟩ := mem_filter.mp hp
  have hk := (Pair77.geometry hn hr).2.2.2.1
  refine ⟨?_,hb,fun _ hq => BG19.factor_floor hs hq⟩
  rcases hk with hk|hk
  · exact hk
  have h := BG09.score_rank (clean hn hr)
  rw [hk] at h
  norm_num at h
  linarith only [hs,h]

theorem split (hn : threshold ≤ N) :
    Pair77.charge N + returned N + unused N = left N + budget N := by
  have hs : Pair77.rows N ⊆ V20.survivors N := fun _ hp => (mem_inter.mp (clean hn hp)).1
  rw [left,keep,sum_filter,budget,← sum_sdiff hs,← unused,Pair77.charge,returned,
      ← sum_add_distrib,add_comm (unused N),← add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have he : p ∈ keep N ↔ Base60.b N p ≤ 1 ∧ 0 < score N p := by
    rw [keep,mem_filter,and_iff_right hp]
  simp only [refund,he]
  ring

theorem sector_lower (hn : threshold ≤ N) (hp : p ∈ sector N) :
    refund N p = -score N p ∧ 0 < refund N p := by
  obtain ⟨hr,hb,hk⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := light hn hr hb.le
  have h := BG09.score_rank (clean hn hr)
  rw [hk] at h
  norm_num at h
  have hh : p ∉ keep N := fun h' => h.not_ge (mem_filter.mp h').2.2.le
  rw [refund,ite_eq_right hh,h1,h2]
  constructor
  · ring
  · linarith only [h]

#print axioms split
#print axioms budget_upper
#print axioms sector_lower

theorem unused_nn (N : ℕ) : 0 ≤ unused N := sum_nonneg fun _ h => pay_nn (mem_sdiff.mp h).1
theorem returned_nn (hn : threshold ≤ N) : 0 ≤ returned N :=
  sum_nonneg fun _ h => refund_nn hn h

theorem sector_paid (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ sector N, Pair77.weight N p) + (∑ p ∈ sector N, -score N p) + unused N ≤
      0.442511371233614019 * H N + 6.12 * totalErr N := by
  have h : sector N ⊆ Pair77.rows N := filter_subset _ _
  rw [← sum_add_distrib]
  refine le_trans ?_ (budget_upper hn he)
  rw [budget, ← sum_sdiff (show Pair77.rows N ⊆ V20.survivors N from
    fun _ hp => (mem_inter.mp (clean hn hp)).1), add_comm]
  refine add_le_add le_rfl ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := payRow N) h
    fun _ hp _ => pay_nn (mem_inter.mp (clean hn hp)).1)
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hr,hb,_⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := light hn hr hb.le
  rw [h1,h2]
  exact le_of_eq (by ring)

/-- Recover the opposite sign on free rows discarded by clipping. -/
def negative (N : ℕ) := ∑ p ∈ Unified77.free N, max (-(score N p + Unified77.side N p)) 0
theorem negative_nn (N : ℕ) : 0 ≤ negative N := sum_nonneg fun _ _ => le_max_right _ _

section Signed
open Unified77
open private Article169.Unified77.row Article169.Unified77.high Article169.Unified77.good
  Article169.Unified77.rest Article169.Unified77.upper from Unified77
private theorem signed_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    term N p + 0.178 * (if p ∈ Band59.short N then (1:ℝ) else 0) +
      (if p ∈ free N then max (-(score N p + side N p)) 0 else 0) ≤
      0.178 * (if p ∈ Article169.Unified77.good N then (1:ℝ) else 0) +
      0.178 * (if p ∈ Article169.Unified77.high N then (1:ℝ) else 0) +
      0.178 * (if p ∈ Article169.Unified77.rest N then (1:ℝ) else 0) +
      (if p ∈ free N then max (score N p + side N p) 0 else 0) := by
  by_cases hf : p ∈ free N
  · have hz := (mem_filter.mp hf).2
    have hs : p ∉ Band59.short N := by
      intro ht
      have ha : countAt N p 0 = 1 := (mem_filter.mp (mem_filter.mp ht).1).2
      omega
    rw [ite_eq_right hs,ite_eq_left hf,ite_eq_left hf,Unified77.zero hz]
    have h : (score N p + side N p) + max (-(score N p + side N p)) 0 =
        max (score N p + side N p) 0 := by
      generalize score N p + side N p = x
      rcases le_total x 0 with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),add_neg_cancel]
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
    rw [mul_zero,add_zero,h]
    exact le_add_of_nonneg_left (by split_ifs <;> norm_num)
  · rw [ite_eq_right hf,add_zero]
    exact Article169.Unified77.row hn hp

theorem signed_book (hn : threshold ≤ N) :
    Unified77.total N + 0.178 * (Band59.short N).card + negative N ≤
      0.178 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ) + 2 * (H N / 10^150)) + expense N := by
  have hs : Band59.short N ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have h := sum_le_sum (fun _ hp ↦ signed_row hn hp)
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs] at h
  have hh := (Article169.Unified77.upper (N:=N) (Article169.Unified77.high N)).trans (Nat.cast_le.mpr (BG05.high_count N))
  have hg : (∑ p ∈ V20.survivors N, if p ∈ Article169.Unified77.good N then (1:ℝ) else 0) ≤ (D b170 N:ℝ) := Article169.Unified77.upper _
  have hr := (Article169.Unified77.upper (N:=N) (Article169.Unified77.rest N)).trans (BN09.exceptional_card hn)
  have hu : (∑ p ∈ V20.survivors N, if p ∈ free N then max (score N p + side N p) 0 else 0) ≤
      expense N := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2) (fun _ _ _ ↦ le_max_right _ _)
  have hf : free N ⊆ V20.survivors N := fun _ hp => (mem_inter.mp (Support77.clean hn hp)).1
  have hn' : (∑ p ∈ V20.survivors N, if p ∈ free N then max (-(score N p + side N p)) 0 else 0)
      = negative N := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hf,negative]
  unfold Unified77.total
  linarith only [h,hh,hg,hr,hu,hn']

end Signed

def pending (N : ℕ) := Pair77.rest N + (500/89) *
  (left N - Pair77.rebate N - returned N - unused N - negative N)

theorem count (hn : threshold ≤ N) (he : Even N) :
    2.78952908609 * H N + 5.963748024437799 * (H N / Real.log N) -
      82.568 * totalErr N - pending N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have h : 5.956252742707748 * H N + 5.963748024437799 * (H N / Real.log N) -
      40.493 * totalErr N - Surplus77.cost N + (500/89) * negative N -
      (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
    unfold Surplus77.cost
    linarith only [Surplus77.lower hn he,signed_book hn,A77N16.before hn he,
      R71A13.triples_with_log_finer hn he,Band55.total_nonneg N,hp,
      div_nonneg hp.le (Real.log_natCast_nonneg N)]
  unfold Surplus77.cost at h
  unfold pending
  linarith only [h,Pair77.strip hn he,Pair77.separate hn,Pair77.upper hn he,
    split hn,budget_upper hn he,hp,Band55.total_nonneg N]

#print axioms sector_paid
#print axioms support
#print axioms signed_book
#print axioms count

/-! Joint estimate. The two label singletons cancel exactly in the
signed total. Use the disjoint pair and triple error sets of A77N04. -/
section Joint
open Anchor57
open private Article169.A77N04.joint Article169.A77N04.tail_nn Article169.A77N04.coreFee from A77N04
open private Article169.A77N17.root_lower from A77N17
open private Article169.R70A16.code Article169.R70A16.loss from R70A16
open private Article169.Side75A17.tri12_local from Side75A17
open Next75A17 (tripleErr pureErr)
open private Article169.Next75A17.fee Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.pair01 Article169.Next75A17.pair02 Article169.Next75A17.price00
  Article169.Next75A17.pair11 Article169.Next75A17.pair12 Article169.Next75A17.pair22
  Article169.Next75A17.full Article169.Next75A17.tag Article169.Next75A17.digit from Next75A17
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
open private Article169.Shared76.triples from Shared76
local notation "f" => Article169.Next75A17.fee

private theorem early_pairs (N : ℕ) :
    (5340 * f N 0 + 5250 * f N 1 + 4800 * f N 4 + 5025 * f N 2 +
      5025 * f N 5 + 5025 * f N 8) / 30000 ≤ 0.178 * Article169.A77N04.coreFee N := by
  have hf (k : ℕ) : 0 ≤ Article169.Next75A17.fee N k := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h : (∑ k ∈ ({0,1,4,2,5,8} : Finset ℕ), f N k) ≤ Article169.A77N04.coreFee N := by
    unfold Article169.Next75A17.fee Article169.A77N04.coreFee
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
    intro t ht
    obtain ⟨ht,hk⟩ := mem_filter.mp ht
    rcases mem_union.mp ht with h|h
    · exact h
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp h
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hx).1
    have hl := (mem_Ico.mp hi).1
    change Article169.Next75A17.tag N {p,q} ∈ _ at hk
    rw [Article169.Next75A17.tag,sum_pair (mem_filter.mp hx).2,(mem_filter.mp hp).2,
      (mem_filter.mp hq).2] at hk
    simp [Article169.Next75A17.digit,show i ≠ 2 by omega,show ¬i < 2 by omega] at hk
    omega
  norm_num [sum_insert] at h
  linarith only [h,hf 1,hf 4,hf 2,hf 5,hf 8]

local notation "loss₀" => Article169.R70A16.loss
private theorem errors3 (N : ℕ) :
    0.175 * loss₀ N (fun k => k = 9) + 0.16 * loss₀ N (fun k => k = 8) +
    0.1675 * loss₀ N (fun k => 4 ≤ k ∧ k ≤ 6) +
    0.09125 * (loss₀ N (fun k => k = 1) + loss₀ N (fun k => k = 2) + loss₀ N (fun k => k = 3))
      ≤ 0.175 * tripleErr N := by
  simp only [Article169.R70A16.loss, tripleErr, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have hx : 0 ≤ BG17.err N t := abs_nonneg _
  generalize Article169.R70A16.code N t = k
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [hx]
  simp only [ite_eq_right (show ¬(4 ≤ k ∧ k ≤ 6) by omega),
    ite_eq_right (show k ≠ 9 by omega),ite_eq_right (show k ≠ 8 by omega),
    ite_eq_right (show k ≠ 1 by omega),ite_eq_right (show k ≠ 2 by omega),
    ite_eq_right (show k ≠ 3 by omega)]
  linarith only [hx]

theorem joint_lower (hn : threshold ≤ N) (he : Even N) :
    0.51803907951679 * H N + 0.51892906814127 * (H N / Real.log N) -
      0.68875 * totalErr N - 0.178 * Base58.triples N ≤ Unified77.total N - budget N := by
  rw [Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn,moments,B76N18.cube_eq]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  rw [BQ16.sidePairs_eq]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      Article169.Next75A17.fee N 0 ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) :=
    Article169.Next75A17.price00 hn he
  have ha := B76N04.anchors hn he
  have hg := B76N04.gap_base hn he
  unfold BE11.base at ha hg
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,ha,hg,ht,hm,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    early_pairs N,errors3 N, Article169.Next75A17.base_id N,
    Article169.Next75A17.pair01 hn he,Article169.Next75A17.pair02 hn he,
    Article169.Next75A17.pair11 hn he,Article169.Next75A17.pair12 hn he,
    Article169.Next75A17.pair22 hn he,Article169.Side75A17.side_explicit_local hn he,
    Article169.Side75A17.tri10_local hn he,Article169.Side75A17.tri20_local hn he,
    Article169.Side75A17.tri12_local hn he,Article169.Side75A17.tri21_local hn he,
    Article169.Side75A17.cube1_local hn he,BP12.pure hn he,
    Article169.A77N04.joint hn he,Article169.A77N04.tail_nn N,A77N04.gain_rows hn he,
    A77N04.marked hn he,Article169.A77N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]
end Joint

theorem joint_count (hn : threshold ≤ N) (he : Even N) :
    2.8519071570303 * H N + 3.5451070919612 * (H N / Real.log N) -
      44.077 * totalErr N - pending N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold pending
  linarith only [joint_lower hn he,signed_book hn,A77N16.before hn he,
    R71A13.triples_with_log_finer hn he,Band55.total_nonneg N,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N),Pair77.strip hn he,Pair77.separate hn,
    Pair77.upper hn he,split hn]

#print axioms joint_lower
#print axioms joint_count

/-- Exact rank-four loss. Overshoots above the Richert edge add to the
strict logarithmic shortfall of the complement. -/
theorem sector_exact (hn : threshold ≤ N) (hp : p ∈ sector N) :
    refund N p = 1 - V04.size N (N-p) +
      ∑ q ∈ (N-p).primeFactors, max 0 (V04.size N q - 0.2945) := by
  obtain ⟨hc,hs⟩ := BG19.clean_sizes (clean hn (mem_filter.mp hp).1)
  rw [(mem_filter.mp hp).2.2] at hc
  have h : cost N p = ∑ q ∈ (N-p).primeFactors,
      (0.2945 - V04.size N q + max 0 (V04.size N q - 0.2945)) := by
    refine sum_congr rfl fun q _ => ?_
    unfold pay y
    rcases le_total 0.2945 (V04.size N q) with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h),add_zero]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,hs] at h
  rw [(sector_lower hn hp).1,score,h]
  push_cast
  ring

theorem pair_cost {r q : ℕ} (hr : r ∈ (N-p).primeFactors)
    (hq : q ∈ (N-p).primeFactors) (hne : r ≠ q) :
    0.411 - V04.size N r - V04.size N q ≤ -score N p := by
  have hsub : ({r,q} : Finset ℕ) ⊆ (N-p).primeFactors :=
    insert_subset hr (singleton_subset_iff.mpr hq)
  have hh := sum_le_sum_of_subset_of_nonneg (f := pay N) hsub (fun _ _ _ => BG01.pay_nonneg _ _)
  rw [sum_pair hne] at hh
  have ha : 0.2945 - V04.size N r ≤ pay N r := le_max_right _ _
  have hb : 0.2945 - V04.size N q ≤ pay N q := le_max_right _ _
  unfold score cost
  linarith only [ha,hb,hh]

open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.Next75A18.limits from Next75A18
theorem side_prime (hn : threshold ≤ N) (hr : p ∈ Pair77.rows N) (hb : Base60.b N p = 1) :
    ∃ r ∈ (N-p).primeFactors, (Tables.level N r = 1 ∨ Tables.level N r = 2) ∧
      V04.size N r < 0.1345 ∧ (Tables.level N r = 1 → V04.size N r < 0.1195) := by
  have hv := (mem_inter.mp (clean hn hr)).1
  rw [BQ01.card hv] at hb
  obtain ⟨r,h⟩ := card_pos.mp (show 0 < (Base60.off N p).card by omega)
  obtain ⟨h,hd⟩ := mem_filter.mp h
  rw [Article169.BQ01.other_eq] at h
  have hh (i : ℕ) (hi : r ∈ J12a.band N i) : r ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(Prime55.facts hn (mem_filter.mp hi).1).1,hd,
      (zero_lt_one.trans (mem_filter.mp hv).2.1).ne'⟩
  rcases mem_union.mp h with h|h
  · have hu := (Article169.Next75A18.limits hn (by decide : 1 < 16) h).2
    norm_num [Range52.edge,Tables.edges,List.getD] at hu
    exact ⟨r,hh 1 h,Or.inl (mem_filter.mp h).2,by linarith only [hu],fun _ => by linarith only [hu]⟩
  · have hu := (Article169.Next75A18.limits hn (by decide : 2 < 16) h).2
    norm_num [Range52.edge,Tables.edges,List.getD] at hu
    have hi : Tables.level N r = 2 := (mem_filter.mp h).2
    exact ⟨r,hh 2 h,Or.inr hi,by linarith only [hu],fun h1 => by omega⟩

theorem sector_labels (hn : threshold ≤ N) (hp : p ∈ sector N) :
    ∃ r ∈ (N-p).primeFactors, V04.size N r < 0.1345 ∧
      ∀ q ∈ (N-p).primeFactors, q ≠ r →
        0.2765 - V04.size N q < refund N p ∧
        (Tables.level N r = 1 → 0.2915 - V04.size N q < refund N p) ∧
        (Tables.level N q ≤ 14 → 0.01375 < refund N p) := by
  obtain ⟨hr,hb,_⟩ := mem_filter.mp hp
  obtain ⟨r,hm,_,hl,hu⟩ := side_prime hn hr hb
  refine ⟨r,hm,hl,fun q hq hne => ?_⟩
  have hh := pair_cost hm hq hne.symm
  rw [(sector_lower hn hp).1]
  refine ⟨by linarith only [hh,hl],fun hi => by linarith only [hh,hu hi],fun hi => ?_⟩
  have h : V04.size N q < 0.26275 := by
    by_contra! h
    have hz : 15 ≤ Tables.level N q := (V18.le_level_iff (by decide) (by decide)).mpr (by
      norm_num [Tables.edges,List.getD]; unfold V04.size at h; linarith only [h])
    omega
  linarith only [hl,h,hh]

theorem keep_side (hn : threshold ≤ N) (hp : p ∈ keep N) (hb : Base60.b N p = 1) :
    ∃ r ∈ (N-p).primeFactors, 0.1165 < V04.size N r ∧ V04.size N r < 0.1345 ∧
      ∀ q ∈ (N-p).primeFactors, q ≠ r →
        0.2765 < V04.size N q ∧ 15 ≤ Tables.level N q ∧
        (Tables.level N r = 1 → 0.2915 < V04.size N q) := by
  obtain ⟨r,hm,_,hl,hu⟩ := side_prime hn (mem_filter.mp hp).1 hb
  refine ⟨r,hm,(support hn hp).2.2 r hm,hl,fun q hq hne => ?_⟩
  have hh := pair_cost hm hq hne.symm
  have hs := (mem_filter.mp hp).2.2
  have h : 0.2765 < V04.size N q := by linarith only [hh,hs,hl]
  refine ⟨h,?_,fun hi => by linarith only [hh,hs,hu hi]⟩
  apply (V18.le_level_iff (by decide) (by decide)).mpr
  norm_num [Tables.edges,List.getD]
  unfold V04.size at h
  linarith only [h]

#print axioms sector_exact
#print axioms sector_labels
#print axioms keep_side

/-- Finish the remaining single-side triples by their two endpoint
deficits. The anchor inclusion-exclusion is applied separately to each. -/
def marginal (N p : ℕ) : ℝ :=
  let z := countAt N p 0
  (0.003 * countAt N p 1 + 0.018 * countAt N p 2) * (1 - (z:ℝ) + z.choose 2)

theorem marginal_nn (hp : p ∈ V20.survivors N) : 0 ≤ marginal N p := by
  have hh := Clip76.cap hp
  have h := (Nat.cast_le (α := ℝ)).mpr (inclusion (countAt N p 0) (mem_range.mpr (by omega)))
  push_cast at h
  exact mul_nonneg (by positivity) (by linarith only [h])

theorem marginal_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, marginal N p) ≤
      0.028431552836505933 * H N + 0.189 * totalErr N := by
  have hm : (∑ p ∈ V20.survivors N, marginal N p) =
      0.003 * (J12a.bandCount N 1 - cross N 0 1 + Fine66.tri N 1 0) +
      0.018 * (J12a.bandCount N 2 - cross N 0 2 + Fine66.tri N 2 0) := by
    rw [Article169.A76N18.counts,Article169.A76N18.counts]
    simp only [cross,Fine66.tri,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by unfold marginal; ring
  rw [hm]
  linarith only [Article169.B76N18.band1 hn he,Article169.B76N18.band2 hn he,
    R66A08.pair01 hn he,R66A08.pair02 hn he,R70A16.tri10 hn he,R70A16.tri20 hn he]

def lastSide (N : ℕ) := (keep N).filter fun p => Base60.b N p = 1
def zeroRows (N : ℕ) := keep N \ lastSide N
def zeroCharge (N : ℕ) := ∑ p ∈ zeroRows N, score N p

theorem zero_support (hn : threshold ≤ N) (hp : p ∈ zeroRows N) :
    (N-p).primeFactorsList.length = 3 ∧ Base60.b N p = 0 ∧
      (∀ q ∈ (N-p).primeFactors, 0.1345 ≤ V04.size N q) ∧
      ∀ r ∈ (N-p).primeFactors, ∀ q ∈ (N-p).primeFactors, r ≠ q →
        0.411 < V04.size N r + V04.size N q := by
  obtain ⟨hk,hout⟩ := mem_sdiff.mp hp
  obtain ⟨hr,hb,_⟩ := support hn hk
  have hb0 : Base60.b N p = 0 := by
    have hh : Base60.b N p ≠ 1 := fun h => hout (mem_filter.mpr ⟨hk,h⟩)
    omega
  have hs := (mem_filter.mp hk).2.2
  refine ⟨hr,hb0,?_,fun r hr q hq hne => by linarith only [hs,pair_cost hr hq hne]⟩
  intro q hq
  have h := (mem_filter.mp hk).1
  have hv := (mem_inter.mp (clean hn h)).1
  have hz := (mem_filter.mp (mem_filter.mp h).1).2
  rw [Article169.BQ16.side_eq hv] at hb0
  have hl : 3 ≤ Tables.level N q := by
    by_contra! hh
    have hm : q ∈ (J12a.band N (Tables.level N q)).filter fun q => q ∣ N-p := by
      obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨(F09.level_iff_late hn (mem_filter.mp hv).2 hq).mp (by omega),
          F11.not_dvd_of_hit (mem_filter.mp hv).1 pr hd⟩,rfl⟩,hd⟩
    have hnz : 0 < countAt N p (Tables.level N q) := card_pos.mpr ⟨q,hm⟩
    interval_cases Tables.level N q <;> omega
  have he := (V18.le_level_iff (by decide : 1 ≤ 3) (by decide)).mp hl
  norm_num [Tables.edges,List.getD] at he
  unfold V04.size
  linarith only [he]

theorem last_price (hn : threshold ≤ N) (hp : p ∈ lastSide N) :
    score N p ≤ marginal N p := by
  obtain ⟨hk,hb⟩ := mem_filter.mp hp
  have hr := (mem_filter.mp hk).1
  have hz := (mem_filter.mp (mem_filter.mp hr).1).2
  have hf := (mem_filter.mp hr).1
  have hh := (Support77.price hn hf).1
  rw [Article169.BQ16.side_eq (mem_inter.mp (clean hn hr)).1] at hb
  have h : (countAt N p 1:ℝ) + countAt N p 2 = 1 := by exact_mod_cast hb
  unfold Unified77.side at hh
  simp only [marginal,hz,Nat.choose,Nat.cast_zero]
  linarith only [hh,h]

def saved (N : ℕ) := (∑ p ∈ V20.survivors N \ lastSide N, marginal N p) +
   ∑ p ∈ lastSide N, (marginal N p - score N p)

theorem saved_nn (hn : threshold ≤ N) : 0 ≤ saved N :=
  add_nonneg (sum_nonneg fun _ h => marginal_nn (mem_sdiff.mp h).1)
    (sum_nonneg fun _ h => sub_nonneg.mpr (last_price hn h))

theorem finish_side (hn : threshold ≤ N) (he : Even N) :
    left N + saved N ≤ zeroCharge N + 0.028431552836505933 * H N + 0.189 * totalErr N := by
  have hs : lastSide N ⊆ keep N := filter_subset _ _
  have hv : lastSide N ⊆ V20.survivors N :=
    fun _ h => (mem_inter.mp (clean hn (mem_filter.mp (hs h)).1)).1
  rw [left,saved,sum_sdiff_eq_sub hv,sum_sub_distrib,zeroCharge,zeroRows,sum_sdiff_eq_sub hs]
  linarith only [marginal_upper hn he]

def finalCost (N : ℕ) := Pair77.rest N + (500/89) *
  (zeroCharge N - Pair77.rebate N - returned N - unused N - negative N - saved N)

theorem zero_count (hn : threshold ≤ N) (he : Even N) :
    2.6921793321061 * H N + 3.5451070919612 * (H N / Real.log N) -
      45.139 * totalErr N - finalCost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := joint_count hn he
  unfold pending at h
  unfold finalCost
  linarith only [h,finish_side hn he,P13.hpos (above hn),Band55.total_nonneg N]

#print axioms zero_support
#print axioms saved_nn
#print axioms finish_side
#print axioms zero_count

/-- Direct plug-in without any short-sieve or off-diagonal term. -/
theorem charge_bound (hn : threshold ≤ N) (he : Even N) :
    Pair77.charge N + returned N + unused N + saved N ≤
      zeroCharge N + 0.470942924070119952 * H N + 6.309 * totalErr N := by
  linarith only [split hn,budget_upper hn he,finish_side hn he]

theorem sector_numeric (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ sector N, Pair77.weight N p) +
      0.01375 * (((sector N).filter fun p =>
        ∃ q ∈ (N-p).primeFactors, 3 ≤ Tables.level N q ∧ Tables.level N q ≤ 14).card:ℝ) +
      unused N ≤ 0.442511371233614019 * H N + 6.12 * totalErr N := by
  let hits := (sector N).filter fun p =>
    ∃ q ∈ (N-p).primeFactors, 3 ≤ Tables.level N q ∧ Tables.level N q ≤ 14
  have hs : hits ⊆ sector N := filter_subset _ _
  have h : 0.01375 * (hits.card:ℝ) ≤ ∑ p ∈ sector N, -score N p := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun p hp _ => ?_)
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨hr,q,hq,hl,hu⟩ := mem_filter.mp hp
      obtain ⟨r,hm,ht,hd⟩ := sector_labels hn hr
      have hne : q ≠ r := by
        intro heq
        rw [heq] at hl
        have he := (V18.le_level_iff (by decide : 1 ≤ 3) (by decide)).mp hl
        norm_num [Tables.edges,List.getD] at he
        unfold V04.size at ht
        linarith only [ht,he]
      rw [← (sector_lower hn hr).1]
      exact ((hd q hq hne).2.2 hu).le
    · rw [← (sector_lower hn hp).1]
      exact (sector_lower hn hp).2.le
  exact le_trans (add_le_add (add_le_add le_rfl h) le_rfl) (sector_paid hn he)

/-- With every optional credit omitted, only zero-side triples are needed. -/
theorem reduced_count (hn : threshold ≤ N) (he : Even N) :
    2.6921793321061 * H N + 3.5451070919612 * (H N / Real.log N) -
      45.139 * totalErr N - Pair77.rest N - (500/89) * zeroCharge N -
      (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := zero_count hn he
  unfold finalCost at h
  linarith only [h,Pair77.rebate_nonneg N,returned_nn hn,unused_nn N,negative_nn N,saved_nn hn]

#print axioms charge_bound
#print axioms sector_numeric
#print axioms reduced_count
end Article169.A78N07
