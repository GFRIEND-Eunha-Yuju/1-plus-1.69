import Nero74
import R71A15

/-! A singleton cannot contribute to the original outside sum.
Keep its side incidences on the two disjoint supports of the rank and panel estimates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Side75A15
open Finset Anchor57 Base59 Charge55 R71A15
open Base60 (b hitsOne missed)
open private Article169.R71A15.low_point from R71A15
open private Article169.Recovery67.active_extra from Recovery67
open private Article169.Refund74.incidence Article169.Refund74.per_prime from Refund74
open private Article169.R66A12.row from R66A12
open private Article169.R66A13.hits from R66A13
variable {N p : ℕ}

theorem lowSpill_zero (N : ℕ) : lowSpill N = 0 := by
  refine sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hk : (start N p).card ≠ 1 := fun h ↦ hs (mem_filter.mpr ⟨hc,h⟩)
  have hn : p ∉ BQ19.positive N := fun h ↦ hs (mem_filter.mp h).1
  simp [lowBonus,hk,hn]

private theorem pos (hp : p ∈ R66A13.both N) : p ∈ BQ19.positive N :=
  (mem_union.mp hp).elim R64A06.active_positive R64A06.active_positive

private theorem sub (N : ℕ) : R66A13.both N ⊆ single N :=
  fun _ hp ↦ (mem_filter.mp (pos hp)).1

private theorem clean (N : ℕ) : single N ⊆ Base57.clean N := filter_subset _ _

private theorem on_single (hn : threshold ≤ N) (hp : p ∈ single N) :
    (if p ∈ BQ19.positive N then (1:ℝ) else 0) - 1 + 0.56537 * b N p ≤
      Recovery67.extra N p := by
  have h := Article169.R71A15.low_point hn (clean N hp)
  rw [lowBonus,(mem_filter.mp hp).2,ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_left rfl] at h
  exact (le_max_right _ _).trans h

theorem short_no_side (hn : threshold ≤ N) (hp : p ∈ Band59.short N) :
    b N p = 0 ∧ Recovery67.extra N p = 0 := by
  obtain ⟨r,q,_,_,_,hs,_,_,_,hw⟩ := Band59.structure_short hn hp
  have h1 := (mem_filter.mp hp).1
  have hpos : p ∈ BQ19.positive N :=
    mem_filter.mpr ⟨h1,lt_of_lt_of_le (by norm_num) (Band59.price hn hp).1⟩
  have he : Recovery67.extra N p = 0 := by
    rw [Recovery67.extra,R66A11.slack,ite_eq_left hpos,
      R66A11.singleton hn (mem_inter.mp (clean N h1)).1 hs,← hw,
      div_self (mem_filter.mp hpos).2.ne',(mem_filter.mp h1).2]
    norm_num [Nat.choose]
  have hl := on_single hn h1
  rw [ite_eq_left hpos,he] at hl
  have hz : (b N p : ℝ) = 0 := by linarith only [hl,Nat.cast_nonneg (α:=ℝ) (b N p)]
  exact ⟨by exact_mod_cast hz,he⟩

def activeHits (N : ℕ) := ∑ p ∈ R66A13.both N, (b N p : ℝ)
def unusedHits (N : ℕ) := ∑ p ∈ single N \ R66A13.both N, (b N p : ℝ)
def collisions (N : ℕ) := (single N).filter fun p ↦ 2 ≤ b N p

theorem split_hits (N : ℕ) : unusedHits N + activeHits N = hitsOne N :=
  sum_sdiff (sub N)

theorem rank_refund (hn : threshold ≤ N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + 0.56537 * activeHits N ≤
      ((R66A13.both N).card:ℝ) := by
  have h := sum_le_sum (s := R66A13.both N) fun p hp ↦
    (show 0.56537 * (b N p : ℝ) ≤ Recovery67.extra N p by
      simpa only [ite_eq_left (pos hp),sub_self,zero_add] using on_single hn (sub N hp))
  rw [← mul_sum,← activeHits,R66A13.split_both,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn] at h
  have hc := R66A13.split_both N (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  linarith only [h,hc]

theorem positive_at_most_one (hn : threshold ≤ N) (hp : p ∈ BQ19.positive N) :
    b N p ≤ 1 := by
  have hs := (mem_filter.mp hp).1
  have hk := (mem_filter.mp hs).2
  obtain ⟨r,hr⟩ := card_eq_one.mp hk
  have hu := (BM19.start_size (show r ∈ start N p by simp [hr])).1
  unfold Sift.ordinary at hu
  have hd : 0 < 0.178 + V04.size N r := by linarith only [hu]
  have ht := div_pos (mem_filter.mp hp).2 hd
  have h := on_single hn hs
  rw [Recovery67.extra,R66A11.slack,R66A11.singleton hn (mem_inter.mp (clean N hs)).1 hr,
    ite_eq_left hp,hk] at h
  norm_num [Nat.choose] at h
  by_contra! hb
  have hb' : (2:ℝ) ≤ b N p := by exact_mod_cast hb
  linarith only [h,ht,hb']

/-- The positive marked singletons are exactly the active singletons with one side hit. -/
theorem exact_support (hn : threshold ≤ N) :
    (BQ19.positive N).filter (fun p ↦ 0 < b N p) =
      (R66A13.both N).filter (fun p ↦ b N p = 1) := by
  ext p
  constructor
  · intro hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    have hs := (mem_filter.mp ha).1
    have hj : 3 ≤ (N-p).primeFactorsList.length := by
      by_contra! ht
      exact hb.ne' (short_no_side hn (mem_filter.mpr ⟨hs,ht⟩)).1
    have ho : p ∈ Single58.once N := by
      rw [BP13.once_eq]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,hj⟩,(mem_filter.mp ha).2⟩
    refine mem_filter.mpr ⟨?_,le_antisymm (positive_at_most_one hn ha) hb⟩
    rcases Single58.ranks hn ho with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ho,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ho,h⟩)
  · intro hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨pos ha,by omega⟩

/-- Two side hits force nonpositivity. Their deficit lies in spill but outside
the old outside term and both active ranks. -/
theorem collision_refund (hn : threshold ≤ N) :
    R70A15.outside N + 0.13074 * ((collisions N).card:ℝ) ≤ Finish67.spill N := by
  have hs : collisions N ⊆ single N \ R66A13.both N := by
    intro p hp
    obtain ⟨h,hb⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨h,fun ha ↦ (not_le.mpr hb) (positive_at_most_one hn (pos ha))⟩
  have hc : 0.13074 * ((collisions N).card:ℝ) ≤ ∑ p ∈ collisions N, Recovery67.extra N p := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨h,hb⟩ := mem_filter.mp hp
    have hb' : (2:ℝ) ≤ b N p := by exact_mod_cast hb
    have hu := on_single hn h
    split at hu <;> linarith only [hu,hb']
  have he : Finish67.spill N = R70A15.outside N +
      ∑ p ∈ single N \ R66A13.both N, Recovery67.extra N p := by
    rw [Finish67.spill,R70A15.outside,← R66A13.both,
      sum_sdiff_eq_sub ((sub N).trans (clean N)),sum_sdiff_eq_sub (clean N),
      sum_sdiff_eq_sub (sub N)]
    ring
  rw [he]
  exact add_le_add le_rfl (hc.trans (sum_le_sum_of_subset_of_nonneg hs
    fun _ hp _ ↦ Recovery67.nonnegative hn (clean N (mem_sdiff.mp hp).1)))

theorem unused_refund (N : ℕ) :
    (589/7641:ℝ) * missed N + (589/1698:ℝ) * unusedHits N ≤ Panel74.unused N := by
  let s := single N \ R66A13.both N
  have hs : s ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (clean N (mem_sdiff.mp hp).1)).1
  let f (p : ℕ) := if p ∈ R66A13.both N then (0:ℝ) else
    Article169.R66A12.row N p (R70A04.price N)
  have h := sum_le_sum (s := V20.survivors N) (fun p hp ↦
    (show (589/7641:ℝ) * (((start N p).card.choose 2 : ℝ) * b N p) +
        (589/1698:ℝ) * (if p ∈ s then (b N p:ℝ) else 0) ≤ f p by
      by_cases h : p ∈ s
      · obtain ⟨ha,hb⟩ := mem_sdiff.mp h
        have hi := Article169.Refund74.incidence hp
        unfold f
        rw [ite_eq_right hb,ite_eq_left h,(mem_filter.mp ha).2]
        rw [(mem_filter.mp ha).2] at hi
        simpa [Nat.choose] using hi
      · rw [ite_eq_right h,mul_zero,add_zero]
        exact Article169.Refund74.per_prime hp))
  have hsub : (V20.survivors N).filter (fun p ↦ p ∈ s) = s := by
    ext p
    exact mem_filter.trans ⟨fun h ↦ h.2,fun h ↦ ⟨hs h,h⟩⟩
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,hsub] at h
  have ht : V20.survivors N \ R66A13.both N =
      (V20.survivors N).filter (fun p ↦ p ∉ R66A13.both N) := by ext; simp
  rw [Panel74.unused,ht,sum_filter]
  simp only [ite_not]
  exact h

theorem debit_bounds (hn : threshold ≤ N) (he : Even N) :
    Rank70.debit N + 0.13074 * ((collisions N).card:ℝ) + 0.56537 * activeHits N ≤
      ((R66A13.both N).card:ℝ) ∧
    Rank70.debit N + 0.13074 * ((collisions N).card:ℝ) + (589/1698) * unusedHits N ≤
      Reduction74.cost N + 0.005440019503287 * H N + (41/566 + 589/2547) * totalErr N := by
  unfold Rank70.debit Finish67.charge Reduction74.cost
  have hs : 0 ≤ Panel74.surplus N := sum_nonneg fun _ hp ↦ (R70A04.surplus_pos hp).le
  constructor
  · linarith only [collision_refund hn,rank_refund hn]
  · linarith only [collision_refund hn,unused_refund N,R71A12.mixed_lower hn he,
      Panel74.priced hn he,hs,P13.hpos (above hn)]

/-- The collision gain and the unused panel gain occur in two separate accounts. -/
theorem panel_floor (hn : threshold ≤ N) (he : Even N) :
    0.618583939465748 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * unusedHits N <
      ((Band59.short N).card:ℝ) := by
  linarith only [Sieve74.rank_floor hn he,(debit_bounds hn he).2]

theorem joint_floor (hn : threshold ≤ N) (he : Even N) :
    0.695738 * H N + 0.62664536575309 * (H N / Real.log N) -
      36.86 * totalErr N + 0.13074 * ((collisions N).card:ℝ) +
      0.2148406 * BQ14.correction N - 0.38 * ((R66A13.both N).card:ℝ) -
      0.62 * Reduction74.cost N < ((Band59.short N).card:ℝ) := by
  have hu : 0 ≤ unusedHits N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have he0 : 0 ≤ totalErr N := by unfold totalErr; positivity
  obtain ⟨ha,hb⟩ := debit_bounds hn he
  linarith only [ha,hb,hu,he0,Sieve74.rank_floor hn he,split_hits N,
    Article169.R66A13.hits hn he,P13.hpos (above hn)]

def positiveMarked (N : ℕ) := (BQ19.positive N).filter fun p ↦ 0 < b N p

theorem active_count (hn : threshold ≤ N) :
    activeHits N = ((positiveMarked N).card:ℝ) := by
  rw [positiveMarked,exact_support hn,← sum_boole]
  refine sum_congr rfl fun p hp ↦ ?_
  have hu := positive_at_most_one hn (pos hp)
  by_cases h : b N p = 1
  · simp [h]
  · simp [show b N p = 0 by omega]

/-- Every marked singleton with nonpositive boost saves a whole incidence.
A single witness strictly improves the old panel floor. -/
theorem strict_panel (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ single N) (hb : 0 < b N p) (hx : BM19.boosted N p ≤ 0) :
    0.618583939465748 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N +
      589/1698 < ((Band59.short N).card:ℝ) := by
  have hs : p ∈ single N \ R66A13.both N :=
    mem_sdiff.mpr ⟨hp,fun h ↦ hx.not_gt (mem_filter.mp (pos h)).2⟩
  have h1 : (1:ℝ) ≤ b N p := by exact_mod_cast hb
  have h2 : (b N p:ℝ) ≤ unusedHits N :=
    single_le_sum (f := fun q ↦ (b N q:ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hs
  linarith only [h1,h2,panel_floor hn he,Nat.cast_nonneg (α:=ℝ) (collisions N).card]

open Filter

/-- The split is exhaustive. Either the active cardinality pays for a
positive marked subset or the panel has an extra refund of comparable size. -/
theorem eventual_refund : ∀ᶠ N : ℕ in atTop, Even N →
    0.07508 * H N < 0.56537 * ((positiveMarked N).card:ℝ) ∨
    0.07508 * H N < (589/1698) * unusedHits N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  rw [← active_count hn]
  by_contra! h
  linarith only [h.1,h.2,split_hits N,Article169.R66A13.hits hn he,
    Band55.small_error hn hb,BQ14.correction_nonneg N,P13.hpos (above hn)]

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    0.695737999999999 * H N + 0.13074 * ((collisions N).card:ℝ) -
      0.38 * ((R66A13.both N).card:ℝ) - 0.62 * Reduction74.cost N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  linarith only [joint_floor hn he,hp,hq,Band55.small_error hn hb,BQ14.correction_nonneg N]

#print axioms lowSpill_zero
#print axioms short_no_side
#print axioms exact_support
#print axioms collision_refund
#print axioms unused_refund
#print axioms panel_floor
#print axioms joint_floor
#print axioms strict_panel
#print axioms eventual_refund
#print axioms eventual_count
end Article169.Side75A15
