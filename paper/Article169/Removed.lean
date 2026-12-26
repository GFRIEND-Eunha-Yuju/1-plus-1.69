import Article169.Counts
import Article169.R57
import Article169.R58
import Article169.R59
import Article169.R60

/-! Delete the high-sector points before estimating the signed sum.
The same set is used in the count and in the angular deduction. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
open scoped Classical
namespace Article169.Removed
open Finset Real Sift Joint
variable {N : ℕ}

theorem finite (hn : threshold ≤ N) :
    Cut.remainder N / 18 - Five.total N / 18 - H N/10^99 < (D b170 N:ℝ) := by
  have h := (abs_le.mp (joint_error hn)).1
  rw [on_pool, R57.pool_split hn] at h
  linarith only [h, signed_to_count N (Tables.W N) (Tables.cap N), Sector.reduction hn,
    R56.highB_le hn, Five.total_bound hn,P13.hpos (above hn)]

theorem from_score (hn : threshold ≤ N) (he : Even N) {er eb : ℝ}
    (hr : (R-18*er)*H N ≤ Net.score N) (hb : Pricing.Upper N eb) :
    R58.RemainderPooled N (er + eb + 1/10^99) := by
  have h : ((Cut.dead N).card:ℝ) ≤ Sector.highB N := Nat.cast_le.mpr (R56.dead_card_le N)
  unfold R58.RemainderPooled
  linarith only [hr,h,R58.highB_le hn hb,(abs_le.mp (R59.accuracy hn he)).1,
    P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) {er ea : ℝ}
    (hr : R58.RemainderPooled N er)
    (ha : Five.total N ≤ (P+A+18*ea)*H N)
    (hf : er+ea+1/10^99 ≤ 1/25000) :
    (3439258746544:ℝ)/10^18 * H N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold R58.RemainderPooled at hr
  linarith only [finite hn,hr,ha,mul_le_mul_of_nonneg_right hf hp.le,
    mul_lt_mul_of_pos_right R60.adjusted_margin.1 hp]

theorem remainder_bound (hn : threshold ≤ N) (he : Even N) :
    -76165 * H N ≤ Cut.remainder N := by
  have h : Cut.remainder N + 18 * ((Cut.dead N).card:ℝ) =
      (∑ p ∈ Sift.pool N, Tables.W N (N-p)) := (R57.pool_split hn).symm
  have sub : Cut.dead N ⊆ V20.survivors N := by
    intro p hp
    obtain ⟨hu,hh⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hu,Q13.high_rough N _ (tower_facts.2.1.trans hn) hh⟩
  have hu := Counts.survivors hn he
  have hm : (∑ p ∈ V20.survivors N, Tables.W N (N-p)) =
      (∑ p ∈ Sift.pool N, Tables.W N (N-p)) := by
    refine sum_subset (filter_subset _ _) ?_
    intro p hp hout
    have hnot : ¬ Tables.rough N (N-p) := fun hr => hout (mem_filter.mpr ⟨hp,hr⟩)
    simp [Tables.W,hnot]
  have hs : Cut.remainder N =
      ∑ p ∈ V20.survivors N \ Cut.dead N, Tables.W N (N-p) := by
    rw [sum_sdiff_eq_sub sub,hm,← h]
    have hg : (∑ p ∈ Cut.dead N, Tables.W N (N-p)) = 18 * ((Cut.dead N).card:ℝ) := by
      calc
        _ = ∑ _p ∈ Cut.dead N, (18:ℝ) := by
          refine sum_congr rfl fun p hp => ?_
          exact Q13.full N (N-p) (tower_facts.2.1.trans hn) (mem_filter.mp hp).2
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [hg,add_sub_cancel_right]
  rw [hs]
  have hlo : (∑ _p ∈ V20.survivors N \ Cut.dead N, (-448.0270755:ℝ)) ≤
      ∑ p ∈ V20.survivors N \ Cut.dead N, Tables.W N (N-p) := by
    refine sum_le_sum fun p hp => ?_
    have hm' := (mem_sdiff.mp hp).1
    rw [Tables.W,ite_eq_left (mem_filter.mp hm').2]
    exact M67.combined_lower hm'
  rw [sum_const,nsmul_eq_mul] at hlo
  have hs' : ((V20.survivors N \ Cut.dead N).card:ℝ) ≤ (V20.survivors N).card :=
    Nat.cast_le.mpr (card_le_card sdiff_subset)
  linarith only [hlo,hu,hs',P13.hpos (above hn)]

end Article169.Removed
