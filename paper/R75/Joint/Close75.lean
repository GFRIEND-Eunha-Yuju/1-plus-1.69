import Count75
import Next75A05
import Next75A15
import Next75A19

/-! Isolate the intermediate panel and state the remaining inequalities
at the paper's threshold. No bound on a residual sum is assumed in the
eventual obstructions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Close75
open Finset Filter Sift Charge55 Count75
variable {N : ℕ}

def middle (N : ℕ) : ℝ :=
  R66A12.bill N (R70A04.price N) - Rank75.credit N - Next75A01.missed N 0.1345 +
    ∑ x ∈ R70A01.panel N with ¬ V04.size N x.2 < 0.15175 ∧ R70A01.level N x < 0.55249,
      Panel74.residue N x * BP03.orderedActual N x

theorem remove_edges (hn : threshold ≤ N) (he : Even N) :
    Count75.cost N ≤ middle N + 0.042147435687 * H N +
      (104/283 + 505/1132) * totalErr N := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter, filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hx : Next75A18.tailFrom N 0.15175 ≤
      (∑ x ∈ R70A01.panel N with ¬ V04.size N x.2 < 0.15175 ∧ R70A01.level N x < 0.55249,
        Panel74.residue N x * BP03.orderedActual N x) + Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom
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
  unfold Count75.cost Reduction74.cost middle
  linarith only [h,hx,Next75A01.joint_saved hn he,Next75A18.tail_upper hn he,Next75A05.high_corner hn he]

theorem mid_count (hn : threshold ≤ N) (he : Even N) :
    0.5862955021873807 * H N + 0.628453822193705 * (H N / Real.log N) -
      (32426499581/1195675000 + 9 + 104/283 + 505/1132) * totalErr N -
      middle N < (D b170 N:ℝ) := by
  have h := remove_edges hn he
  unfold Count75.cost at h
  linarith only [h,Rank75.floor_count hn he]

/-- The actual 0011 count is retained here. Its separate upper bound
does not imply a positive right hand side for this saving. -/
theorem isolated (hn : threshold ≤ N) (he : Even N) :
    0.002009511266546 * H N - 3 * totalErr N - 2 * Next75A15.quad N <
      Next75A15.singlePairs N := by
  linarith only [Next75A19.mixed_lower hn he,Next75A15.isolate hn,P13.hpos (above hn)]

/-- Sufficient estimates on sums, with an explicit error term in every branch. -/
def Remaining (N : ℕ) : Prop :=
  Count75.cost N + (32426499581/1195675000 + 9) * totalErr N ≤
    0.6284394986163807 * H N + 0.628453822193705 * (H N / Real.log N) ∨
  middle N + (32426499581/1195675000 + 9 + 104/283 + 505/1132) * totalErr N ≤
    0.5862920629293807 * H N + 0.628453822193705 * (H N / Real.log N) ∨
  Rank70.debit N + (49144/1415) * totalErr N ≤
    0.6258289849466001 * H N + 0.628453822193705 * (H N / Real.log N) ∨
  Sharp54.bill N + 142.535878900000351520237 * totalErr N ≤
    65.04541588541912064896 * H N + Pool75.correction N ∨
  Count75.low N + (142.535878900000351520237 + 903.698112) * totalErr N ≤
    41.21259468054290195540 * H N + Pool75.correction N ∨
  3 * (Sharp54.bill N + 31.982212400001351520237 * totalErr N - Count75.gain N) +
    35.7946184 * (Count75.cost N + (32426499581/1195675000) * totalErr N) ≤
    3 * (65.788531854259731422 * (H N + 0.999999999999 * (H N / Real.log N))) +
    35.7946184 * (0.6059433661382107 * H N + 0.605954250457760 * (H N / Real.log N)) -
    89.7946184 * ((3439258:ℝ)/10^12 * H N)

theorem point (hn : threshold ≤ N) (he : Even N) (hr : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases hr with h|h|h|h|h|h
  · unfold Count75.cost at h
    linarith only [h,Rank75.floor_count hn he]
  · linarith only [h,mid_count hn he]
  · linarith only [h,Rank75.rank_bound hn he]
  · linarith only [h,Pool75.explicit_count hn he]
  · linarith only [h,Count75.low_count hn he]
  · linarith only [h,Count75.joint hn he]

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := point hn he h
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩

theorem obstruction : ∀ᶠ N : ℕ in atTop, Even N →
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
    0.6284394986163806 * H N < Count75.cost N ∧
    0.5862920629293806 * H N < middle N ∧
    0.6258289849466000 * H N < Rank70.debit N ∧
    65.04541588541912064895 * H N < Sharp54.bill N ∧
    41.21259468054290195539 * H N < Count75.low N ∧
    (3 * 65.788531854259731421 + 35.7946184 * 0.6059433661382107 -
      89.7946184 * (3439258/10^12)) * H N <
      3 * Sharp54.bill N + 35.7946184 * Count75.cost N := by
  filter_upwards [Count75.eventual,Ux17.bv_l1,eventually_ge_atTop threshold] with N h hb hn he hd
  change totalErr N ≤ H N / 10^149 at hb
  obtain ⟨h1,_,h2,h3,h4,h5⟩ := h he
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [hd,h1]
  · linarith only [hd,hb,hp,hq,mid_count hn he]
  · linarith only [hd,h2]
  · linarith only [hd,h3]
  · linarith only [hd,h4]
  · linarith only [hd,h5]

#print axioms mid_count
#print axioms isolated
#print axioms printed
#print axioms public_point
#print axioms obstruction
end Article169.Close75
