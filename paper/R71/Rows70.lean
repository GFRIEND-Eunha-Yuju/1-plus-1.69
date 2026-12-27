import Reserve70
import Rows68
import R70A05
import R70A06
import R70A07

/-! Partition the error budget by the labels recovered from each modulus.
The three prices can be used simultaneously, with just the largest weight
on the shared error sum. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 11000
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.Rows70
open Finset Filter Real Sift Tables Book52 Charge55 R64A15 Rows68
open private Article169.R70A05.beta_round from R70A05
variable {N : ℕ}

theorem slices (hn : threshold ≤ N) :
    R70A07.cost04 N + R66A05.cost N + R70A05.cost N ≤ totalErr N := by
  have h1 : Disjoint (R70A07.slice04 N) (R66A05.slice24 N) := by
    refine disjoint_left.mpr fun m hm h ↦ ?_
    exact (by decide : [0,4] ≠ ([2,4] : List ℕ))
      ((mem_filter.mp hm).2.symm.trans (R66A05.recover hn h))
  have h2 : Disjoint (R70A07.slice04 N) (R70A05.slice46 N) := by
    refine disjoint_left.mpr fun m hm h ↦ ?_
    exact (by decide : [0,4] ≠ ([4,6] : List ℕ))
      ((mem_filter.mp hm).2.symm.trans (mem_filter.mp h).2)
  have h3 := disjoint_union_left.mpr ⟨h2,R70A05.disjoint24 hn⟩
  rw [R70A07.cost04,R66A05.cost,R70A05.cost,← sum_union h1,← sum_union h3]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
    (fun _ _ _ ↦ abs_nonneg _)

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.11933475260758 * (H N + 0.99999999999 * (H N / log N)) -
        1.000000000001 * R70A07.cost04 N ≤ obs N a ∧
    0.0596166679431 * (H N + 0.99999999999 * (H N / log N)) -
        1.000000000001 * R66A05.cost N ≤ obs N b ∧
    0.0063447166581 * H N - 1.000000000001 * R70A05.cost N ≤ obs N c := by
  refine ⟨le_trans (sub_le_sub le_rfl ?_) (R70A07.full_lower hn he),
    le_trans (sub_le_sub le_rfl ?_) (R70A06.local_lower hn he),
    le_trans (sub_le_sub le_rfl ?_) (R70A05.explicit_local hn he)⟩ <;>
    exact mul_le_mul_of_nonneg_right Article169.R70A05.beta_round (sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem reserved (hn : threshold ≤ N) (he : Even N) :
    0.237295752367260441410 * H N + 0.21215630869160560830 * (H N/log N) -
      3.962264200004 * totalErr N ≤ Tail70.reserve N := by
  rw [Tail70.reserve]
  obtain ⟨hx,hy,hz⟩ := joint hn he
  unfold a at hx
  unfold b at hy
  unfold c at hz
  have ha : 0 ≤ R70A07.cost04 N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hb : 0 ≤ R66A05.cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hc : 0 ≤ R70A05.cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hx,hy,hz,ha,hb,hc,slices hn,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem actual (hn : threshold ≤ N) (he : Even N) (six : Bool) :
    Rows64.deficit N six ≤ remainder N six + 0.674526772456 * H N -
      1.44517069903 * (H N/log N) + 8.603773500009 * totalErr N := by
  rw [accounting, gap,show basic a = 10169978613197900 by decide,
    show basic b = 6286776744654700 by decide,show basic c = 4672160954549900 by decide,Budget.den]
  push_cast
  obtain ⟨hx,hy,hz⟩ := joint hn he
  have ha : 0 ≤ R70A07.cost04 N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hb : 0 ≤ R66A05.cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hc : 0 ≤ R70A05.cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [hx,hy,hz,ha,hb,hc,slices hn,hp,div_nonneg hp.le (log_natCast_nonneg N)]

end Article169.Rows70
