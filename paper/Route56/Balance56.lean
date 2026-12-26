import Route56.Corners56
import Route56.E14
import Route56.E16
import Route56.F09
import Route56.F17
import Route56.F18

/-! Actual prices on the joint upper and lower estimates. Keep the residual
inequality explicit, both for the named threshold and for eventual targets. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.Balance56
open Finset Sift Tables Filter
variable {N : ℕ}

theorem graded_point {p : ℕ} (hp : p ∈ V20.survivors N) :
    Graded56.value (V20.low N (N-p)) ≤ Tables.units (V20.low N (N-p)) := by
  obtain ⟨hp',hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hp').1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  let s := V20.low N (N-p)
  have hi : ∀ i ∈ s, i < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  by_cases h : s.length ≤ 8
  · exact Graded56.short s h hi
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  exact BF18.long s hs (by omega) hi (BD16.low_cost hm hr) BF17.nine

/-- Independent comparison without a switch credit. -/
theorem graded_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    48.49431078 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le (b := 18 * ((V20.survivors N).card : ℝ) - Duo55.singles N -
    Graded56.weighted N) ?_ ?_
  · linarith only [Integrated56.ordinary_count hn he hb,BE15.singles hn he hb,
      BF15.bound_strong hn he hb,P13.hpos (above hn)]
  rw [BF09.trans hn,BD04.singles_eq hn,Joint.on_pool]
  have heq : (∑ p ∈ V20.survivors N, W N (N-p)) = ∑ p ∈ pool N, W N (N-p) :=
    sum_filter_of_ne fun p _ hp => by_contra fun hr => hp (by simp [W,hr])
  have hc : 18 * ((V20.survivors N).card : ℝ) = ∑ _ ∈ V20.survivors N, (18:ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [← heq,hc,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [W, ite_eq_left (mem_filter.mp hp).2, V20.units_low]
  refine le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_right (Int.cast_le.mpr (graded_point hp)) (by norm_num : (0:ℝ) ≤ 10^7))
  unfold Graded56.value
  push_cast
  ring

theorem finite_numeric :
    (∑ i ∈ range 16, BE12.rate i * (Ux14.price i * BL14.cap i)) ≤ 475.20147433 := by
  norm_num [sum_range_succ,BE12.rate,BE12.fee,BE12.bin,Ux14.price,BL14.cap,List.getD]

theorem finite_joint (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 1040.58147434 * H N := by
  have h := (BE14.weighted_moment hn he BE12.rate (fun i _ => BE12.rate_nonneg i)).trans
    (mul_le_mul_of_nonneg_right finite_numeric (P13.hpos (above hn)).le)
  linarith only [BE12.weighted hn,h,BL15.wide hn he,P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 2.524172 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [Corners56.lower hn he hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    48.91130681 * H N < sumAP N (small N ordinary) (Joint.combined N) ∧
    Joint.Pooled N 2.524172 ∧
    (OffDiagonal.count N : ℝ) ≤ 8.002621 * H N ∧
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 206.301666267234 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨Corners56.lower hn he hb,pooled hn he hb,BE06.count_sharp hn he hb,BF01.joint_sharp hn he hb⟩

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N ≤ 48.91124490 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,Corners56.lower hn he hb,P13.hpos (above hn)])
    (Sharp54.account hn)

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    Sharp54.bill N ≤ 48.91124490 * H N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact count hn he hb

theorem article (h : ∀ N, Even N → threshold ≤ N →
    (Prefix54.Uniform N ∧ Sharp54.bill N ≤ 48.91124490 * H N) ∨
      0.000061906645 * H N ≤ Cut.remainder N + J07a.credit N - Five.total N) :
    Statement312 := by
  intro N he hn
  rcases h N he hn with ⟨hb,hu⟩ | hc
  · exact count hn he hb hu
  · exact BE16.enough hn hc

end Article169.Balance56
