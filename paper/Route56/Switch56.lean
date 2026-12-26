import Route56.Common56
import Route56.F01
import Route56.E06
import Route56.E13

/-! Charge each unordered pair at its own price and each switch only once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.Switch56
open Finset Sift Tables Common56 Filter Book52 Integrated56
variable {N : ℕ}

theorem point {p : ℕ} (hp : p ∈ V20.survivors N) :
    BE10.graded true (V20.low N (N-p)) + BE10.extra (V20.low N (N-p)) ≤
    Tables.units (V20.low N (N-p)) := by
  obtain ⟨hp',hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hp').1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  let s := V20.low N (N-p)
  have hi : ∀ i ∈ s, i < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  by_cases h : s.length ≤ 8
  · exact (add_le_add (BE10.common_le_short true s) le_rfl).trans (BE09.graded_with_zero true h hi)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  exact BE10.long_graded true s hs (by omega) hi (BD16.low_cost hm hr)

theorem trans (hn : threshold ≤ N) :
    weighted N = ∑ p ∈ V20.survivors N,
      (((((V20.low N (N-p)).sublistsLen 2).map tariff).sum : ℤ) : ℝ) / 10^7 := by
  unfold weighted
  simp only [← Prime55.count_eq, S14.count, ← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  unfold rate
  rw [← sum_div, ← Int.cast_sum, BF19.mark_sum hn hp tariff]
  intro x
  by_cases h : x.all (· < 3) = true
  · exact ite_eq_left h
  rw [ite_eq_right h]
  unfold tariff BE10.debitPair
  split <;> simp_all

theorem ledger (hn : threshold ≤ N) :
    12.6792453 * sift N ordinary + 5.3207547 * sift N shifted -
      (Duo55.singles N - 5.3207547 * J12a.bandCount N 0) - weighted N ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  have h : 18 * sift N ordinary - Duo55.singles N - weighted N +
      5.3207547 * (J12a.bandCount N 0 - sift N ordinary + sift N shifted) ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
    rw [← BE11.correction hn,trans hn, BD04.singles_eq hn, Book52.sift,
      J11a.rough_eq hn, Joint.on_pool]
    have he : (∑ p ∈ V20.survivors N, W N (N-p)) = ∑ p ∈ pool N, W N (N-p) :=
      sum_filter_of_ne fun p _ hp => by_contra fun hr => hp (by simp [W,hr])
    have hc : 18 * ((V20.survivors N).card : ℝ) = ∑ _ ∈ V20.survivors N, (18:ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [← he,hc,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    rw [W, ite_eq_left (mem_filter.mp hp).2, V20.units_low]
    refine le_trans (le_of_eq ?_)
      (div_le_div_of_nonneg_right (Int.cast_le.mpr (point hp)) (by norm_num : (0:ℝ) ≤ 10^7))
    unfold BE10.graded BE10.extra tariff
    push_cast
    split <;> norm_num <;> ring
  linarith only [h]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    48.61134182 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (ledger hn)
  linarith only [Integrated56.root hn he hb,BE04.shifted hn he hb,
    Integrated56.corrected hn he,Common56.bound hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 2.540837 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem all_three : ∀ᶠ N : ℕ in atTop, Even N →
    48.61134182 * H N < sumAP N (small N ordinary) (Joint.combined N) ∧
    Joint.Pooled N 2.540837 ∧
    (OffDiagonal.count N : ℝ) ≤ 8.002621 * H N ∧
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 206.301666267234 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨lower hn he hb,pooled hn he hb,BE06.count_sharp hn he hb,BF01.joint_sharp hn he hb⟩

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N ≤ 48.61127991 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,lower hn he hb,P13.hpos (above hn)])
    (Sharp54.account hn)

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    Sharp54.bill N ≤ 48.61127991 * H N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact count hn he hb

end Article169.Switch56
