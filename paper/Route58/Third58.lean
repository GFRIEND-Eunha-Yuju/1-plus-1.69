import Route58.N01
import Route58.N02
import Route58.N03

/-! Apply the first three terms of inclusion-exclusion to the switching correction.
Only the triple of zero labels needs a new progression bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Third58
open Finset Sift Tables Filter Book52 Base58
variable {N : ℕ}

def refund (N : ℕ) :=
  ∑ p ∈ V20.survivors N, (((Anchor57.start N p).card - 1).choose 3 : ℝ)

theorem ledger (hn : threshold ≤ N) :
    18 * sift N ordinary - Duo55.singles N - weighted N -
    5.3207547 * triples N + 5.3207547 * refund N ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [BN03.trans hn, BD04.singles_eq hn, Book52.sift,
    J11a.rough_eq hn, Joint.on_pool,triples,refund]
  have he : (∑ p ∈ V20.survivors N, W N (N-p)) = ∑ p ∈ pool N, W N (N-p) :=
    sum_filter_of_ne fun p _ hp => by_contra fun hr => hp (by simp [W,hr])
  have hc : 18 * ((V20.survivors N).card : ℝ) = ∑ _ ∈ V20.survivors N, (18:ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [← he,hc,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [W, ite_eq_left (mem_filter.mp hp).2, V20.units_low, BN01.card hn hp]
  have h := Switch56.point hp
  rw [← BN02.point_eq] at h
  refine le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num : (0:ℝ) ≤ 10^7))
  push_cast
  ring

theorem third (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    triples N ≤ 0.021064857 * H N := BM17.bound000 hn he hb

theorem saving (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    55.474 * H N - weighted N + 5.3207547 * refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (ledger hn)
  linarith only [Integrated56.root hn he hb, BE15.singles hn he hb,third hn he hb,P13.hpos (above hn)]

end Article169.Third58
