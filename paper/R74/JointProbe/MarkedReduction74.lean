import MarkedRank74
import Reduction74

/-! Transfer the marked fourth-moment estimate through the actual cost bound.
No additional assumption is needed until the final counting implications. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
namespace Article169.MarkedReduction74
open Filter Charge55 MarkedRank74
variable {N : ℕ}

theorem lower (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.6185839394657493122510436 * H N + 0.6266453657530950042826383 * (H N / Real.log N) +
      saved N - (34.7307399 + 41/566 + 589/2547) * totalErr N - Reduction74.cost N <
        (D b N : ℝ) := by
  linarith only [MarkedRank74.lower hn he hb, Reduction74.price hn he]

def Remaining (N : ℕ) : Prop :=
  Reduction74.cost N + (34.7307399 + 41/566 + 589/2547) * totalErr N ≤
    0.6185805002077493122510436 * H N + 0.6266453657530950042826383 * (H N / Real.log N) +
      saved N

theorem stronger_allowance (hn : threshold ≤ N) (he : Even N) :
    0.618006499365125 * H N + 0.62664536575309 * (H N / Real.log N) +
        0.0005740008426243122510436 * H N ≤
      0.6185805002077493122510436 * H N + 0.6266453657530950042826383 * (H N / Real.log N) +
        saved N := by
  linarith only [saved_nonneg hn he,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

theorem of_old (hn : threshold ≤ N) (he : Even N) (h : Reduction74.Remaining N) :
    Remaining N := by
  unfold Reduction74.Remaining at h
  unfold Remaining
  linarith only [h,stronger_allowance hn he,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  unfold Remaining at h
  linarith only [h, lower hn he (by norm_num [Band59.index,b170] : Band59.index ≤ b170)]

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn => count hn he (h N he hn)

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.6185839394657493122510435 * H N - Reduction74.cost N < (D b170 N : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  have h := lower hn he (by norm_num [Band59.index,b170] : Band59.index ≤ b170)
  linarith only [h, hp, saved_nonneg hn he, Band55.small_error hn hb,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem count_of_cost
    (h : ∀ᶠ N : ℕ in atTop, Even N → Reduction74.cost N ≤ 0.6185805002077493122510435 * H N) :
    ∀ᶠ N : ℕ in atTop, Even N → (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  filter_upwards [eventual,h] with N ha hb he
  linarith only [ha he,hb he]

end Article169.MarkedReduction74
