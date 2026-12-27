import MixedSieve74
import MixedEnvelope74
import MixedCount74
import MixedTarget74

open Article169
open Filter
open Article169.Sift Article169.Charge55

#check MixedScale74.sieve
#check MixedScale74.with_explicit_sharp
#check MixedScale74.direct
#check MixedScale74.balance
#check MixedScale74.joint_with_low
#check MixedScale74.printed_of_remaining

/-- Check the original R70A06 interface using only the stronger bound. -/
example {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    63.89133247382543 * H N + 232.26573920932482 * (H N / Real.log N) +
      5.3207547 * Third58.refund N - 398.3686379201258 * totalErr N -
      16.4389292 * Base58.triples N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  have ht : 0 ≤ totalErr N := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [MixedScale74.sieve hn he, P13.hpos (above hn), ht]

example : (65.04547757611272036348 : ℝ) -
    (63.89133247382543 - 16.4389292 * 0.0207588755618) =
    1.49539878791933078804 := by norm_num

#check MixedScale74.target_of_error
#check MixedScale74.target_of_sampled
#check MixedScale74.target_of_flat
#check MixedScale74.priced
#check MixedScale74.mixed
#check MixedScale74.raw
#check MixedScale74.joint
#check MixedScale74.count_of_expenses
#check MixedScale74.count_of_pending
#check MixedScale74.pooled
#check MixedScale74.eventual

example : ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.699998 :=
  MixedScale74.eventual.mono fun _ h he => (h he).2

#print axioms Article169.MixedScale74.priced
#print axioms Article169.MixedScale74.mixed
#print axioms Article169.MixedScale74.all_scaled
#print axioms Article169.MixedScale74.shared
#print axioms Article169.MixedScale74.raw
#print axioms Article169.MixedScale74.lower
#print axioms Article169.MixedScale74.pooled_of_le
#print axioms Article169.MixedScale74.pooled
#print axioms Article169.MixedScale74.row_fee
#print axioms Article169.MixedScale74.eventual
#print axioms Article169.MixedScale74.improvement
#print axioms Article169.MixedScale74.count_of_pending
#print axioms Article169.MixedScale74.unpriced
#print axioms Article169.MixedScale74.rows
#print axioms Article169.MixedScale74.joint
#print axioms Article169.MixedScale74.count_of_expenses
#print axioms Article169.MixedScale74.improves_joint_budget
#print axioms Article169.MixedScale74.target_of_error
#print axioms Article169.MixedScale74.target_of_sampled
#print axioms Article169.MixedScale74.target_of_flat
#print axioms Article169.MixedScale74.target
#print axioms Article169.MixedScale74.sieve
#print axioms Article169.MixedScale74.sieve_gain
#print axioms Article169.MixedScale74.with_explicit_sharp
#print axioms Article169.MixedScale74.direct
#print axioms Article169.MixedScale74.coupled
#print axioms Article169.MixedScale74.balance
#print axioms Article169.MixedScale74.count_of_cost
#print axioms Article169.MixedScale74.ranks_with_low
#print axioms Article169.MixedScale74.short_with_low
#print axioms Article169.MixedScale74.joint_with_low
#print axioms Article169.MixedScale74.gain_with_low
#print axioms Article169.MixedScale74.count_with_low
#print axioms Article169.MixedScale74.count_of_bill
#print axioms Article169.MixedScale74.count
#print axioms Article169.MixedScale74.printed_of_remaining
#print axioms Article169.MixedScale74.eventual_joint
