import MinimalPooledNonImplication74
import R70A06
import R71A10
import R71A14

/-! Connect the scalar interface to the actual R73 estimates.
The cap below applies only to a particular lower bound for the sum. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
namespace Article169.PooledLedgerCheck74
open Finset Filter Sift Charge55 MinimalPooledNonImplication74
variable {N : ℕ}

/-- Retain the two positive terms after bounding the triple cost.
Give back the entire remaining error allowance for the upper estimate. -/
def optimistic (N : ℕ) : ℝ :=
  63.55007878819338957544 * H N +
  232.26573920932482 * (H N / Real.log N) + 5.3207547 * Third58.refund N

theorem unrounded (hn : threshold ≤ N) (he : Even N) :
    optimistic N - 447.6854255201258 * totalErr N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  unfold optimistic
  linarith only [R70A06.sieve hn he, R71A10.explicit_sharp hn he]

theorem log_term (hn : threshold ≤ N) :
    0 < H N / Real.log N ∧ H N / Real.log N ≤ H N / 10^240 := by
  have hp := P13.hpos (above hn)
  have hl := K15.huge hn
  exact ⟨div_pos hp (lt_of_lt_of_le (by norm_num) hl),
    div_le_div_of_nonneg_left hp.le (by norm_num) hl⟩

theorem realized (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Ledger (H N) (H N / Real.log N) (Third58.refund N)
      (sumAP N (small N ordinary) (Joint.combined N)) := by
  refine ⟨P13.hpos (above hn), (log_term hn).1, (log_term hn).2,
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _, ?_⟩
  have h := unrounded hn he
  unfold optimistic at h
  unfold floorCoeff
  linarith only [h, Band55.small_error hn hb]

theorem refund_le_fourth (N : ℕ) : Third58.refund N ≤ Quartic70.fourth N := by
  have aux (n : ℕ) : (n - 1).choose 3 ≤ n.choose 4 := by
    cases n with
    | zero => decide
    | succ k =>
      rw [Nat.succ_sub_one, Nat.choose_succ_succ k 3]
      omega
  exact sum_le_sum fun p _ ↦ Nat.cast_le.mpr (aux (Anchor57.start N p).card)

/-- Even granting the whole refund and removing the error cost leaves a gap.
No upper bound on sumAP follows. -/
theorem optimistic_shortfall (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N) :
    optimistic N + 0.1859478859602057 * H N < targetCoeff * H N := by
  have hr := (refund_le_fourth N).trans (R71A14.bound_refined hn he)
  unfold optimistic targetCoeff R
  linarith only [hr, (log_term hn).2, Band55.small_error hn hb, P13.hpos (above hn)]

/-- How much better the true sum must be than this particular ledger. -/
theorem necessary_surplus (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N) (ht : Joint.Pooled N 1.699998) :
    0.1859478859602057 * H N <
      sumAP N (small N ordinary) (Joint.combined N) - optimistic N := by
  linarith only [optimistic_shortfall hn he hb, (pooled_iff_sum N).mp ht]

/-- Round the error parameter upwards after retaining the full precision. -/
theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.710906693427068031 := by
  have hc : R - 18 * (1.710906693427068031 : ℝ) ≤ floorCoeff := by
    norm_num [R, floorCoeff]
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  exact (bound_iff _).mpr hc _ _ _ _ (realized hn he hb)

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.710906693427068031 ∧
    optimistic N + 0.1859478859602057 * H N < targetCoeff * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨pooled hn he hb, optimistic_shortfall hn he hb⟩

#print axioms unrounded
#print axioms log_term
#print axioms realized
#print axioms refund_le_fourth
#print axioms optimistic_shortfall
#print axioms necessary_surplus
#print axioms pooled
#print axioms eventual
end Article169.PooledLedgerCheck74
