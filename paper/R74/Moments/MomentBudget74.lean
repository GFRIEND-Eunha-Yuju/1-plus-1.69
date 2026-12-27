import MomentJoint74

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.MomentBudget74
open Finset Sift Charge55 Filter MomentPool74
variable {N : ℕ}

def target : ℝ := R - 18 * 1.699998

-- The two printed lower bounds cannot be added.
theorem direct_max (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    max (62.138537736308 * H N + 5.3207547 * credit N)
      (63.55007878819 * H N) = 63.55007878819 * H N := by
  apply max_eq_right
  linarith only [credit_le_fourth N, R71A14.bound_refined hn he,
    P13.hpos (above hn), Band55.small_error hn hb]

-- Exact certificate condition for the original frozen triple price.
theorem frozen_iff (N : ℕ) :
    target * H N ≤ L N ↔
    (target - 63.55007878819338957544) * H N + 447.6854255201258 * totalErr N ≤
      5.3207547 * credit N + 232.26573920932482 * (H N / Real.log N) := by
  unfold L
  constructor <;> intro h <;> linarith only [h]

theorem frozen_impossible (hn : threshold ≤ N) (he : Even N) :
    ¬ (target * H N ≤ L N) := by
  unfold target
  linarith only [shortfall hn he, P13.hpos (above hn)]

-- Keep the less expensive branch when the first-band triple count is small.
theorem net66 (hn : threshold ≤ N) (he : Even N) :
    8.1356425111674555 * H N - 11.1181745 * Base58.triples N - 400 * totalErr N ≤
      BP16.refund N - Base58.weighted N := by
  have hr : 0.241229214935212043454 * H N - 7 * totalErr N ≤ Tail66.reserve N := by
    unfold Tail66.reserve
    linarith only [R70A07.explicit_lower hn he, R70A06.explicit_lower hn he,
      R70A05.explicit_lower hn he, Band55.total_nonneg N]
  rw [R64A01.price hn]
  have hp := P13.hpos (above hn)
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  linarith only [Tail66.moments hn, hr, R71A08.anchor_full_tight hn he,
    R66A08.pair01 hn he, R66A08.pair02 hn he, Rect64.pair11 hn he,
    Rect64.pair12 hn he, Rect64.pair22 hn he, R71A11.explicit_all_refined hn he,
    R70A16.priced hn he, hp, div_pos hp hl, Band55.total_nonneg N]

def first (N : ℕ) : ℝ :=
  63.8925268484614555 * H N + 232.190749692 * (H N / Real.log N) +
  5.3207547 * Third58.refund N - 16.4389292 * Base58.triples N - 419 * totalErr N

def second (N : ℕ) : ℝ :=
  63.84305664619988 * H N + 232.190749692 * (H N / Real.log N) - MomentNet74.debit N

theorem first_lower (hn : threshold ≤ N) (he : Even N) :
    first N < sumAP N (small N ordinary) (Joint.combined N) := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  rw [← BP16.ledger hn]
  unfold first
  linarith only [R70A12.root_singles hn he, net66 hn he, hm, Band55.total_nonneg N]

-- This equivalence is for the two numerical certificates only.
theorem residual_iff (N : ℕ) :
    target * H N ≤ max (first N) (second N) ↔
      min (16.4389292 * Base58.triples N - 5.3207547 * Third58.refund N -
              (63.8925268484614555 - target) * H N)
          (11.840306 * Base58.triples N + 11.4294179 * Quartic70.fourth N -
              (63.84305664619988 - target) * H N) ≤
        232.190749692 * (H N / Real.log N) - 419 * totalErr N := by
  rw [le_max_iff, min_le_iff]
  unfold first second MomentNet74.debit
  exact or_congr (by constructor <;> intro h <;> linarith only [h])
    (by constructor <;> intro h <;> linarith only [h])

theorem of_residual (hn : threshold ≤ N) (he : Even N)
    (h : target * H N ≤ max (first N) (second N)) : Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  exact h.trans (max_lt (first_lower hn he) (MomentNet74.raw hn he)).le

-- A one-sided estimate on actual triples alone suffices in the prefix regime.
theorem of_triples (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (ht : Base58.triples N ≤ 0.00888692790165684 * H N) :
    Joint.Pooled N 1.699998 := by
  apply of_residual hn he
  apply le_trans _ (le_max_left _ _)
  have hp := P13.hpos (above hn)
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold first target R
  linarith only [ht, hf, hp, Band55.small_error hn hb,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem eventual_of_triples
    (ht : ∀ᶠ N : ℕ in atTop, Even N → Base58.triples N ≤ 0.00888692790165684 * H N) :
    ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.699998 := by
  filter_upwards [ht, Prefix54.eventual, eventually_ge_atTop threshold] with N h hb hn he
  exact of_triples hn he hb (h he)

end Article169.MomentBudget74
