import R74Envelope

/-! Which of the five lower certificates can first reach the requested level? -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.R74Refund

variable {N : ℕ} {h u f e t q x m s : ℝ}

def envelope (h u f e t q x m : ℝ) :=
  max (highIntercept h u f e t)
    (max (raw h u f e t)
      (max (lowSlope h u e t q)
        (max (joint h u f e t q x m) (joint h u q e t q x m))))

theorem envelope_lower (v : System h u f e t q x m s) :
    envelope h u f e t q x m ≤ s :=
  max_le v.first.le (max_le v.a.le (max_le v.second.le (max_le v.b v.combined)))

/-- Direct substitution of the 144-cell triple bound, even allowing
the full upper bound for the refund. This only bounds that certificate. -/
theorem direct_grid_ceiling (v : System h u f e t q x m s) :
    raw h u f e (0.020758821427014538269406886381453619352474368 * h + 3 * e)
      < 63.560488273837894 * h := by
  unfold raw
  linarith only [v.hp, v.uc, v.fu, v.refined, v.mp, v.mc]

/-- At both the rounded level and the exact target, success of any
of the other four lower certificates forces success of the first one. -/
theorem active_iff (v : System h u f e t q x m s) {y : ℝ}
    (hy : 63.746435 * h ≤ y) :
    y ≤ envelope h u f e t q x m ↔ y ≤ highIntercept h u f e t := by
  constructor
  · unfold envelope highIntercept raw lowSlope joint
    simp only [le_max_iff]
    rintro (hh | hh | hh | hh | hh)
    · exact hh
    · linarith only [hh, v.hp, v.uc, v.ec]
    · linarith only [hh, hy, v.hp, v.uc, v.qp, v.fl, v.mp, v.mc]
    · linarith only [hh, hy, v.hp, v.up, v.fu, v.fl, v.qp, v.xu, v.mp, v.mc, v.ec]
    · linarith only [hh, hy, v.hp, v.up, v.fl, v.qp, v.xu, v.mp, v.mc, v.ec]
  · exact fun hh ↦ hh.trans (le_max_left _ _)

/-- The remaining inequality includes the actual refund and discrepancy. -/
theorem target_iff (v : System h u f e t q x m s) :
    (R - 18 * 1.699998) * h ≤ envelope h u f e t q x m ↔
      16.4389292 * t - 5.3207547 * f + 419 * e ≤
        (63.8925268484614555 - (R - 18 * 1.699998)) * h + 232.190749692 * u := by
  rw [active_iff v (mul_le_mul_of_nonneg_right strict_gap.1.le v.hp.le)]
  unfold highIntercept
  constructor <;> intro hh <;> linarith only [hh]

theorem necessary (v : System h u f e t q x m s)
    (hy : (R - 18 * 1.699998) * h ≤ envelope h u f e t q x m) :
    t < 0.009520095403017 * h := by
  have hb := (target_iff v).mp hy
  unfold R at hb
  linarith only [hb, v.hp, v.uc, v.fu, v.refined, v.mp, v.mc]

/-- This is a sufficient condition for this envelope, not an assumed bound. -/
theorem sufficient (v : System h u f e t q x m s)
    (ht : t ≤ 0.00888692790165684 * h) :
    (R - 18 * 1.699998) * h ≤ envelope h u f e t q x m := by
  apply (target_iff v).mpr
  unfold R
  linarith only [ht, v.hp, v.up, v.fl, v.qp, v.ec]

open Charge55 Sift

theorem eventual_criterion :
    ∀ᶠ N : ℕ in Filter.atTop, Even N →
      let a := envelope (H N) (H N / Real.log N) (Third58.refund N) (totalErr N)
        (Base58.triples N) (Quartic70.fourth N) (mass N) (R70A12.markedErr N)
      (Base58.triples N ≤ 0.00888692790165684 * H N → (R - 18 * 1.699998) * H N ≤ a) ∧
      ((R - 18 * 1.699998) * H N ≤ a →
        Base58.triples N < 0.009520095403017 * H N ∧ Joint.Pooled N 1.699998) := by
  filter_upwards [Prefix54.eventual, Filter.eventually_ge_atTop threshold] with N hb hn he
  have v := realized_system hn he hb
  refine ⟨sufficient v, fun hy ↦ ⟨necessary v hy, (small N ordinary).card, ?_⟩⟩
  rw [Joint.full_lower]
  exact hy.trans (envelope_lower v)

end Article169.R74Refund

