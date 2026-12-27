import R74Refund

/-!
# Scope of the linear obstruction

This is a projection to real variables. A scalar witness for these inequalities
does not assert that any integer N has the specified moments.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.R74Refund
open Finset Filter Real Sift Charge55
variable {N : ℕ} {h u f e t q x m s : ℝ}

/-- The two lower certificates, the shared mass, and the moment and error
bounds used by the calculation. The first argument is the positive scale. -/
structure Inputs (h u f e t q x m s : ℝ) : Prop where
  hp : 0 < h
  up : 0 < u
  uc : u ≤ h / 10^240
  mp : 0 ≤ m
  mc : m ≤ e
  ec : e ≤ h / 10^139
  xl : 12.9023389317 * (h + 0.999999999999 * u) ≤ x
  xu : x ≤ 12.902339439036902339439024 * h
  tl : 0.00749985724539 * (h + 0.99999999999 * u) - 3 * e ≤ t
  tx : t ≤ 0.001608923366003996712 * x + 3 * e
  qp : 0 ≤ q
  qc : q ≤ 0.0019562254443 * h + 3.9 * e
  fl : (4 / 11 : ℝ) * q ≤ f
  fu : f ≤ q
  a : raw h u f e t < s
  b : joint h u f e t q x m ≤ s

theorem realized (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Inputs (H N) (H N / Real.log N) (Third58.refund N) (totalErr N)
      (Base58.triples N) (Quartic70.fourth N) (mass N) (R70A12.markedErr N) (Budget64.S N) := by
  have hp := P13.hpos (above hn)
  exact ⟨hp, div_pos hp (by linarith only [K15.huge hn]),
    div_le_div_of_nonneg_left hp.le (by positivity) (K15.huge hn),
    sum_nonneg fun _ _ ↦ abs_nonneg _, R70A12.marked_le N, Band55.small_error hn hb,
    R71A08.base_tight hn he, R74TriplePooled.scale hn he,
    R71A13.triples_with_log_finer hn he, R74Triple36.triples_mass hn he,
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _, R71A14.bound_refined hn he,
    (refund_bounds hn).1, (refund_bounds hn).2, R70A06.sieve hn he, before_triples hn he⟩

/-- Even the newer, tighter triple substitution leaves the direct line short. -/
theorem direct_ceiling (v : Inputs h u f e t q x m s) :
    raw h u f e (0.020758875399581371646 * h + 3 * e) <
      63.560487386587109 * h := by
  unfold raw
  linarith only [v.hp, v.uc, v.fu, v.qc, v.mp, v.mc]

theorem raw_requires (v : Inputs h u f e t q x m s)
    (ha : 63.746435 * h ≤ raw h u f e t) :
    t < 0.009447456562588 * h := by
  unfold raw at ha
  linarith only [ha, v.hp, v.uc, v.fu, v.qc, v.mp, v.mc]

theorem joint_requires (v : Inputs h u f e t q x m s)
    (hb : 63.746435 * h ≤ joint h u f e t q x m) :
    t < 0.008160595644447 * h := by
  unfold joint at hb
  linarith only [hb, v.hp, v.uc, v.xu, v.fu, v.qp, v.mp, v.mc]

/-- At the requested level, the new line can succeed only where the old
one already succeeds, even though the new uniform floor is higher. -/
theorem joint_success_implies_raw (v : Inputs h u f e t q x m s)
    (hb : 63.746435 * h ≤ joint h u f e t q x m) :
    (R - 18 * 1.699998) * h < raw h u f e t := by
  have ht := joint_requires v hb
  unfold R raw
  linarith only [ht, v.hp, v.up, v.fl, v.qp, v.ec]

theorem guaranteed (v : Inputs h u f e t q x m s) :
    63.56828312888341643702 * h < s := by
  have hb := v.b
  unfold joint at hb
  linarith only [hb, v.hp, v.up, v.mp, v.ec, v.tx, v.xl, v.fl, v.qc]

/-- A rational model within 2 * 10^(-20) of the certified floor. -/
theorem near_floor :
    Inputs 1 (1 / 10^240) (4 / 11 * 0.0019562254443) 0
      0.0207588745833151750350363925704 0.0019562254443
      12.902338931700000000000001 0 63.56828312888341643704 := by
  constructor <;> norm_num [joint, raw]

theorem ceiling_of_guarantee {c : ℝ}
    (hc : ∀ h u f e t q x m s : ℝ, Inputs h u f e t q x m s → c * h ≤ s) :
    c ≤ 63.56828312888341643704 := by
  simpa only [mul_one] using hc _ _ _ _ _ _ _ _ _ near_floor

theorem not_enough :
    ¬ (∀ h u f e t q x m s : ℝ, Inputs h u f e t q x m s → 63.746435 * h ≤ s) := by
  intro hc
  have := ceiling_of_guarantee hc
  norm_num at this

theorem not_enough_exact :
    ¬ (∀ h u f e t q x m s : ℝ, Inputs h u f e t q x m s → (R - 18 * 1.699998) * h ≤ s) := by
  intro hc
  have := ceiling_of_guarantee hc
  norm_num [R] at this

end Article169.R74Refund

