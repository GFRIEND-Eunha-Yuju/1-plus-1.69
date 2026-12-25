import CalibrationWitness051
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.NumberTheory.LSeries.Injectivity
/-! One-sided detection via two vertical rays. F is the pole-cleared value
    transform and D is the pole-cleared normal derivative transform, with
    the sign of the surviving frequencies absorbed into D. The ray identities
    are needed only in a half-line of absolute convergence. The construction
    of the transforms on actual automorphic functions is a separate argument. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open Filter Topology Set Module
namespace GoldbachBelowTwo.Hydra051.Calibration

private theorem ray_extend {u v : ℝ → ℂ} {b : ℝ}
    (hu : AnalyticOnNhd ℝ u (Ioi b)) (hv : AnalyticOnNhd ℝ v (Ioi b))
    (h : u =ᶠ[atTop] v) : EqOn u v (Ioi b) := by
  obtain ⟨c,hc⟩ := eventually_atTop.1 h
  obtain ⟨x,hx⟩ := exists_gt (max b c)
  have hx' : b < x := (le_max_left ..).trans_lt hx
  have hx'' : c < x := (le_max_right ..).trans_lt hx
  exact hu.eqOn_of_preconnected_of_eventuallyEq hv isPreconnected_Ioi hx'
    ((eventually_gt_nhds hx'').mono fun y hy => hc y hy.le)

/-- Plus and reflected-minus ray transforms determine a zero germ. The common
    multiplier need only be analytic to the right of a negative number, not entire. -/
theorem ray_zero {F D A : ℝ → ℂ} {b : ℝ} (hb : b < 0)
    (hf : AnalyticOnNhd ℝ F univ) (hd : AnalyticOnNhd ℝ D univ)
    (ha : AnalyticOnNhd ℝ A (Ioi b)) (hn : A 0 ≠ 0)
    (hp : ∀ᶠ x : ℝ in atTop, D x = A x * F x)
    (hm : ∀ᶠ x : ℝ in atTop, -D (-x) = A x * F (-x)) : F = 0 := by
  have h₁ : EqOn D (fun x => A x * F x) (Ioi b) :=
    ray_extend (hd.mono (subset_univ _)) (fun x hx => (ha x hx).mul (hf x trivial)) hp
  have h₂ : EqOn (fun x => -D (-x)) (fun x => A x * F (-x)) (Ioi b) := by
    have negx (x : ℝ) : AnalyticAt ℝ (fun y : ℝ => -y) x := analyticAt_id.neg
    exact ray_extend (fun x _ => ((hd (-x) trivial).comp (negx x)).neg)
      (fun x hx => (ha x hx).mul ((hf (-x) trivial).comp (negx x))) hm
  have hn' : A 0 + A (-0) ≠ 0 := by rw [neg_zero, ← two_mul]; exact mul_ne_zero two_ne_zero hn
  have ac : ContinuousAt A 0 := (ha 0 hb).continuousAt
  have nc : ContinuousAt (fun x : ℝ => -x) 0 := continuousAt_id.neg
  have ac' : ContinuousAt (fun x => A (-x)) 0 :=
    (show ContinuousAt A (-0 : ℝ) by simpa using ac).comp nc
  have hne := (ac.add ac').eventually_ne hn'
  have hneg : ∀ᶠ x : ℝ in 𝓝 0, b < -x := nc.eventually (eventually_gt_nhds (by simpa using hb))
  apply hf.eq_of_eventuallyEq (show AnalyticOnNhd ℝ (0 : ℝ → ℂ) univ from analyticOnNhd_const) (z₀:=0)
  filter_upwards [eventually_gt_nhds hb,hneg,hne] with x hx hy hxy
  have e : -D x = A (-x) * F x := by simpa only [neg_neg] using h₂ (show -x ∈ Ioi b from hy)
  have eq : (A x + A (-x)) * F x = 0 := by rw [add_mul, ← e, ← (show D x = A x * F x from h₁ hx), add_neg_cancel]
  exact (mul_eq_zero.mp eq).resolve_left hxy

/-- Coefficients already include the nonzero additive twist and normalization.
    Absolute convergence somewhere is necessary for Mathlib's total LSeries. -/
theorem ray_coefficients {a : ℕ → ℂ} {F D A B : ℝ → ℂ} {b : ℝ} (hb : b < 0)
    (hf : AnalyticOnNhd ℝ F univ) (hd : AnalyticOnNhd ℝ D univ)
    (ha : AnalyticOnNhd ℝ A (Ioi b)) (hn : A 0 ≠ 0)
    (hp : ∀ᶠ x : ℝ in atTop, D x = A x * F x)
    (hm : ∀ᶠ x : ℝ in atTop, -D (-x) = A x * F (-x))
    (abs : LSeries.abscissaOfAbsConv a < ⊤)
    (hl : ∀ᶠ x : ℝ in atTop, B x ≠ 0 ∧ F x = B x * LSeries a x) :
    ∀ n ≠ 0, a n = 0 := by
  have hz := ray_zero hb hf hd ha hn hp hm
  apply (LSeries_eventually_eq_zero_iff'.mp ?_).resolve_right abs.ne
  filter_upwards [hl] with x hx
  exact (mul_eq_zero.mp (hx.2.symm.trans (congrFun hz x))).resolve_left hx.1

#print axioms ray_zero
#print axioms ray_coefficients
end GoldbachBelowTwo.Hydra051.Calibration
