import EKOpposite051
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! EK.1: actual smooth tests for the negative K-transform, with the factor `sinh b / 8`.
The cutoff has a fixed shape in logarithmic coordinates; only its scale changes with `k`.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff
open Set Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.EKTest

/-- A single bump on the log axis, with inner radius one and outer radius two. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Real-valued function interface for the fixed bump. -/
def χ : ℝ → ℝ := bump

theorem χ_smooth : ContDiff ℝ ∞ χ := bump.contDiff

theorem χ_compact : HasCompactSupport χ := bump.hasCompactSupport

theorem χ_mem (y : ℝ) : χ y ∈ Icc (0 : ℝ) 1 := ⟨bump.nonneg, bump.le_one⟩

theorem χ_near_zero : χ =ᶠ[𝓝 0] (fun _ ↦ 1) := bump.eventuallyEq_one

theorem χ_eq_one {y : ℝ} (hy : |y| ≤ 1) : χ y = 1 := by
  apply bump.one_of_mem_closedBall
  rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]

theorem χ_eq_zero {y : ℝ} (hy : 2 ≤ |y|) : χ y = 0 := by
  apply bump.zero_of_le_dist
  rwa [dist_zero_right, Real.norm_eq_abs]

/-- The scale is `k + 1`, including the first test of scale one. -/
def cut (k : ℕ) (x : ℝ) : ℝ := χ (Real.log x / ((k : ℝ) + 1))

theorem cut_mem (k : ℕ) (x : ℝ) : cut k x ∈ Icc (0 : ℝ) 1 := χ_mem _

theorem cut_nonneg (k : ℕ) (x : ℝ) : 0 ≤ cut k x := (cut_mem k x).1

theorem cut_le_one (k : ℕ) (x : ℝ) : cut k x ≤ 1 := (cut_mem k x).2

theorem cut_eq_one {k : ℕ} {x : ℝ} (h : |Real.log x| ≤ (k : ℝ) + 1) : cut k x = 1 := by
  have hr : 0 < (k : ℝ) + 1 := by positivity
  apply χ_eq_one
  rwa [abs_div, abs_of_pos hr, div_le_one hr]

theorem cut_eq_zero {k : ℕ} {x : ℝ} (h : 2 * ((k : ℝ) + 1) ≤ |Real.log x|) :
    cut k x = 0 := by
  have hr : 0 < (k : ℝ) + 1 := by positivity
  apply χ_eq_zero
  rwa [abs_div, abs_of_pos hr, le_div_iff₀ hr]

theorem cut_eventually_one (x : ℝ) : ∀ᶠ k : ℕ in atTop, cut k x = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt |Real.log x|
  filter_upwards [eventually_ge_atTop n] with k hk
  exact cut_eq_one (hn.le.trans ((Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one)))

theorem cut_tendsto (x : ℝ) : Tendsto (fun k ↦ cut k x) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((cut_eventually_one x).mono fun _ h ↦ h.symm)

/-- The actual complex-valued test; the nonpositive branch is the zero extension. -/
def u (b : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  if 0 < x then ((Real.sinh b / 8 * x * Real.exp (-x * Real.cosh b) * cut k x : ℝ) : ℂ)
  else 0

theorem u_pos (b : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    u b k x = ((Real.sinh b / 8 * x * Real.exp (-x * Real.cosh b) * cut k x : ℝ) : ℂ) :=
  ite_eq_left hx

theorem u_nonpos (b : ℝ) (k : ℕ) {x : ℝ} (hx : x ≤ 0) : u b k x = 0 := ite_eq_right hx.not_gt

theorem u_eventually_eq (b : ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ k : ℕ in atTop, u b k x = ((Real.sinh b / 8 * x * Real.exp (-x * Real.cosh b) : ℝ) : ℂ) := by
  filter_upwards [cut_eventually_one x] with k hk
  rw [u_pos b k hx, hk, mul_one]

/-- The support bound is closed, compact, and stays strictly to the right of zero. -/
theorem tsupport_u (b : ℝ) (k : ℕ) : tsupport (u b k) ⊆
    Icc (Real.exp (-(2 * ((k : ℝ) + 1)))) (Real.exp (2 * ((k : ℝ) + 1))) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  change u b k x ≠ 0 at hx
  have hp : 0 < x := lt_of_not_ge fun h ↦ hx (u_nonpos b k h)
  have hl : |Real.log x| < 2 * ((k : ℝ) + 1) := by
    by_contra! h
    apply hx
    rw [u_pos b k hp, cut_eq_zero h, mul_zero, Complex.ofReal_zero]
  obtain ⟨lo, hi⟩ := abs_le.mp hl.le
  exact ⟨(Real.exp_le_exp.mpr lo).trans_eq (Real.exp_log hp),
    (Real.exp_log hp).symm.trans_le (Real.exp_le_exp.mpr hi)⟩

theorem tsupport_u_pos (b : ℝ) (k : ℕ) : tsupport (u b k) ⊆ Ioi 0 :=
  fun _ hx ↦ (Real.exp_pos _).trans_le (tsupport_u b k hx).1

theorem compact_u (b : ℝ) (k : ℕ) : HasCompactSupport (u b k) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_u b k)

theorem cut_smoothAt (k : ℕ) {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ (cut k) x :=
  χ_smooth.contDiffAt.comp x ((Real.contDiffAt_log.mpr hx.ne').div_const ((k : ℝ) + 1))

/-- At and below zero use local vanishing, not smoothness of `Real.log` at zero. -/
theorem smooth_u (b : ℝ) (k : ℕ) : ContDiff ℝ ∞ (u b k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have he : ContDiffAt ℝ ∞ (fun y : ℝ ↦ Real.exp (-y * Real.cosh b)) x :=
      (contDiffAt_id.neg.mul contDiffAt_const).exp
    have hf : ContDiffAt ℝ ∞
        (fun y : ℝ ↦ Real.sinh b / 8 * y * Real.exp (-y * Real.cosh b) * cut k y) x :=
      ((contDiffAt_const.mul contDiffAt_id).mul he).mul (cut_smoothAt k hx)
    apply (Complex.ofRealCLM.contDiff.contDiffAt.comp x hf).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy using u_pos b k hy
  · have ht : x ∉ tsupport (u b k) := fun h ↦ hx (tsupport_u_pos b k h)
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp ht)

/-- No positivity condition on `b` and no excluded index, even at `k = 0`. -/
theorem test_u (b : ℝ) (k : ℕ) : FoldPairs.test (u b k) :=
  ⟨smooth_u b k, compact_u b k, tsupport_u_pos b k⟩

/-- Cancel `x` only on the positive integration domain. -/
theorem u_div (b : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    u b k x / (x : ℂ) = ((Real.sinh b / 8 * Real.exp (-x * Real.cosh b) * cut k x : ℝ) : ℂ) := by
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hx.ne'), u_pos b k hx, ← Complex.ofReal_mul]
  congr 1
  ring

/-- The exact integral after the two scale factors `8` and `1/8` cancel. -/
theorem negK_u (b : ℝ) (k : ℕ) (t : ℂ) :
    FoldPairs.negK (u b k) t = (Real.sinh b : ℂ) * Complex.cosh (Real.pi * t) *
      ∫ x in Ioi (0 : ℝ), besselK (2 * Complex.I * t) x *
        ((Real.exp (-x * Real.cosh b) * cut k x : ℝ) : ℂ) := by
  let F := fun x : ℝ ↦ besselK (2 * Complex.I * t) x *
    ((Real.exp (-x * Real.cosh b) * cut k x : ℝ) : ℂ)
  have h : (fun x : ℝ ↦ besselK (2 * Complex.I * t) x * u b k x / (x : ℂ))
      =ᵐ[volume.restrict (Ioi 0)] fun x ↦ ((Real.sinh b / 8 : ℝ) : ℂ) * F x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mul_div_assoc, u_div b k hx]
    simp only [F, Complex.ofReal_mul]
    ring
  rw [FoldPairs.negK, integral_congr_ae h, integral_const_mul, Complex.ofReal_div]
  change 8 * _ * ((Real.sinh b : ℂ) / ((8 : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ), F x) =
    (Real.sinh b : ℂ) * _ * ∫ x in Ioi (0 : ℝ), F x
  norm_num
  ring

end GoldbachBelowTwo.Hydra051.EKTest
