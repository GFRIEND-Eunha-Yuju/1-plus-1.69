import EKBlockTransfer051
import RaySum051

/-! The value chart of a one-sided block, with the W coefficients of `Sym150`.
No horizontal derivative, inversion or automorphy assumption is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section
open scoped UpperHalfPlane
open Review207.Budget.Fold.Journal Audit236 Z216.Fold.Print.T17
open GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

/-- The W-to-K conversion including the actual positive phase. -/
theorem positive_mode_eq_chart (x : ℝ) (r : ℤ → ℂ) (v : ℍ) {n : ℕ} (hn : 0 < n) :
    mode150 x r v.im (n : ℤ) * eAdd (((n : ℤ) : ℝ) * v.re) =
      (2 * (Real.sqrt (n : ℝ) : ℂ) * r (n : ℤ)) *
        RaySum.chartKernel 1 (besselK (Complex.I * spec x)) v n := by
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hrad : 4 * Real.pi * (n : ℝ) * v.im / Real.pi = 2^2 * (n : ℝ) * v.im := by
    field_simp; ring
  have hph : eAdd ((n : ℝ) * v.re) =
      Complex.exp (↑(2 * Real.pi * ((n : ℝ) * v.re) : ℝ) * Complex.I) := by
    unfold eAdd
    congr 1
    push_cast
    ring
  rw [mode150, ite_eq_right hnz, Int.natAbs_natCast, Int.cast_natCast, hph,
    W0, hrad, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num),
    show 4 * Real.pi * (n : ℝ) * v.im / 2 = 2 * Real.pi * n * v.im by ring,
    RaySum.chartKernel, one_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Reindex the unconditional integer sum, discarding only terms proved zero. -/
private theorem chart_of_sum_neg_zero {x : ℝ} {r : ℤ → ℂ} {g : ℍ → ℂ}
    (hs : ∀ v : ℍ, HasSum (fun m : ℤ => mode150 x r v.im m * eAdd ((m : ℝ) * v.re)) (g v))
    (hn : ∀ j : ℕ, r (Review101.idx true (j+1)) = 0) (α β : ℂ) :
    RaySum.Chart 1 (fun n => 2 * (Real.sqrt (n : ℝ) : ℂ) * r (n : ℤ))
      (besselK (Complex.I * spec x)) α β 0 0 g := by
  intro v
  simp only [dc, zero_mul, add_zero, sub_zero]
  let p : ℕ → ℤ := fun j => ((j+1 : ℕ) : ℤ)
  have hi : Function.Injective p := by intro i j h; unfold p at h; omega
  have hz (m : ℤ) (hm : m ∉ Set.range p) : mode150 x r v.im m = 0 := by
    by_cases hm0 : m = 0
    · simp [mode150, hm0]
    have hneg : m < 0 := by
      by_contra h
      exact hm ⟨m.toNat - 1, by unfold p; omega⟩
    have he : m = Review101.idx true ((-m).toNat - 1 + 1) := by
      simp only [Review101.idx, ite_true]
      omega
    have hr : r m = 0 := he ▸ hn _
    rw [mode150, ite_eq_right hm0, hr, zero_mul]
  have h := hs v
  rw [← hi.hasSum_iff (fun m hm => by rw [hz m hm, zero_mul])] at h
  exact h.congr_fun fun i => (positive_mode_eq_chart x r v (Nat.succ_pos i)).symm

/-- Drop the negative columns of `Separation` in the positive spectral range.
The exponents are arbitrary: both zero-mode coefficients vanish. -/
theorem chart_of_sym_neg_zero {x : ℝ} {r : ℤ → ℂ} {g : ℍ → ℂ}
    (hx : 0 < x) (hs : Sym150 x r g)
    (hn : ∀ j : ℕ, r (Review101.idx true (j+1)) = 0)
    (α β : ℂ) :
    RaySum.Chart 1 (fun n => 2 * (Real.sqrt (n : ℝ) : ℂ) * r (n : ℤ))
      (besselK (Complex.I * spec x)) α β 0 0 g :=
  chart_of_sum_neg_zero (hs.sum hx) hn α β

/-! `Separation` itself does not include `0 < x`. For the remaining parameters
`I * spec x` is real and nonnegative, but can be larger than one. Only the
large-argument tail of K is needed to recover unconditional convergence. -/
open Filter MeasureTheory
open Review207.Scalar216 (theta)
open Review200.PrintedRaw (line)

private theorem realKer_large {s z : ℝ} (hs : 0 ≤ s) (hz : 2 * (s+1) ≤ z) :
    IntegrableOn (Review207.Budget.Fold.Journal.ker s z) (Set.Ioi (0 : ℝ)) := by
  have hc : Continuous (Review207.Budget.Fold.Journal.ker s z) := by
    unfold Review207.Budget.Fold.Journal.ker
    fun_prop
  refine (integrableOn_exp_neg_Ioi 0).integrable.mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  have ha : t ≤ 2 * Real.cosh t := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]
  have hb : Real.cosh (s*t) ≤ Real.exp (s*t) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (neg_le_self (mul_nonneg hs ht'))]
  rw [Real.norm_of_nonneg (ker_pos _ _ _).le, Review207.Budget.Fold.Journal.ker]
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hz (Real.cosh_pos t).le,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ s+1 by linarith)]

/-- Compare the two real-order K integrals at heights y and y/2. -/
private theorem realK_double {s z : ℝ} (hs : 0 ≤ s) (hz : 2 * (s+1) ≤ z) :
    ‖besselK s (2*z)‖ ≤ Real.exp (-z) * ‖besselK s z‖ := by
  rw [norm_K, norm_K, ← integral_const_mul]
  apply setIntegral_mono_on (realKer_large hs (by linarith : 2 * (s+1) ≤ 2*z))
    ((realKer_large hs hz).const_mul _) measurableSet_Ioi
  intro t _
  rw [Review207.Budget.Fold.Journal.ker, Review207.Budget.Fold.Journal.ker,
    ← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh t) (show 0 ≤ z by linarith)]

private theorem realW_half {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    ∀ᶠ n : ℕ in atTop, ‖W0 s (4*Real.pi*n*y)‖ ≤
      Real.sqrt 2 * Real.exp (-Real.pi*y)^n * ‖W0 s (4*Real.pi*n*(y/2))‖ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(s+1)/(Real.pi*y))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hz : 2*(s+1) ≤ (n : ℝ)*(Real.pi*y) :=
    (div_le_iff₀ (by positivity : 0 < Real.pi*y)).mp (hN.le.trans hn')
  have hk := realK_double hs hz
  rw [show -((n : ℝ)*(Real.pi*y)) = n * (-Real.pi*y) by ring, Real.exp_nat_mul] at hk
  rw [W0, W0, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show 4*Real.pi*(n:ℝ)*y / Real.pi = 2 * (4*Real.pi*n*(y/2)/Real.pi) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    show 4*Real.pi*(n:ℝ)*y/2 = 2 * (n*(Real.pi*y)) by ring,
    show 4*Real.pi*(n:ℝ)*(y/2)/2 = n*(Real.pi*y) by ring]
  exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (by ring)

/-- `Sym150.abs` without the spectral positivity restriction. -/
theorem sym150_abs_all {x y : ℝ} {r : ℤ → ℂ} {g : ℍ → ℂ}
    (hs : Sym150 x r g) (hy : 0 < y) : Summable (mode150 x r y) := by
  by_cases hx : 0 < x
  · exact hs.abs hx hy
  have hp : Complex.I * spec x = (theta x : ℂ) := by
    rw [spec, ite_eq_left (by linarith : x < 1/4), ← mul_assoc, mul_neg,
      Complex.I_mul_I, neg_neg, one_mul]
  have hw := realW_half (show 0 ≤ theta x from Real.sqrt_nonneg _) hy
  have hb := (hs (y/2) (half_pos hy)).eventually_bounded
  have ha : Real.exp (-Real.pi*y) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hgeom := (summable_geometric_of_lt_one (Real.exp_pos _).le ha).mul_left (Real.sqrt 2)
  have bound : ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, m.natAbs = n →
      ‖mode150 x r (y/2) m‖ ≤ 1 → ‖mode150 x r y m‖ ≤ Real.sqrt 2 * Real.exp (-Real.pi*y)^n := by
    filter_upwards [hw, eventually_gt_atTop 0] with n hn hn'
    intro m hm hm'
    have hm0 : m ≠ 0 := by omega
    have hcmp : ‖mode150 x r y m‖ ≤
        Real.sqrt 2 * Real.exp (-Real.pi*y)^n * ‖mode150 x r (y/2) m‖ := by
      simp only [mode150, ite_eq_right hm0, hp, hm, norm_mul]
      rw [mul_left_comm (Real.sqrt 2 * Real.exp (-Real.pi*y)^n)]
      exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    exact hcmp.trans (mul_le_of_le_one_right (by positivity) hm')
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply hgeom.of_norm_bounded_eventually_nat
    filter_upwards [bound, hb] with n h h'
    exact h _ (Int.natAbs_natCast n) h'.1
  · apply hgeom.of_norm_bounded_eventually_nat
    filter_upwards [bound, hb] with n h h'
    exact h (-(n:ℤ)) (by simp) h'.2

/-- The value chart under exactly the two hypotheses appearing in `Separation`. -/
theorem chart_of_sym_neg_zero_all {x : ℝ} {r : ℤ → ℂ} {g : ℍ → ℂ}
    (hs : Sym150 x r g) (hn : ∀ j : ℕ, r (Review101.idx true (j+1)) = 0)
    (α β : ℂ) :
    RaySum.Chart 1 (fun n => 2 * (Real.sqrt (n : ℝ) : ℂ) * r (n : ℤ))
      (besselK (Complex.I * spec x)) α β 0 0 g := by
  refine chart_of_sum_neg_zero ?_ hn α β
  intro v
  have hl : line v.im v.im_pos v.re = v := by
    apply UpperHalfPlane.ext
    simpa [line] using Complex.re_add_im (v:ℂ)
  simpa only [hl, sub_zero] using
    (hs v.im v.im_pos).hasSum (sym150_abs_all hs v.im_pos) v.re

#print axioms sym150_abs_all
#print axioms chart_of_sym_neg_zero_all
#print axioms positive_mode_eq_chart
#print axioms chart_of_sym_neg_zero
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
