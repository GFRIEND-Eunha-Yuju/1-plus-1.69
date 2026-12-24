import Review12
import I14
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J22
open Z216.Fold.Print.T17.LocalJ

variable {X D T : ℝ} {f : ℝ → ℂ}

private theorem bump_test (hx : 0 < X) (hg : BesselBumpClass D X f) : FoldPairs.test f := by
  have hs : tsupport f ⊆ Icc X (8 * X) := closure_minimal hg.2.1 isClosed_Icc
  exact ⟨hg.1, isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) hs,
    fun _ h ↦ hx.trans_le (hs h).1⟩

private theorem k_bound (hf : FoldPairs.test f) (T : ℝ) :
    ∃ B : ℝ, ∀ t : ℝ, 0 < t → t ≤ T → ‖Scalar208.kernel true f t‖ ≤ B := by
  let g : ℝ → ℂ := fun x ↦ besselK 0 x * f x / (x : ℂ)
  have hi : IntegrableOn g (Ioi 0) :=
    B16.integrableOn_besselK_test hf.1.continuous.continuousOn hf.2.1 hf.2.2 0
  have hc : Continuous (fun t : ℝ ↦ 8 * (Real.cosh (Real.pi * t) : ℂ)) := by fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C * ∫ x in Ioi (0 : ℝ), ‖g x‖, fun t ht hT ↦ ?_⟩
  have he : kernel151 true f t = Scalar208.kernel true f t := negK_real f t
  rw [← he, (G12.real_kernels f ht.ne').2, norm_mul]
  refine mul_le_mul (hC t ⟨ht.le, hT⟩) (norm_integral_le_of_norm_le hi.integrable.norm ?_)
    (norm_nonneg _) ((norm_nonneg _).trans (hC t ⟨ht.le, hT⟩))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [g, norm_div, norm_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (EKLimit.norm_besselK_real t hx) (norm_nonneg _)) (norm_nonneg _)

open Metric BesselPort214.Ord.T17Paper

-- Extend LocalJ.continuous_coeff from the small disk to arbitrary bounded orders.
private theorem coeff_cont_ball (k : ℕ) (hx : 0 < X) (R : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ ↦ LocalJ.coeff k p.1 p.2)
      (closedBall 0 R ×ˢ Icc X (8 * X)) := by
  intro p hp
  have ht : 0 < p.2 / 2 := half_pos (hx.trans_le hp.2.1)
  have hu : ContinuousAt (fun p : ℂ × ℝ ↦ ((p.2 / 2 : ℝ) : ℂ) ^ (2 * (k : ℂ) + p.1)) p :=
    ContinuousAt.cpow (by fun_prop) (by fun_prop) (Complex.ofReal_mem_slitPlane.mpr ht)
  have hv : ContinuousAt (fun p : ℂ × ℝ ↦ (Complex.Gamma ((k : ℂ) + p.1 + 1))⁻¹) p :=
    Complex.differentiable_one_div_Gamma.continuous.continuousAt.comp
      (f := fun p : ℂ × ℝ ↦ (k : ℂ) + p.1 + 1) (by fun_prop)
  simp only [LocalJ.coeff, div_eq_mul_inv, mul_inv_rev]
  exact ((continuousAt_const.mul hu).mul (hv.mul continuousAt_const)).continuousWithinAt

-- The recurrence in T17Paper.imag_majorant is uniform once the first term is.
private theorem j_order_bound (hx : 0 < X) (R : ℝ) :
    ∃ A : ℝ, ∀ w : ℂ, w.re = 0 → ‖w‖ ≤ R → ∀ x ∈ Icc X (8 * X), ‖besselJ w x‖ ≤ A := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn
    (coeff_cont_ball 0 hx R)
  let L := (4 * X) ^ 2
  have hu := (Real.summable_pow_div_factorial L).mul_left C
  refine ⟨∑' k : ℕ, C * (L ^ k / k.factorial), fun w hw hr x hs ↦ ?_⟩
  have hp := hx.trans_le hs.1
  have ha := series_abs hp hw
  refine (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum ?_ hu)
  intro k
  have hL : 0 ≤ L := sq_nonneg _
  induction k with
  | zero =>
    simpa using hC (w, x) ⟨by simpa [mem_closedBall] using hr, hs⟩
  | succ k ih =>
    have hn : 1 ≤ ‖(k : ℂ) + w + 1‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, hw]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have he : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    have ht : (x / 2) ^ 2 ≤ L * ‖(k : ℂ) + w + 1‖ := by
      exact (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ x / 2)
        (show x / 2 ≤ 4 * X by linarith [hs.2]) 2).trans (le_mul_of_one_le_right hL hn)
    rw [imag_step _ hp hw, norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hp).le, norm_mul, he, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, pow_succ]
    have ht' : 0 < ‖(k : ℂ) + w + 1‖ := by linarith
    apply (div_le_iff₀ (by positivity)).mpr
    refine (mul_le_mul ih ht (sq_nonneg _) ((norm_nonneg _).trans ih)).trans_eq ?_
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

private theorem j_num_bound (hx : 0 < X) (hg : BesselBumpClass D X f) (T : ℝ) :
    ∃ N : ℝ, ∀ t : ℝ, 0 < t → t ≤ T →
      ‖numeratorFull f (2 * Complex.I * t)‖ ≤ N := by
  have hf := bump_test hx hg
  have hs : tsupport f ⊆ Icc X (8 * X) := closure_minimal hg.2.1 isClosed_Icc
  obtain ⟨A, hA⟩ := j_order_bound hx (2 * T)
  have hc : ContinuousOn (fun x : ℝ ↦ f x / (x : ℂ)) (tsupport f) :=
    hf.1.continuous.continuousOn.div Complex.continuous_ofReal.continuousOn
      (fun x h ↦ Complex.ofReal_ne_zero.mpr (hx.trans_le (hs h).1).ne')
  obtain ⟨C, hC⟩ := hf.2.1.isCompact.exists_bound_of_continuousOn hc
  refine ⟨(A + A) * C * volume.real (tsupport f), fun t ht hT ↦ ?_⟩
  have hw : (2 * Complex.I * (t : ℂ)).re = 0 := by simp
  have hr : ‖2 * Complex.I * (t : ℂ)‖ ≤ 2 * T := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
    simpa using mul_le_mul_of_nonneg_left hT (show (0 : ℝ) ≤ 2 by norm_num)
  apply norm_setIntegral_le_of_norm_le_const hf.2.1.isCompact.measure_lt_top
  intro x h
  have h1 := hA _ hw hr x (hs h)
  have h2 := hA (-(2 * Complex.I * (t : ℂ))) (by simp [hw]) (by rwa [norm_neg]) x (hs h)
  rw [LocalJ.integrand, mul_div_assoc, norm_mul]
  exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add h1 h2)) (hC x h)
    (norm_nonneg _) (add_nonneg ((norm_nonneg _).trans h1) ((norm_nonneg _).trans h2))

private theorem j_bound (hx : 0 < X) (hg : BesselBumpClass D X f) (T : ℝ) :
    ∃ B : ℝ, ∀ t : ℝ, 0 < t → t ≤ T → ‖Scalar208.kernel false f t‖ ≤ B := by
  have hf := bump_test hx hg
  obtain ⟨δ, hδ, hsmall⟩ := Metric.tendsto_nhdsWithin_nhds.mp (G12.zero_limit hf).norm 1
    zero_lt_one
  have hc : ContinuousOn
      (fun t : ℝ ↦ 2 * Real.pi * Complex.I / (Real.sinh (Real.pi * t) : ℂ)) (Icc δ T) :=
    continuousOn_const.div (by fun_prop)
      (fun _ h ↦ (G12.denominators (hδ.trans_le h.1).ne').1)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨N, hN⟩ := j_num_bound hx hg T
  refine ⟨max (‖G12.jZero f‖ + 1) (C * N), fun t ht hT ↦ ?_⟩
  have he : kernel151 false f t = Scalar208.kernel false f t :=
    (FullTest.kernel_eq hf false t).trans (real_transform false f _ (Or.inl ht.ne'))
  rw [← he]
  rcases lt_or_ge t δ with h | h
  · refine le_max_of_le_left ?_
    rw [G12.j_eq f (Complex.ofReal_ne_zero.mpr ht.ne')]
    have hs := hsmall (x := t) ht.ne' (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
    rw [Real.dist_eq] at hs
    exact (sub_lt_iff_lt_add'.mp (abs_lt.mp hs).2).le
  · refine le_max_of_le_right ?_
    rw [(G12.real_kernels f ht.ne').1, norm_mul]
    have ha := hC t ⟨h, hT⟩
    refine mul_le_mul ha ?_ (norm_nonneg _) ((norm_nonneg _).trans ha)
    exact (congrArg norm (on_supportFull hf (2 * Complex.I * t))).le.trans (hN t ht hT)

/-- Each fixed bump gives a bounded scalar kernel on every finite positive interval. -/
theorem local_bound {X D T : ℝ} {f : ℝ → ℂ} (hx : 0 < X) (hg : BesselBumpClass D X f)
    (b : Bool) : ∃ B : ℝ, ∀ t : ℝ, 0 < t → t ≤ T → ‖Scalar208.kernel b f t‖ ≤ B := by
  cases b with
  | false => exact j_bound hx hg T
  | true => exact k_bound (bump_test hx hg) T

#check @local_bound
#print axioms local_bound

end J22
end R13
end GoldbachBelowTwo.Hydra051.Independent
