import OnlyValue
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
namespace R6

namespace C19

/-- Pointwise continuity of the actual cosh integral, including exceptional orders. -/
theorem K_cont {ν : ℂ} (hv : |ν.re| ≤ 1) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (besselK ν) x := by
  have hm := RealRadial.major_integrable (half_pos hx)
  change Tendsto (fun y : ℝ ↦ ∫ u in Ioi (0:ℝ), Fixed.Kord y ν u) (𝓝 x)
    (𝓝 (∫ u in Ioi (0:ℝ), Fixed.Kord x ν u))
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun y u ↦ Fixed.Kord y ν u) _ ?_ ?_ hm.integrable ?_
  · filter_upwards with y
    exact (show Continuous (Fixed.Kord y ν) by unfold Fixed.Kord Fixed.weight; fun_prop).aestronglyMeasurable
  · filter_upwards [le_mem_nhds (half_lt_self hx)] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    refine (RealRadial.Kord_bound y hv (le_of_lt hu)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hy) (Real.cosh_pos _).le
  · filter_upwards with u
    exact (show Continuous (fun y ↦ Fixed.Kord y ν u) by
      unfold Fixed.Kord Fixed.weight; fun_prop).tendsto x

/-- Mellin uniqueness on just one vertical line. No decay of the two
    transforms is required separately, since their difference vanishes. -/
theorem K_unique {ν : ℂ} (hv : |ν.re| ≤ 1) {σ : ℝ} (hs : |ν.re| < σ)
    {K : ℝ → ℂ} (hK : ∀ s : ℂ, s.re = σ →
      HasMellin K s ((2 : ℂ) ^ (s-2) *
        (Complex.Gamma ((s+ν)/2) * Complex.Gamma ((s-ν)/2))))
    {x : ℝ} (hx : 0 < x) (hcx : ContinuousAt K x) :
    K x = besselK ν x := by
  let g := fun r ↦ K r - besselK ν r
  have h (s : ℂ) (he : s.re = σ) : HasMellin g s 0 := by
    have u := hK s he
    have v := hasMellin_besselK (ν := ν) (s := s) (he.symm ▸ hs : |ν.re| < s.re)
    have e := hasMellin_sub u.1 v.1
    rw [u.2, v.2, sub_self] at e
    exact e
  have hm (y : ℝ) : mellin g (σ + (y:ℂ)*Complex.I) = 0 := (h _ (by simp)).2
  have hi : Complex.VerticalIntegrable (mellin g) σ := by
    simp [Complex.VerticalIntegrable, hm]
  have hu := mellinInv_mellin_eq σ g hx (h _ rfl).1 hi (hcx.sub (K_cont hv hx))
  apply sub_eq_zero.mp
  change g x = 0
  rw [← hu]
  simp [mellinInv, hm]

/-- Hough (2019), (58), at all complex orders and all positive arguments. -/
theorem W0_scale (ν : ℂ) (x : ℝ) :
    W0 ν (4 * Real.pi * x) = 2 * (Real.sqrt x : ℂ) * besselK ν (2 * Real.pi * x) := by
  have h : 4 * Real.pi * x / Real.pi = (2:ℝ)^2 * x := by
    field_simp [Real.pi_pos.ne']
    ring
  rw [W0, h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
    Complex.ofReal_mul, Complex.ofReal_ofNat, show 4 * Real.pi * x / 2 = 2 * Real.pi * x by ring]

theorem W0_mode (t y : ℝ) (n : ℕ) :
    W0 (Complex.I * t) (4 * Real.pi * n * y) = Wzero t y n := by
  rw [mul_assoc (4 * Real.pi), W0_scale, Wzero, mul_assoc (2 * Real.pi)]

theorem slash_coefficient (H : HolData) (F : Maa) (k : ℕ) (i : Fin (H.dim k))
    (σ : SL2R) {n : ℕ} (hn : 0 < n) :
    (table F H).psi k i σ n * (((4 * Real.pi * n : ℝ) : ℂ) ^ (k / 2)) =
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH σ k (H.form k i))) := by
  change psiQ k _ _ _ * holoScale k n = _
  have hne : holoScale k n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [psiQ, Int.toNat_natCast, div_mul_cancel₀ _ hne]

#print axioms K_unique
#print axioms W0_mode
#print axioms slash_coefficient

theorem order_bound {a : ℝ} (ha : 0 < a) : |(Complex.I * spec a).re| ≤ 1 := by
  by_cases he : a < 1/4
  · have h : 0 ≤ Review207.Scalar216.theta a := Real.sqrt_nonneg _
    rw [spec_imag _ he, Complex.ofReal_re, abs_of_nonneg h]
    exact (Review207.Scalar216.below_half ha).le.trans (by norm_num)
  · rw [spec, ite_eq_right he]
    simp

#print axioms order_bound
end C19
