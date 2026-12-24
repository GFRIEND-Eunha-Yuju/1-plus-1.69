import Finish8
import Wave9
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace F20

variable {p v w : ℝ → ℂ} {W : ℂ}

/-- The Wronskian of two solutions for the same potential is constant on the open ray. -/
theorem wronskian (hv : ODE p v) (hw : ODE p w) :
    ∃ W : ℂ, ∀ y : ℝ, 0 < y → v y * deriv w y - deriv v y * w y = W := by
  let F : ℝ → ℂ := fun y ↦ v y * deriv w y - deriv v y * w y
  have hF (y : ℝ) (hy : 0 < y) : HasDerivAt F 0 y := by
    obtain ⟨hv₁, hv₂⟩ := hv y hy
    obtain ⟨hw₁, hw₂⟩ := hw y hy
    have h := (hv₁.fun_mul hw₂).fun_sub (hv₂.fun_mul hw₁)
    convert h using 1
    ring
  exact (show IsOpen (Ioi (0 : ℝ)) from isOpen_Ioi).exists_is_const_of_deriv_eq_zero
    isPreconnected_Ioi
    (f := F) (fun y hy ↦ (hF y hy).differentiableAt.differentiableWithinAt)
    (fun {y} hy ↦ (hF y hy).deriv)

/-- The two decay assumptions force any such constant to vanish, even without the ODE. -/
theorem wronskian_eq_zero_of_limits
    (hW : ∀ y : ℝ, 0 < y → v y * deriv w y - deriv v y * w y = W)
    (hw₀ : Tendsto w atTop (𝓝 0)) (hw₁ : Tendsto (deriv w) atTop (𝓝 0))
    (hv₀ : IsBoundedUnder (· ≤ ·) atTop (norm ∘ v))
    (hv₁ : IsBoundedUnder (· ≤ ·) atTop (norm ∘ deriv v)) :
    W = 0 := by
  have h := (isBoundedUnder_le_mul_tendsto_zero hv₀ hw₁).sub
    (isBoundedUnder_le_mul_tendsto_zero hv₁ hw₀)
  rw [sub_zero] at h
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds h ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact (hW y hy).symm

/-- A function going to zero cannot have a nonzero limiting derivative.
Apply the mean value inequality to the error from the limiting slope on a unit interval. -/
private theorem limit_slope_eq_zero {f g : ℝ → ℂ} {c : ℂ}
    (hd : ∀ y : ℝ, 0 < y → HasDerivAt f (g y) y)
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 c)) :
    c = 0 := by
  by_contra hc
  have hpos : 0 < ‖c‖ / 4 := div_pos (norm_pos_iff.mpr hc) (by norm_num)
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and
    (((Metric.tendsto_nhds.mp hf) _ hpos).and ((Metric.tendsto_nhds.mp hg) _ hpos)))
  let F : ℝ → ℂ := fun x ↦ f x - x • c
  have hD (x : ℝ) (hx : x ∈ Ici a) :
      HasDerivWithinAt F (g x - c) (Ici a) x := by
    have H := (hd x (ha x hx).1).fun_sub ((hasDerivAt_id x).smul_const c)
    rw [one_smul] at H
    exact H.hasDerivWithinAt
  have hC (x : ℝ) (hx : x ∈ Ici a) : ‖g x - c‖ ≤ ‖c‖ / 4 := by
    rw [← dist_eq_norm]
    exact (ha x hx).2.2.le
  have ha1 : a ≤ a + 1 := le_add_of_nonneg_right zero_le_one
  have H := (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun x ↦ g x - c) hD hC (mem_Ici.mpr (le_refl a))
    (mem_Ici.mpr ha1)
  have he : F (a + 1) - F a = f (a + 1) - f a - c := by
    dsimp only [F]
    rw [add_smul, one_smul]
    abel
  rw [he, add_sub_cancel_left, norm_one, mul_one] at H
  have hsmall (x : ℝ) (hx : a ≤ x) : ‖f x‖ < ‖c‖ / 4 := by
    simpa only [dist_zero_right] using (ha x hx).2.1
  linarith only [hpos, H, hsmall a le_rfl, hsmall (a + 1) ha1, norm_sub_le (f (a + 1)) (f a),
    norm_le_norm_add_norm_sub (f (a + 1) - f a) c]

/-- Only decay of w is needed. The product v*w tends to zero while its derivative
is W + 2*v'*w and hence tends to W. No bound on w'' is required. -/
theorem wronskian_eq_zero_of_decay (hv : ODE p v) (hw : ODE p w)
    (hW : ∀ y : ℝ, 0 < y → v y * deriv w y - deriv v y * w y = W)
    (hw₀ : Tendsto w atTop (𝓝 0))
    (hv₀ : IsBoundedUnder (· ≤ ·) atTop (norm ∘ v))
    (hv₁ : IsBoundedUnder (· ≤ ·) atTop (norm ∘ deriv v)) :
    W = 0 := by
  have h := isBoundedUnder_le_mul_tendsto_zero hv₁ hw₀
  refine limit_slope_eq_zero (g := fun y ↦ W + (deriv v y * w y + deriv v y * w y))
    ?_ (isBoundedUnder_le_mul_tendsto_zero hv₀ hw₀) ?_
  · intro y hy
    rw [← hW y hy]
    convert (hv y hy).1.fun_mul (hw y hy).1 using 1
    ring
  · simpa only [zero_add, add_zero] using (h.add h).const_add W

/-- Pointwise vanishing, without choosing a value for the constant. -/
theorem wronskian_zero (hv : ODE p v) (hw : ODE p w)
    (hw₀ : Tendsto w atTop (𝓝 0))
    (hv₀ : IsBoundedUnder (· ≤ ·) atTop (norm ∘ v))
    (hv₁ : IsBoundedUnder (· ≤ ·) atTop (norm ∘ deriv v)) :
    ∀ y : ℝ, 0 < y → v y * deriv w y - deriv v y * w y = 0 := by
  obtain ⟨W, hW⟩ := wronskian hv hw
  exact fun y hy ↦ (hW y hy).trans (wronskian_eq_zero_of_decay hv hw hW hw₀ hv₀ hv₁)

end F20
end R9
end GoldbachBelowTwo.Hydra051.Independent
