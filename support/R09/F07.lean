import Wave9
import Finish8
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

namespace F07

/-- Real differential evaluated along the vertical coordinate. -/
private def dy (G : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ G z Complex.I

variable {G : ℂ → ℂ} {y : ℝ}

private theorem smooth_dy (h : ContDiffOn ℝ ∞ G D18.U) :
    ContDiffOn ℝ ∞ (dy G) D18.U :=
  (h.fderiv_of_isOpen D18.openU (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem line_deriv (h : ContDiffOn ℝ ∞ G D18.U) (x : ℝ) (hy : 0 < y) :
    HasDerivAt (atXY G x) (atXY (dy G) x y) y := by
  have hz : D18.xy x y ∈ D18.U := by simpa [D18.U, D18.xy] using hy
  have hr : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := by
    simpa using (hasDerivAt_id' y).ofReal_comp
  have hv : HasDerivAt (D18.xy x) Complex.I y := by
    simpa only [one_mul] using! (hr.mul_const Complex.I).const_add (x : ℂ)
  exact ((h.contDiffAt (D18.openU.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt y hv

private theorem continuous_row (h : ContDiffOn ℝ ∞ G D18.U) (n : ℤ) (hy : 0 < y) :
    Continuous (fun x : ℝ ↦ atXY G x y * eAdd (-(n : ℝ) * x)) := by
  have hc : Continuous (fun x : ℝ ↦ atXY G x y) :=
    ((D18.smooth_xy G).mp h).continuousOn.comp_continuous
      (f := fun x : ℝ ↦ (x, y)) (by fun_prop) (fun _ ↦ hy)
  exact hc.mul (by unfold eAdd; fun_prop)

/-- A compact rectangle around the height supplies a uniform bound in the integral. -/
private theorem slice_deriv (h : ContDiffOn ℝ ∞ G D18.U) (n : ℤ) (hy : 0 < y) :
    HasDerivAt (slice G n) (slice (dy G) n y) y := by
  let s := Icc (y / 2) (y + 1)
  have hs : s ∈ 𝓝 y := Icc_mem_nhds (by linarith) (by linarith)
  have pos : ∀ t ∈ s, 0 < t := fun _ ht ↦ lt_of_lt_of_le (half_pos hy) ht.1
  have hd := smooth_dy h
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ atXY (dy G) p.1 p.2)
      (uIcc (0 : ℝ) 1 ×ˢ s) :=
    ((D18.smooth_xy (dy G)).mp hd).continuousOn.mono fun p hp ↦ pos p.2 hp.2
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (bound := fun _ ↦ C)
    (F := fun t x ↦ atXY G x t * eAdd (-(n : ℝ) * x))
    (F' := fun t x ↦ atXY (dy G) x t * eAdd (-(n : ℝ) * x))
    hs ?_ ((continuous_row h n hy).intervalIntegrable _ _)
    (continuous_row hd n hy).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with t ht
    exact (continuous_row h n (pos t ht)).aestronglyMeasurable
  · refine Eventually.of_forall fun x hx t ht ↦ ?_
    rw [norm_mul, Kl.norm_eAdd, mul_one]
    exact hC (x, t) ⟨uIoc_subset_uIcc hx, ht⟩
  · exact Eventually.of_forall fun x _ t ht ↦ (line_deriv h x (pos t ht)).mul_const _

/-- Both vertical differentiations of the Fourier slice at every positive height. -/
theorem vertical {a : ℝ} {F : ℂ → ℂ} (h : ModeData a F) (n : ℤ) :
    ∀ y : ℝ, 0 < y →
      HasDerivAt (slice F n) (deriv (slice F n) y) y ∧
      HasDerivAt (deriv (slice F n))
        (∫ x in (0 : ℝ)..1, deriv (deriv (atXY F x)) y * eAdd (-(n : ℝ) * x)) y := by
  intro y hy
  have hs := h.toSmoothEigen.sm
  have hd := smooth_dy hs
  refine ⟨(slice_deriv hs n hy).differentiableAt.hasDerivAt, ?_⟩
  have he : deriv (slice F n) =ᶠ[𝓝 y] slice (dy F) n := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact (slice_deriv hs n ht).deriv
  have h2 (x : ℝ) : deriv (deriv (atXY F x)) y = atXY (dy (dy F)) x y := by
    apply HasDerivAt.deriv
    apply (line_deriv hd x hy).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact (line_deriv hs x ht).deriv
  simp_rw [h2]
  exact (slice_deriv hd n hy).congr_of_eventuallyEq he

#print axioms vertical

end F07
end R9
end GoldbachBelowTwo.Hydra051.Independent
