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

namespace Slice
variable {a y : ℝ} {F : ℂ → ℂ} {n : ℤ}

theorem smooth (data : ModeData a F) (hy : 0 < y) :
    ContDiff ℝ ∞ (fun x => atXY F x y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hu : (↑x : ℂ) + (y:ℂ)*Complex.I ∈ R7.D18.U := by simpa [R7.D18.U] using hy
  have h : ContDiffOn ℝ ∞ F R7.D18.U := data.sm
  exact (h.contDiffAt (R7.D18.openU.mem_nhds hu)).comp x
    (show ContDiffAt ℝ ∞ (fun x:ℝ => (x:ℂ)+(y:ℂ)*Complex.I) x from Complex.ofRealCLM.contDiff.contDiffAt.add contDiffAt_const)

theorem equation (data : ModeData a F)
    (vert : ∀ y : ℝ, 0 < y → HasDerivAt (slice F n) (deriv (slice F n) y) y ∧
      HasDerivAt (deriv (slice F n))
        (∫ x in (0:ℝ)..1, deriv (deriv (atXY F x)) y * eAdd (-(n:ℝ)*x)) y)
    (hor : ∀ y : ℝ, 0 < y →
      (∫ x in (0:ℝ)..1, deriv (deriv (fun s => atXY F s y)) x * eAdd (-(n:ℝ)*x)) =
      - (frequency n : ℂ)^2 * slice F n y) :
    ODE (pot a n) (slice F n) := by
  intro y hy
  obtain ⟨hd,hv⟩ := vert y hy
  refine ⟨hd,?_⟩
  have h := smooth data hy
  have h' : ContDiff ℝ 2 (fun s => atXY F s y) := h.of_le (by simp)
  have d2 : Continuous (deriv (deriv (fun s => atXY F s y))) :=
    (show ContDiff ℝ 1 (deriv (fun s => atXY F s y)) from ContDiff.deriv' (n := (1:WithTop ℕ∞)) h').continuous_deriv (by norm_num)
  let x2 := deriv (deriv (fun s => atXY F s y))
  let c := -(a:ℂ)/(y:ℂ)^2
  let w := fun x:ℝ => eAdd (-(n:ℝ)*x)
  have hw : Continuous w := by unfold w eAdd; fun_prop
  have h1 := ((continuous_const (y:=c)).mul (h.continuous.mul hw)).intervalIntegrable (μ:=volume) (0:ℝ) 1
  have h2 := (d2.mul hw).intervalIntegrable (μ:=volume) (0:ℝ) 1
  change IntervalIntegrable (fun x => c * (atXY F x y * w x)) volume 0 1 at h1
  change IntervalIntegrable (fun x => x2 x * w x) volume 0 1 at h2
  have eq : (fun x:ℝ => deriv (deriv (atXY F x)) y * w x) =
      fun x => c * (atXY F x y * w x) - x2 x * w x := by
    funext x
    have z := (R7.D18.eigen_xy data.sm a).mp data.eig x y hy
    change -((y:ℂ)^2) * (x2 x + deriv (deriv (atXY F x)) y) = (a:ℂ)*atXY F x y at z
    have ny : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    unfold c
    field_simp
    linear_combination -(w x) * z
  change HasDerivAt _ (∫ x in (0:ℝ)..1, deriv (deriv (atXY F x)) y * w x) _ at hv
  rw [eq,intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul] at hv
  change HasDerivAt _ (c * slice F n y -
    (∫ x in (0:ℝ)..1, deriv (deriv (fun s => atXY F s y)) x * eAdd (-(n:ℝ)*x))) y at hv
  rw [hor y hy] at hv
  convert hv using 1
  unfold pot c
  ring
#print axioms equation
end Slice

end R9
end GoldbachBelowTwo.Hydra051.Independent
