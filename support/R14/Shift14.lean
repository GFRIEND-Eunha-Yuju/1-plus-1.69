import K04
import K05
import Printed13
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Vertical
open BesselPort214.Ord.T17Paper (formula formula_zero extend_K)
variable {t X Y x : ℝ} {f : ℝ → ℂ}

def shift (t u : ℝ) := (u:ℂ) + K04.a t * Complex.I
def phase (t u : ℝ) := Complex.exp (2 * Complex.I * (t:ℂ) * shift t u)
def rate (t u : ℝ) := Complex.cosh (shift t u)
def scale (t : ℝ) := Real.exp (-2*t*K04.a t)

theorem phase_norm (t u : ℝ) : ‖phase t u‖ = scale t := by
  simpa [K04.F,phase,shift,scale] using K04.norm_F 0 t u (K04.a t)

theorem factor (x t u : ℝ) : K04.F x t (shift t u) =
    phase t u * Complex.exp (-(x:ℂ) * rate t u) := by
  simp only [K04.F,phase,rate,neg_mul,← Complex.exp_add,sub_eq_add_neg]

theorem cos_pos (ht : 1 < t) : 0 < Real.cos (K04.a t) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [K04.a_pos ht,Real.pi_pos], K04.a_lt_pi_div_two ht⟩

theorem decay (ht : 1 < t) (hx : 0 < X) {y : ℝ} (hy : y ∈ Icc 0 (K04.a t))
    (h : X ≤ x) (u : ℝ) :
    ‖K04.F x t ((u:ℂ) + y * Complex.I)‖ ≤ Real.exp (-(X * Real.cos (K04.a t)) * Real.cosh u) := by
  rw [K04.norm_F,Real.exp_le_exp]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hy.1
    (by linarith [K04.a_lt_pi_div_two ht,Real.pi_pos] : K04.a t ≤ Real.pi) hy.2
  have m := mul_le_mul h hc (cos_pos ht).le (hx.le.trans h)
  have v := mul_le_mul_of_nonneg_right m (Real.cosh_pos u).le
  nlinarith [mul_nonneg (by linarith : 0 ≤ t) hy.1]

theorem entire (x t : ℝ) : Differentiable ℂ (K04.F x t) := by
  unfold K04.F
  fun_prop

theorem shifted (ht : 1 < t) (hx : 0 < x) :
    Integrable (fun u : ℝ => K04.F x t (shift t u)) := by
  refine (K05.decays (mul_pos hx (cos_pos ht))).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    exact (entire x t).continuous.comp (show Continuous (shift t) by unfold shift; fun_prop)
  · exact Eventually.of_forall (decay ht hx ⟨(K04.a_pos ht).le, le_rfl⟩ le_rfl)

#print axioms phase_norm
#print axioms factor
#print axioms decay
#print axioms shifted
end Vertical
end R14
end GoldbachBelowTwo.Hydra051.Independent
