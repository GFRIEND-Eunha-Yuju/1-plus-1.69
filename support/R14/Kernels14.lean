import Move14
import J14Bounds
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

theorem match_kernel (hx : 0 < X) (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 1 < t) :
    formula 0 true f t =
      (4 * Complex.cosh (Real.pi*t) : ℂ) * ∫ u : ℝ, piece f t u := by
  rw [formula_zero]
  change checkK f t = _
  rw [← (bundle hx hf ht).2,checkK]
  rw [← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  ring

theorem real_neg (hy : 0 < Y) (hxy : Y ≤ X)
    (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 1 < t) :
    ‖formula 0 true f t‖ ≤ (2560 * Real.exp 1) * ((1+|Real.log Y|)/(1+Y)) := by
  have hx := hy.trans_le hxy
  rw [match_kernel hx hf ht,norm_mul,norm_mul,Complex.norm_ofNat,
    ← Complex.ofReal_mul,← Complex.ofReal_cosh,Complex.norm_of_nonneg (Real.cosh_pos _).le]
  have r := weight ht f (bundle hx hf ht).1 hy hxy hf
  refine (mul_le_mul_of_nonneg_left r (by positivity)).trans ?_
  have a : Real.cosh (Real.pi * t) * scale t ≤ Real.exp 1 := K04.cosh_mul_exp_le ht
  apply le_trans (b:= (2560 * (Real.cosh (Real.pi*t) * scale t)) * ((1+|Real.log Y|)/(1+Y)))
  · exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num)) (by positivity)

#print axioms match_kernel
#print axioms real_neg
end Vertical

namespace Proven
theorem remaining : Strip.Remaining := by
  refine ⟨1,max 33600 (2560 * Real.exp 1),?_⟩
  intro b X Y hx hy d f hf t ht hu _ _
  have hxy : Y ≤ X := by linarith
  cases b
  · exact (Ray.real_pos hy hxy hf ht hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (Vertical.real_neg hy hxy hf ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem estimates : R10.Journal.Kernels := Strip.kernels_iff.mpr remaining

theorem topa : Topa24 := R10.Journal.kernels.mp estimates

theorem second : Audit235.Printed2 false ∧ Audit235.Printed2 true :=
  ⟨topa.1,topa.2.1⟩

#print axioms remaining
#print axioms estimates
#print axioms topa
#print axioms second
end Proven
end R14
end GoldbachBelowTwo.Hydra051.Independent
