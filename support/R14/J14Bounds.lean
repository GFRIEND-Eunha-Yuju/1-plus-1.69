import Slope14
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

namespace Ray
open Z216.Fold.Print.T17.LocalJ (coeff)
open BesselPort214.Ord.T17Paper (formula formula_zero extend_J)
variable {x t X Y : ℝ} {f : ℝ → ℂ}

theorem real_pos (hy : 0 < Y) (hxy : Y ≤ X)
    (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 1 < t)
    (hu : t ≤ 16 * max X (X / Y)) :
    ‖formula 0 false f t‖ ≤ 33600 * ((1+|Real.log Y|)/(1+Y)) := by
  obtain ⟨W,he,hv,hw⟩ := bounded ht.le
  rcases le_total Y 1 with h|h
  · have e := J17.formula_of_pointwise (hy.trans_le hxy) hf (t := t) (A := 24)
      (fun x hx => hv x ((hy.trans_le hxy).trans_le hx.1))
    refine e.trans ?_
    have p : 1/2 ≤ (1+|Real.log Y|)/(1+Y) :=
      div_le_div₀ (by positivity) (by linarith [abs_nonneg (Real.log Y)]) (by positivity) (by linarith)
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have e := div_le_self (hy.trans_le hxy).le h
  rw [max_eq_left e] at hu
  rw [formula_zero]
  change ‖tildeJ f t‖ ≤ _
  rw [← extend_J f, ← Green75.applyJ]
  refine (J17.once (by norm_num : (0:ℝ) ≤ 800) hy hxy (hf.extend24 (hy.trans_le hxy))
    he (fun x hx => hw x (h.trans (hxy.trans hx)) (hu.trans (by linarith)))).trans ?_
  have hq : 1/(2*Y) ≤ (1+|Real.log Y|)/(1+Y) :=
    div_le_div₀ (by positivity) (by linarith [abs_nonneg (Real.log Y)]) (by positivity) (by linarith)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 33600))
  ring

#print axioms real_pos
end Ray
end R14
end GoldbachBelowTwo.Hydra051.Independent
