import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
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
namespace R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Jacobian19


open Real
def lower (r w : ℝ) := r^2/(4*w)
def freq (r w : ℝ) := (w - lower r w)/(2*Real.pi)
def jac (r w : ℝ) := (w + lower r w)/(2*Real.pi*w)

theorem mono (r : ℝ) : StrictMonoOn (freq r) (Ioi 0) := by
  intro x hx y hy hxy
  have v : r^2 / (4*y) ≤ r^2 / (4*x) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by change (0:ℝ) < x at hx; positivity)
      (by linarith only [hxy])
  unfold freq lower
  exact div_lt_div_of_pos_right (by linarith only [hxy,v]) (by positivity)

theorem onto {r : ℝ} (hr : 0 < r) : freq r '' Ioi 0 = univ := by
  ext ξ
  refine iff_of_true ?_ (mem_univ _)
  let d := 2*Real.pi*ξ
  let s := Real.sqrt (d^2+r^2)
  have h : s^2 = d^2+r^2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hd : -d < s := by nlinarith [sq_pos_of_pos hr]
  let w := (s+d)/2
  have hw : 0 < w := by unfold w; linarith
  refine ⟨w,hw,?_⟩
  have eq : w - lower r w = d := by
    apply sub_eq_iff_eq_add.mpr
    rw [lower,add_comm,← sub_eq_iff_eq_add,eq_div_iff (by positivity)]
    unfold w
    nlinarith
  rw [freq,eq]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem diff (r : ℝ) (w : ℝ) (hw : 0 < w) : HasDerivAt (freq r) (jac r w) w := by
  have H := ((hasDerivAt_id' w).sub ((hasDerivAt_const w (r^2)).div
    ((hasDerivAt_id' w).const_mul 4) (by positivity))).div_const (2*Real.pi)
  convert H using 1 <;> try rfl
  unfold jac lower
  field_simp
  ring

theorem change_var {r : ℝ} (hr : 0 < r) (P : ℝ → ℂ) :
    (∫ w in Ioi (0:ℝ), (jac r w : ℂ) * P (freq r w)) = ∫ t, P t := by
  have p := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Ioi (0:ℝ))
    measurableSet_Ioi (fun w hw => (diff r w hw).hasDerivWithinAt)
    (mono r).injOn P
  rw [onto hr, setIntegral_univ] at p
  refine Eq.trans ?_ p.symm
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w hw
  have v : 0 < w := hw
  have pos : 0 < jac r w := by unfold jac lower; positivity
  change (jac r w : ℂ) * P (freq r w) = |jac r w| • P (freq r w)
  rw [abs_of_pos pos,Complex.real_smul]

#print axioms change_var

end Jacobian19
end R19
end GoldbachBelowTwo.Hydra051.Independent
