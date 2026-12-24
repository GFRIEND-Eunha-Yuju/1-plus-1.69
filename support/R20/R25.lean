import OrbitSum19
import Common19
import Read19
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
namespace R20
open R19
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

namespace R25

/-- The geometric logarithmic coordinate transports dw/w on the positive axis to dt. -/
theorem change_var (r : ℝ) (hr : 0 < r) (F : ℝ → ℂ) :
    (∫ w in Set.Ioi (0 : ℝ),
      F ((1 / 2 : ℝ) * Real.log (w / R19.Jacobian19.lower r w)) / (w : ℂ)) =
      ∫ t : ℝ, F t := by
  let φ : ℝ → ℝ := fun w ↦ Real.log (2 * w / r)
  have hmono : MonotoneOn φ (Ioi 0) := by
    intro x hx y _ hxy
    have hx' : 0 < x := hx
    exact Real.log_le_log (by positivity : 0 < 2 * x / r)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by norm_num)) hr.le)
  have hderiv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (1 / w) (Ioi 0) w := by
    intro w hw
    have hw' : 0 < w := hw
    have hd := (((hasDerivAt_id' w).const_mul 2).div_const r).log
      (by positivity : 2 * w / r ≠ 0)
    rw [show 1 / w = (2 * 1 / r) / (2 * w / r) by field_simp]
    exact hd.hasDerivWithinAt
  have himage : φ '' Ioi 0 = univ := by
    refine Set.eq_univ_of_forall fun t ↦ ?_
    refine ⟨r * Real.exp t / 2, mem_Ioi.mpr (by positivity), ?_⟩
    dsimp [φ]
    rw [show 2 * (r * Real.exp t / 2) / r = Real.exp t by field_simp, Real.log_exp]
  have h := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi hderiv hmono F
  rw [himage, setIntegral_univ] at h
  refine Eq.trans ?_ h.symm
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w hw
  have hw' : 0 < w := hw
  have heq : (1 / 2 : ℝ) * Real.log (w / R19.Jacobian19.lower r w) = φ w := by
    have hs : w / R19.Jacobian19.lower r w = (2 * w / r) ^ 2 := by
      unfold R19.Jacobian19.lower
      field_simp
      ring
    rw [hs, Real.log_pow]
    dsimp [φ]
    ring
  change F ((1 / 2 : ℝ) * Real.log (w / R19.Jacobian19.lower r w)) / (w : ℂ) =
    (1 / w : ℝ) • F (φ w)
  rw [heq, Complex.real_smul, one_div, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

/-- The normalized Bruhat weight has geometric mass one. -/
theorem mass (r : ℝ) (hr : 0 < r) :
    (∫ w in Set.Ioi (0 : ℝ),
      R17.N12.η ((1 / 2 : ℝ) * Real.log (w / R19.Jacobian19.lower r w)) / (w : ℂ)) = 1 :=
  (change_var r hr R17.N12.η).trans R17.Bruhat.mass

#print axioms change_var
#print axioms mass

end R25
end R20
end GoldbachBelowTwo.Hydra051.Independent
