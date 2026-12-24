import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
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
namespace R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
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
namespace Lemma14
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The two real coordinates of the transformed row v M. -/
def rowA (M : SL2R) (v : ℤ × ℤ) : ℝ := v.1 * M 0 0 + v.2 * M 1 0
def rowB (M : SL2R) (v : ℤ × ℤ) : ℝ := v.1 * M 0 1 + v.2 * M 1 1

/-- The Möbius denominator cancels between the norm square and the height. -/
theorem form_smul (M : SL2R) (z : ℍ) (v : ℤ × ℤ) :
    ThetaBase60.form (M • z) v =
      Complex.normSq ((rowA M v : ℂ) * z + (rowB M v : ℂ)) / z.im := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ M
  let d := UpperHalfPlane.denom g z
  have hd : d ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  have hd' : d = (M 1 0 : ℂ) * z + (M 1 1 : ℂ) := rfl
  have him : (M • z).im = z.im / Complex.normSq d := by
    change (g • z).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    simp [d, g]
  have hact : (↑(M • z) : ℂ) = ((M 0 0 : ℂ) * z + (M 0 1 : ℂ)) / d :=
    UpperHalfPlane.coe_specialLinearGroup_apply M z
  have hrow : (v.1 : ℂ) * ↑(M • z) + v.2 =
      ((rowA M v : ℂ) * z + (rowB M v : ℂ)) / d := by
    rw [hact, eq_div_iff hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd, hd']
    unfold rowA rowB
    push_cast
    ring
  rw [ThetaBase60.form, ← Complex.normSq_eq_norm_sq, hrow, Complex.normSq_div, him]
  exact div_div_div_cancel_right₀ (Complex.normSq_pos.mpr hd).ne' _ _

#print axioms form_smul

theorem form_hpt (M : SL2R) (x Y : ℝ) (hY : 0 < Y) (v : ℤ × ℤ) :
    ThetaBase60.form (M • hpt x Y hY) v =
      ((rowA M v * x + rowB M v)^2 + (rowA M v * Y)^2) / Y := by
  rw [form_smul]
  have hy : (hpt x Y hY).im = Y := by
    change ((x : ℂ) + (Y : ℂ) * Complex.I).im = Y
    simp
  rw [hy]
  change Complex.normSq ((rowA M v : ℂ) * ((x : ℂ) + (Y : ℂ) * Complex.I) +
    (rowB M v : ℂ)) / Y = _
  simp [Complex.normSq_apply, pow_two]

#print axioms form_hpt

/-- Compare the two heights using the nonnegative squares separately. -/
theorem compare (M : SL2R) (x u : ℝ) (hu : 0 ≤ u) (v : ℤ × ℤ) :
    let z := fun w : ℝ => M • hpt x (Real.exp w) (Real.exp_pos w)
    ThetaBase60.form (z 0) v ≤ Real.exp u * ThetaBase60.form (z u) v ∧
    ThetaBase60.form (z u) v ≤ Real.exp u * ThetaBase60.form (z 0) v := by
  dsimp only
  rw [form_hpt, form_hpt, Real.exp_zero, mul_one, div_one]
  have hY := Real.exp_pos u
  have hsq : 1 ≤ (Real.exp u)^2 := one_le_pow₀ (Real.one_le_exp hu)
  constructor
  · rw [mul_div_cancel₀ _ hY.ne', mul_pow]
    exact add_le_add_right (le_mul_of_one_le_right (sq_nonneg _) hsq) _
  · rw [div_le_iff₀ hY, mul_pow]
    calc
      _ ≤ (rowA M v * x + rowB M v)^2 * (Real.exp u)^2 +
          (rowA M v)^2 * (Real.exp u)^2 :=
        add_le_add_left (le_mul_of_one_le_right (sq_nonneg _) hsq) _
      _ = _ := by ring

#print axioms compare

end Lemma14
end R35
end GoldbachBelowTwo.Hydra051.Independent
