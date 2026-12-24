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
namespace R22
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

namespace Piece06

/-- The half-open strip chooses the negative floor, including at integral real parts. -/
theorem T_zpow_re_mem_Ico_iff (z : ℍ) (k : ℤ) :
    (ModularGroup.T ^ k • z).re ∈ Ico (0 : ℝ) 1 ↔ k = -⌊z.re⌋ := by
  rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_re,
    ← Int.floor_eq_zero_iff, Int.floor_intCast_add]
  omega

/-- Each point has a unique integral translate in the unit strip. -/
theorem existsUnique_T_zpow_re_mem_Ico (z : ℍ) :
    ∃! k : ℤ, (ModularGroup.T ^ k • z).re ∈ Ico (0 : ℝ) 1 :=
  ⟨-⌊z.re⌋, (T_zpow_re_mem_Ico_iff z _).mpr rfl,
    fun k hk ↦ (T_zpow_re_mem_Ico_iff z k).mp hk⟩

/-- All integral translates preserve height. -/
theorem T_zpow_im (z : ℍ) (k : ℤ) : (ModularGroup.T ^ k • z).im = z.im := by
  rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_im]

/-- Integral translation as a measurable automorphism of the upper half-plane. -/
def T_zpow_equiv (k : ℤ) : ℍ ≃ᵐ ℍ :=
  MeasurableEquiv.smul (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ k))

@[simp] theorem T_zpow_equiv_apply (k : ℤ) (z : ℍ) :
    T_zpow_equiv k z = ModularGroup.T ^ k • z := rfl

/-- Hyperbolic volume is invariant under the measurable translation equivalence. -/
theorem T_zpow_equiv_measurePreserving (k : ℤ) :
    MeasurePreserving (T_zpow_equiv k) volume volume :=
  MeasureTheory.measurePreserving_smul
    (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ k)) (volume : Measure ℍ)

/-- The same invariance in the unbundled modular action. -/
theorem T_zpow_measurePreserving (k : ℤ) :
    MeasurePreserving (fun z : ℍ ↦ ModularGroup.T ^ k • z) volume volume :=
  T_zpow_equiv_measurePreserving k

#print axioms existsUnique_T_zpow_re_mem_Ico
#print axioms T_zpow_im
#print axioms T_zpow_equiv_apply
#print axioms T_zpow_equiv_measurePreserving
#print axioms T_zpow_measurePreserving

end Piece06
end R22
end GoldbachBelowTwo.Hydra051.Independent
