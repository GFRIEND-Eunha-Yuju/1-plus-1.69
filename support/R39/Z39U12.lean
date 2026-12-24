import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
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
namespace R39
open R38
open R37
open R36
open R35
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
namespace Lemma12
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A locally integrable function on the positive ray is determined by smooth tests there. -/
theorem distribution_zero (u : ℝ → ℂ) (hi : LocallyIntegrableOn u (Ioi 0) volume)
    (h : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 0 →
      (∫ y in Ioi (0 : ℝ), g y • u y) = 0) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), u y = 0 := by
  have hi' : LocallyIntegrableOn u (Ioi 0) (volume.restrict (Ioi (0 : ℝ))) :=
    hi.mono_measure Measure.restrict_le_self
  filter_upwards [isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi' h,
    ae_restrict_mem measurableSet_Ioi] with y hy hypos
  exact hy hypos

#print axioms distribution_zero

/-- Cancel the square-root weight and denominator almost everywhere on the positive ray. -/
theorem ae_zero_of_weighted_zero (v : ℝ → ℂ)
    (h : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), v y * (Real.sqrt y : ℂ) / (y : ℂ) ^ 2 = 0) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), v y = 0 := by
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with y hz hy
  have hp : 0 < y := hy
  have hden : (y : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hp.ne')
  have hs : (Real.sqrt y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'
  have hmul := (div_eq_iff hden).mp hz
  rw [zero_mul] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right hs

#print axioms ae_zero_of_weighted_zero

/-- Vanishing of all smooth tests against the weighted function forces the original to vanish. -/
theorem distribution_zero_weighted (v : ℝ → ℂ)
    (hi : LocallyIntegrableOn (fun y : ℝ ↦ v y * (Real.sqrt y : ℂ) / (y : ℂ) ^ 2)
      (Ioi 0) volume)
    (h : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 0 →
      (∫ y in Ioi (0 : ℝ), g y • (v y * (Real.sqrt y : ℂ) / (y : ℂ) ^ 2)) = 0) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), v y = 0 :=
  ae_zero_of_weighted_zero v (distribution_zero _ hi h)

#print axioms distribution_zero_weighted

end Lemma12
end R39
end GoldbachBelowTwo.Hydra051.Independent
