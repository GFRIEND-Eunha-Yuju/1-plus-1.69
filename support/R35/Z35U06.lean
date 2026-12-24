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
namespace Lemma06
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A pointwise oscillation bound controls the distance to the unit-interval mean. -/
theorem norm_sub_mean_le {F : ℝ → ℂ} (h : Continuous F) {B : ℝ} {x : ℝ}
    (hd : ∀ y ∈ Icc (0 : ℝ) 1, ‖F x - F y‖ ≤ B) :
    ‖F x - (∫ y, F y ∂dx)‖ ≤ B := by
  have hi : Integrable F dx := by
    change IntegrableOn F (Ioc (0 : ℝ) 1) volume
    exact h.integrableOn_Ioc
  have hy : ∀ᵐ y ∂CollarR26.dx, y ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hb : ∀ᵐ y ∂CollarR26.dx, ‖F x - F y‖ ≤ B :=
    hy.mono fun y hmem ↦ hd y (Ioc_subset_Icc_self hmem)
  have bound := norm_integral_le_of_norm_le_const (f := fun y ↦ F x - F y) hb
  rw [integral_sub (integrable_const (F x)) hi, R27.Lemma03.mean_const,
    R27.LimitPairR27.real_one, mul_one] at bound
  exact bound

/-- For a zero mean the oscillation bound applies directly to the value. -/
theorem centered {F : ℝ → ℂ} (h : Continuous F) (hm : (∫ x, F x ∂dx) = 0)
    {B : ℝ} {x : ℝ} (hd : ∀ y ∈ Icc (0 : ℝ) 1, ‖F x - F y‖ ≤ B) :
    ‖F x‖ ≤ B := by
  simpa only [hm, sub_zero] using norm_sub_mean_le h hd

/-- For any mean its norm adds to the oscillation bound. -/
theorem norm_le_add_mean {F : ℝ → ℂ} (h : Continuous F) {B : ℝ} {x : ℝ}
    (hd : ∀ y ∈ Icc (0 : ℝ) 1, ‖F x - F y‖ ≤ B) :
    ‖F x‖ ≤ B + ‖∫ y, F y ∂dx‖ :=
  (norm_le_norm_sub_add _ _).trans (add_le_add (norm_sub_mean_le h hd) le_rfl)

#print axioms norm_sub_mean_le
#print axioms centered
#print axioms norm_le_add_mean

end Lemma06
end R35
end GoldbachBelowTwo.Hydra051.Independent
