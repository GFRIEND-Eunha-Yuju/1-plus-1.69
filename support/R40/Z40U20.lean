import PublishedR39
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
namespace R40
open R39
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
namespace Lemma20
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The mass deficit at an a.e. midpoint is a quarter of the squared L² distance. -/
theorem mass_average {q : ℕ} [NeZero q] (U V Z : ℍ → ℂ)
    (hu : MemLp U 2 (areaAt q)) (hv : MemLp V 2 (areaAt q)) (hz : MemLp Z 2 (areaAt q))
    (he : ∀ᵐ z ∂areaAt q, Z z = (U z + V z) / 2) :
    (Parse23.mass q U + Parse23.mass q V) / 2 - Parse23.mass q Z =
      (∫ z, ‖U z - V z‖ ^ 2 ∂areaAt q) / 4 := by
  have hi : Integrable (fun z ↦ (‖U z‖ ^ 2 + ‖V z‖ ^ 2) / 2) (areaAt q) :=
    (hu.norm.integrable_sq.add hv.norm.integrable_sq).div_const 2
  unfold Parse23.mass
  rw [← integral_add hu.norm.integrable_sq hv.norm.integrable_sq, ← integral_div,
    ← integral_sub hi hz.norm.integrable_sq, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [he] with z h
  rw [h, norm_div, Complex.norm_two]
  linarith only [parallelogram_law_with_norm ℂ (U z) (V z)]

/-- Equality in the midpoint mass bound characterizes a.e. equality of the endpoints. -/
theorem mass_average_eq_iff {q : ℕ} [NeZero q] (U V Z : ℍ → ℂ)
    (hu : MemLp U 2 (areaAt q)) (hv : MemLp V 2 (areaAt q)) (hz : MemLp Z 2 (areaAt q))
    (he : ∀ᵐ z ∂areaAt q, Z z = (U z + V z) / 2) :
    (Parse23.mass q U + Parse23.mass q V) / 2 = Parse23.mass q Z ↔ U =ᵐ[areaAt q] V := by
  -- Pair the difference with zero so the pairing and both comparison bounds are automatic.
  have hd := (R38.Lemma20.distance_zero (q := q) (U - V) 0 (hu.sub hv) MemLp.zero
    (s := 0) (by simp) (by simp [Parse23.mass])
    (integral_nonneg fun z ↦ sq_nonneg _)).2
  rw [← sub_eq_zero, mass_average U V Z hu hv hz he, div_eq_iff (by norm_num : (4 : ℝ) ≠ 0),
    zero_mul]
  change Parse23.mass q (U - V) = 0 ↔ _
  rw [eq_comm, hd]
  apply eventually_congr
  exact Eventually.of_forall fun z ↦
    (eq_comm.trans sub_eq_zero : (0 : ℂ) = U z - V z ↔ U z = V z)

#print axioms mass_average
#print axioms mass_average_eq_iff

end Lemma20
end R40
end GoldbachBelowTwo.Hydra051.Independent
