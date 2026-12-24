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
namespace R36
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
namespace Lemma01
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Integrated polarization for an arbitrary complex coefficient on an arbitrary measure space. -/
theorem space {α : Type} [MeasurableSpace α] {μ : Measure α} {X Y : α → ℂ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (c : ℂ) :
    (∫ z, ‖X z + conj c * Y z‖ ^ 2 ∂μ) =
      (∫ z, ‖X z‖ ^ 2 ∂μ) + ‖c‖ ^ 2 * (∫ z, ‖Y z‖ ^ 2 ∂μ) +
        2 * (c * (∫ z, X z * conj (Y z) ∂μ)).re := by
  have hXX : Integrable (fun z ↦ ‖X z‖ ^ 2) μ := hX.norm.integrable_sq
  have hYY : Integrable (fun z ↦ ‖Y z‖ ^ 2) μ := hY.norm.integrable_sq
  have hScaled : Integrable (fun z ↦ ‖c‖ ^ 2 * ‖Y z‖ ^ 2) μ := hYY.const_mul (‖c‖ ^ 2)
  have hSum : Integrable (fun z ↦ ‖X z‖ ^ 2 + ‖c‖ ^ 2 * ‖Y z‖ ^ 2) μ := hXX.add hScaled
  have hXY : Integrable (fun z ↦ c * (X z * conj (Y z))) μ :=
    (hX.integrable_mul hY.star).const_mul c
  have hRe : Integrable (fun z ↦ (c * (X z * conj (Y z))).re) μ := hXY.re
  have hInt : (∫ z, (c * (X z * conj (Y z))).re ∂μ) =
      (∫ z, c * (X z * conj (Y z)) ∂μ).re := integral_re hXY
  calc
    _ = ∫ z, (‖X z‖ ^ 2 + ‖c‖ ^ 2 * ‖Y z‖ ^ 2) +
          2 * (c * (X z * conj (Y z))).re ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, mul_pow, map_mul,
        starRingEnd_self_apply, mul_left_comm (X z) c]
    _ = _ := by
      rw [integral_add hSum (hRe.const_mul 2), integral_add hXX hScaled,
        integral_const_mul (‖c‖ ^ 2), integral_const_mul (2 : ℝ), hInt, integral_const_mul c]

#print axioms space

end Lemma01
end R36
end GoldbachBelowTwo.Hydra051.Independent
