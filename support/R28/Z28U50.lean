import DeriveR28
import C3Green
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
namespace R28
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
namespace Lemma50
open PlaneR28

/-- The averages over shrinking right intervals converge to the integrand at the left endpoint. -/
theorem thin (f : ℝ → ℂ) (hf : Continuous f) (u : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℂ) + 1) * ∫ t in u..(u + 1 / ((n : ℝ) + 1)), f t)
      atTop (𝓝 (f u)) := by
  have hd : HasDerivAt (fun x ↦ ∫ t in u..x, f t) (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable u u)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hstep : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)
  simpa only [Function.comp_def, intervalIntegral.integral_same, sub_zero, one_div, inv_inv,
    Complex.real_smul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
    hd.tendsto_slope_zero_right.comp hstep

#print axioms thin

end Lemma50
end R28
end GoldbachBelowTwo.Hydra051.Independent
