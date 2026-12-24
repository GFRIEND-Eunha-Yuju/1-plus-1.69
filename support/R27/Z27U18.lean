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
namespace R27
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

namespace Lemma18

/-- The exponential cusp density has finite mass on any finite family of positive rays. -/
theorem finite_tail {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] :
    IsFiniteMeasure ((Measure.count.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity
      (fun p : ι × ℝ ↦ ENNReal.ofReal (2 * Real.pi * Real.exp (-2 * Real.pi * p.2)))) := by
  have hexp : Integrable (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_mul_Ioi (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) 0
  have h := (hexp.const_mul (2 * Real.pi)).comp_snd (Measure.count : Measure ι)
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lt_top_iff_ne_top]
  refine (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable ?_).2 h
  exact Eventually.of_forall fun p ↦
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (Real.exp_pos _).le

#print axioms finite_tail

end Lemma18
end R27
end GoldbachBelowTwo.Hydra051.Independent
