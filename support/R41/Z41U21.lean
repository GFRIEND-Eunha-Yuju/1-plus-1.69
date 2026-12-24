import PublishedR40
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
namespace R41
open R40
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
namespace Lemma21
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Vanishing tails determine an integrable function almost everywhere on the positive ray. -/
theorem final_zero (f : ℝ → ℂ) (hi : IntegrableOn f (Ioi 0))
    (h : ∀ y : ℝ, 0 < y → (∫ x in Ioi y, f x) = 0) :
    ∀ᵐ y ∂volume.restrict (Ioi 0), f y = 0 := by
  have hint (n : ℕ) : IntervalIntegrable f volume 0 n :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).2
      (hi.mono_set Ioc_subset_Ioi_self)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr (fun n : ℕ ↦ (hint n).ae_hasDerivAt_integral)] with y hy
  intro hypos
  change 0 < y at hypos
  obtain ⟨n, hn⟩ := exists_nat_gt y
  have hd := hy n (mem_uIcc_of_le hypos.le hn.le) 0 left_mem_uIcc
  apply hd.unique
  refine (hasDerivAt_const y (∫ t in Ioi (0 : ℝ), f t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hypos] with z hz
  change 0 < z at hz
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hi hz.le, h z hz, sub_zero]

#print axioms final_zero

/-- Tails of an integrable function vary continuously at every positive endpoint. -/
theorem cont (f : ℝ → ℂ) (hi : IntegrableOn f (Ioi 0)) (x : ℝ) (hx : 0 < x) :
    ContinuousAt (fun y ↦ ∫ t in Ioi y, f t) x :=
  hi.continuousOn_Ici_primitive_Ioi.continuousAt (Ici_mem_nhds hx)

#print axioms cont

end Lemma21
end R41
end GoldbachBelowTwo.Hydra051.Independent
