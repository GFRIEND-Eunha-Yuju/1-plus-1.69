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
namespace Lemma09
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

private theorem weighted_prod (f : ℍ → ℂ) (hi : IntegrableOn f Measure22.strip) :
    Integrable (fun p : ℝ × ℝ => f (Strip22.point p.1 p.2) / (p.2 : ℂ) ^ 2)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hk := (Piece11.strip_integrableOn_iff f).mp hi
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hk
  exact hk

theorem slice_int (f : ℍ → ℂ) (hi : IntegrableOn f Measure22.strip) :
    IntegrableOn (fun y => (∫ x in Ico (0 : ℝ) 1, f (Strip22.point x y)) / (y : ℂ) ^ 2)
      (Ioi (0 : ℝ)) := by
  refine (weighted_prod f hi).integral_prod_right.congr ?_
  filter_upwards with y
  rw [← integral_div]

theorem slice_ae (f : ℍ → ℂ) (hi : IntegrableOn f Measure22.strip) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      IntegrableOn (fun x => f (Strip22.point x y)) (Ico (0 : ℝ) 1) := by
  filter_upwards [(weighted_prod f hi).prod_left_ae, ae_restrict_mem measurableSet_Ioi]
    with y hk hy
  have hy0 : (y : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (mem_Ioi.mp hy)))
  refine (hk.mul_const ((y : ℂ) ^ 2)).congr ?_
  filter_upwards with x
  exact div_mul_cancel₀ (f (Strip22.point x y)) hy0

#print axioms slice_int
#print axioms slice_ae

end Lemma09
end R39
end GoldbachBelowTwo.Hydra051.Independent
