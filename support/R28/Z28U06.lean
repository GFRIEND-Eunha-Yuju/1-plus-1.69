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
namespace Lemma06

theorem mean_der (F V : ℝ → ℝ → ℂ)
    (hF : Continuous (Function.uncurry F)) (hV : Continuous (Function.uncurry V))
    (hd : ∀ u x, HasDerivAt (fun y => F y x) (V u x) u) (u : ℝ) :
    HasDerivAt (fun y => ∫ x, F y x ∂R26.CollarR26.dx)
      (∫ x, V u x ∂R26.CollarR26.dx) u := by
  have hslice (y : ℝ) : Continuous (fun x : ℝ => (y, x)) :=
    continuous_const.prodMk continuous_id
  have hFc (y : ℝ) : Continuous (F y) := hF.comp (hslice y)
  have hVc : Continuous (V u) := hV.comp (hslice u)
  have hFi : IntegrableOn (F u) (Ioc 0 1) volume := (hFc u).integrableOn_Ioc
  let J := Icc (u - 1) (u + 1)
  have hJ : J ∈ 𝓝 u := Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_one u)
  have hK : IsCompact (J ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hV.continuousOn
  have hb : ∀ᵐ x ∂R26.CollarR26.dx, ∀ y ∈ J, ‖V y x‖ ≤ C := by
    unfold R26.CollarR26.dx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact fun y hy => hC (y, x) ⟨hy, Ioc_subset_Icc_self hx⟩
  let : IsFiniteMeasure R26.CollarR26.dx := R26.CollarR26.finite_x
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := R26.CollarR26.dx) (F := F) (F' := V) (bound := fun _ => C) hJ
    (Eventually.of_forall fun y => (hFc y).aestronglyMeasurable) hFi
    hVc.aestronglyMeasurable hb (integrable_const C)
    (Eventually.of_forall fun x y _ => hd y x)).2

#print axioms mean_der

end Lemma06
end R28
end GoldbachBelowTwo.Hydra051.Independent
