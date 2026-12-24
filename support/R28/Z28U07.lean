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
namespace Lemma07

/-- Differentiate the squared norm on the collar using a uniform bound on
the derivative over a compact rectangle around the parameter. -/
theorem energy_der {F V : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F)) (hV : Continuous (Function.uncurry V))
    (hder : ∀ u x, HasDerivAt (fun y => F y x) (V u x) u) (u : ℝ) :
    HasDerivAt (fun y => ∫ x, ‖F y x‖ ^ 2 ∂R26.CollarR26.dx)
      (∫ x, 2 * (V u x * conj (F u x)).re ∂R26.CollarR26.dx) u := by
  let D : ℝ × ℝ → ℝ := fun p => 2 * (V p.1 p.2 * conj (F p.1 p.2)).re
  have hD : Continuous D :=
    continuous_const.mul (Complex.continuous_re.comp
      (hV.mul (Complex.continuous_conj.comp hF)))
  have hE (y : ℝ) : Continuous (fun x => ‖F y x‖ ^ 2) :=
    (hF.comp (continuous_const.prodMk continuous_id)).norm.pow 2
  have hk : IsCompact (Icc (u - 1) (u + 1) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hk.bddAbove_image hD.norm.continuousOn
  have hs : Icc (u - 1) (u + 1) ∈ 𝓝 u :=
    Icc_mem_nhds (sub_lt_self u zero_lt_one) (lt_add_one u)
  unfold R26.CollarR26.dx
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y x => ‖F y x‖ ^ 2) (F' := fun y x => D (y, x))
    (bound := fun _ => B) (μ := volume.restrict (Ioc (0 : ℝ) 1))
    hs ?_ ?_ ?_ ?_ (integrable_const B) ?_).2
  · exact Eventually.of_forall fun y => (hE y).aestronglyMeasurable
  · exact (hE u).integrableOn_Ioc
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    intro y hy
    exact hB (mem_image_of_mem _ (show (y, x) ∈ _ from ⟨hy, Ioc_subset_Icc_self hx⟩))
  · exact ae_of_all _ fun x y _ => by
      simpa only [D, Complex.inner] using (hder y x).norm_sq

#print axioms energy_der

end Lemma07
end R28
end GoldbachBelowTwo.Hydra051.Independent
