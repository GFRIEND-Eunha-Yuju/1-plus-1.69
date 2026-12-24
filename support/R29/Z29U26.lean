import GeoR29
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
namespace R29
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
namespace Lemma26

private theorem xy_eq_symm :
    (fun p : ℝ × ℝ ↦ D18.xy p.1 p.2) = ⇑Complex.measurableEquivRealProd.symm := by
  funext p
  exact (Complex.equivRealProdCLM_symm_apply p).symm

theorem measurePreserving_xy :
    MeasurePreserving (fun p : ℝ × ℝ ↦ D18.xy p.1 p.2) (volume.prod volume) volume := by
  rw [xy_eq_symm]
  exact Complex.volume_preserving_equiv_real_prod.symm _

theorem measurableEmbedding_xy :
    MeasurableEmbedding (fun p : ℝ × ℝ ↦ D18.xy p.1 p.2) := by
  rw [xy_eq_symm]
  exact Complex.measurableEquivRealProd.symm.measurableEmbedding

theorem setIntegral_xy (H : ℂ → ℂ) (D : Set ℂ) :
    (∫ z in D, H z ∂volume) =
      ∫ p in {p : ℝ × ℝ | D18.xy p.1 p.2 ∈ D}, H (D18.xy p.1 p.2) ∂(volume.prod volume) :=
  (measurePreserving_xy.setIntegral_preimage_emb measurableEmbedding_xy H D).symm

theorem integrableOn_xy_iff (H : ℂ → ℂ) (D : Set ℂ) :
    IntegrableOn H D volume ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ H (D18.xy p.1 p.2))
        {p : ℝ × ℝ | D18.xy p.1 p.2 ∈ D} (volume.prod volume) :=
  (measurePreserving_xy.integrableOn_comp_preimage measurableEmbedding_xy (f := H) (s := D)).symm

#print axioms measurePreserving_xy
#print axioms measurableEmbedding_xy
#print axioms setIntegral_xy
#print axioms integrableOn_xy_iff

end Lemma26
end R29
end GoldbachBelowTwo.Hydra051.Independent
