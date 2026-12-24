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
namespace R30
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
namespace Lemma17

/-- The cylinder density preserves the positive-height support of its base measure. -/
lemma cyl_pos_ae {ι : Type} [Fintype ι] :
    ∀ᵐ r ∂VolumeR27.cyl ι, 0 < r.2 := by
  unfold VolumeR27.cyl
  refine Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le ?_
  have hy : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), 0 < y :=
    ae_restrict_mem measurableSet_Ioi
  exact Measure.quasiMeasurePreserving_snd.ae hy

#print axioms cyl_pos_ae

/-- A measurable property holding almost everywhere on each positive-height slice
holds almost everywhere on the strip. -/
lemma strip_ae {ι : Type} [Fintype ι] (P : AtlasR27.Base ι × ℝ → Prop)
    (h : ∀ r : AtlasR27.Base ι, 0 < r.2 → ∀ᵐ x ∂CollarR26.dx, P (r, x))
    (hm : MeasurableSet {p | P p}) :
    ∀ᵐ p ∂(VolumeR27.cyl ι).prod CollarR26.dx, P p := by
  have : IsFiniteMeasure CollarR26.dx := CollarR26.finite_x
  exact (Measure.ae_prod_iff_ae_ae hm).2 ((cyl_pos_ae (ι := ι)).mono h)

#print axioms strip_ae

/-- Height is positive almost everywhere for the full strip measure. -/
lemma strip_pos_ae {ι : Type} [Fintype ι] :
    ∀ᵐ p ∂(VolumeR27.cyl ι).prod CollarR26.dx, 0 < p.1.2 :=
  Measure.quasiMeasurePreserving_fst.ae (cyl_pos_ae (ι := ι))

#print axioms strip_pos_ae

end Lemma17
end R30
end GoldbachBelowTwo.Hydra051.Independent
