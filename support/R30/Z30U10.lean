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
namespace Lemma10

lemma integral_strip {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (r : X → ℝ) (hr : Measurable r) (H : X × ℝ → ℂ)
    (hH : Integrable H (μ.prod CollarR26.dx)) (N : ℕ) :
    (∫ p in {p : X × ℝ | 0 < r p.1 ∧ r p.1 ≤ (N : ℝ)}, H p ∂μ.prod CollarR26.dx) =
      ∫ z, (∫ x, H (z, x) ∂CollarR26.dx) ∂μ.restrict {z | 0 < r z ∧ r z ≤ (N : ℝ)} := by
  let _ : IsFiniteMeasure CollarR26.dx := CollarR26.finite_x
  -- The interface retains hr, although product restriction works for arbitrary sets.
  have strip : {p : X × ℝ | 0 < r p.1 ∧ r p.1 ≤ (N : ℝ)} =
      {z | 0 < r z ∧ r z ≤ (N : ℝ)} ×ˢ (univ : Set ℝ) := by
    ext p
    simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true]
  rw [strip, ← Measure.restrict_prod_eq_prod_univ]
  refine integral_prod H ?_
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hH.integrableOn

#print axioms integral_strip

lemma cyl_snd_pos_ae (ι : Type) [Fintype ι] :
    ∀ᵐ z ∂VolumeR27.cyl ι, 0 < z.2 := by
  have h : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < t :=
    ae_restrict_mem measurableSet_Ioi
  unfold VolumeR27.cyl
  refine Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le ?_
  exact (Measure.quasiMeasurePreserving_snd
    (μ := (Measure.count : Measure (Fin (Fintype.card ι))))).ae h

#print axioms cyl_snd_pos_ae

end Lemma10
end R30
end GoldbachBelowTwo.Hydra051.Independent
