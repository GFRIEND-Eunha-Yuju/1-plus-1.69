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
namespace Lemma13

lemma cross_meas {ι Y : Type} [Fintype ι] [MeasurableSpace Y]
    (f : ι → ℝ × ℝ → Y) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun p : AtlasR27.Base ι × ℝ ↦
      f ((Fintype.equivFin ι).symm p.1.1) (p.1.2, p.2)) := by
  have h : Measurable (fun q : Fin (Fintype.card ι) × (ℝ × ℝ) ↦
      f ((Fintype.equivFin ι).symm q.1) q.2) :=
    measurable_from_prod_countable_right fun j ↦ hf ((Fintype.equivFin ι).symm j)
  have hp : Measurable (fun p : AtlasR27.Base ι × ℝ ↦ (p.1.1, (p.1.2, p.2))) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  exact h.comp hp

#print axioms cross_meas

lemma finite_eval {n : ℕ} (k : ℝ → Fin n) (hk : Measurable k)
    (g : Fin n → ℝ × ℝ → ℍ) (hg : ∀ j, Measurable (g j)) :
    Measurable (fun p : ℝ × ℝ ↦ g (k p.2) p) := by
  have h : Measurable (fun q : Fin n × (ℝ × ℝ) ↦ g q.1 q.2) :=
    measurable_from_prod_countable_right fun j ↦ hg j
  have hp : Measurable (fun p : ℝ × ℝ ↦ (k p.2, p)) :=
    (hk.comp measurable_snd).prodMk measurable_id
  exact h.comp hp

#print axioms finite_eval

end Lemma13
end R30
end GoldbachBelowTwo.Hydra051.Independent
