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

namespace Lemma23

/-- Integrate over a positive shell by summing its finitely many real slices. -/
theorem shell {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (f : ι → ℝ → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hi : ∀ i, IntervalIntegrable (f i) volume a b) :
    (∫ p in {p : ι × ℝ | a < p.2 ∧ p.2 ≤ b}, f p.1 p.2
      ∂(Measure.count.prod (volume.restrict (Ioi (0 : ℝ))))) =
      ∑ i, ∫ x in a..b, f i x := by
  have hs : {p : ι × ℝ | a < p.2 ∧ p.2 ≤ b} = (univ : Set ι) ×ˢ Ioc a b := by
    ext p
    simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_Ioc]
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hx => lt_of_le_of_lt ha hx.1
  rw [hs, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict_of_subset hsub, Measure.count, Measure.prod_sum_left,
    Measure.sum_fintype]
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left i).integral_map,
      intervalIntegral.integral_of_le hab]
  · intro i _
    rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left i).integrable_map_iff]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hi i)

#print axioms shell

end Lemma23
end R27
end GoldbachBelowTwo.Hydra051.Independent
