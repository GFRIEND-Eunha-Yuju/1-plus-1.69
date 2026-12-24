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
namespace R23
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

namespace Part15

/-- The energy on symmetric strips converges to the full energy. -/
theorem strip_limit {ι : Type} [Fintype ι] (E : ℝ → ι → ℂ)
    (he : ∀ j, MemLp (fun t => E t j) 2 volume) :
    Tendsto (fun N : ℕ => ∫ t in Icc (-(N : ℝ)) N, ∑ j, ‖E t j‖ ^ 2)
      atTop (𝓝 (∫ t : ℝ, ∑ j, ‖E t j‖ ^ 2)) := by
  let f : ℝ → ℝ := fun t => ∑ j, ‖E t j‖ ^ 2
  let s : ℕ → Set ℝ := fun N => Icc (-(N : ℝ)) N
  have hf : Integrable f volume := R21.Cell20.integrable_energy_of_memLp (X := E) he
  have hs : ∀ N, MeasurableSet (s N) := fun _ => measurableSet_Icc
  have hstrip : (fun N => ∫ t in s N, f t) = fun N => ∫ t, (s N).indicator f t :=
    funext fun N => (integral_indicator (hs N)).symm
  change Tendsto (fun N => ∫ t in s N, f t) atTop (𝓝 (∫ t, f t))
  rw [hstrip]
  refine tendsto_integral_of_dominated_convergence (F := fun N => (s N).indicator f)
    (fun t => ‖f t‖) (fun N => hf.aestronglyMeasurable.indicator (hs N)) hf.norm ?_ ?_
  · intro N
    exact ae_of_all _ fun t => norm_indicator_le_norm_self f t
  · refine ae_of_all _ fun t => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |t|)] with N hN
    have ht : t ∈ s N := abs_le.mp hN
    exact (Set.indicator_of_mem ht f).symm

#print axioms strip_limit

end Part15
end R23
end GoldbachBelowTwo.Hydra051.Independent
