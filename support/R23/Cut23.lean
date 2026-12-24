import Parse23
import U14
import U15
import U16
import U17
import U18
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
namespace Cut23
open Parse23
variable {ι : Type} [Fintype ι]
def cut (D : ℕ → ℂ) (E : ℝ → ι → ℂ) (N : ℕ) :=
  (∑ i ∈ Finset.range N, ‖D i‖^2) +
    (1/(4*Real.pi)) * (∫ t in Icc (-(N:ℝ)) N, ∑ j, ‖E t j‖^2)

theorem limit (D : ℕ → ℂ) (E : ℝ → ι → ℂ) (hd : Summable fun i => ‖D i‖^2)
    (he : ∀ j, MemLp (fun t => E t j) 2 volume) :
    Tendsto (cut D E) atTop
      (𝓝 ((∑' i, ‖D i‖^2) + (1/(4*Real.pi)) * (∫ t:ℝ, ∑ j, ‖E t j‖^2))) :=
  (Part14.tsum_norm_sq hd).add ((Part15.strip_limit E he).const_mul _)

theorem complete (D : ℕ → ℂ) (E : ℝ → ι → ℂ) (M : ℝ)
    (hm : ∀ j, AEStronglyMeasurable (fun t => E t j) volume)
    (hi : ∀ j (N : ℕ), IntegrableOn (fun t => ‖E t j‖^2) (Icc (-(N:ℝ)) N))
    (hl : Tendsto (cut D E) atTop (𝓝 M)) : exactNorm D E M := by
  have bound (N : ℕ) : cut D E N ≤ M := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
    exact (eventually_ge_atTop N).mono fun k hk => Part17.mono_components D E hi hk
  obtain ⟨d,e⟩ := Part18.component_bound D E hi bound
  have hd := Part14.bounded_sum d
  have he (j : ι) : MemLp (fun t => E t j) 2 volume :=
    Part16.mem (hm j) (hi j) (e j)
  exact ⟨hd,he,tendsto_nhds_unique hl (limit D E hd he)⟩

#print axioms limit
#print axioms complete
end Cut23
end R23
end GoldbachBelowTwo.Hydra051.Independent
