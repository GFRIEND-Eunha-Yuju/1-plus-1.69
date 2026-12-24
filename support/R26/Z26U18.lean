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
namespace R26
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
namespace Lemma18

theorem sum_mem {α ι : Type} [MeasurableSpace α] [Fintype ι]
    (ν : Measure α) (Y : ι → α → ℂ) (hy : ∀ j, MemLp (Y j) 2 ν) :
    MemLp (fun z => ∑ j, Y j z) 2 ν :=
  memLp_finsetSum Finset.univ (f := Y) (fun j _ => hy j)

theorem square_sum {α ι : Type} [MeasurableSpace α] [Fintype ι]
    (ν : Measure α) (Y : ι → α → ℂ) (hy : ∀ j, MemLp (Y j) 2 ν) :
    (↑(∫ z, ‖∑ j, Y j z‖ ^ 2 ∂ν) : ℂ) =
      ∑ j, ∑ k, ∫ z, Y j z * conj (Y k z) ∂ν := by
  let pair (j k : ι) (z : α) := Y j z * conj (Y k z)
  have hp (j k : ι) : Integrable (pair j k) ν :=
    (hy j).integrable_mul (hy k).star
  have expand (z : α) : (↑(‖∑ j, Y j z‖ ^ 2) : ℂ) =
      ∑ j, ∑ k, pair j k z := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, pair]
  rw [← integral_complex_ofReal]
  simp_rw [expand]
  rw [integral_finsetSum Finset.univ (f := fun j z => ∑ k, pair j k z)
    (fun j _ => integrable_finsetSum Finset.univ (f := pair j) (fun k _ => hp j k))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact integral_finsetSum Finset.univ (f := pair j) (fun k _ => hp j k)

#print axioms sum_mem
#print axioms square_sum

end Lemma18
end R26
end GoldbachBelowTwo.Hydra051.Independent
