import S15
import Interchange21
import Decay21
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
namespace R21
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
namespace Projective21
open Tensors21

theorem weights {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    ∃ M : Idx → ℝ, Summable M ∧ (Summable fun i => Real.exp |(i.1:ℝ)| * M i) ∧
      ∀ i u, ‖Tensors21.F g i u‖ ≤ M i := by
  obtain ⟨C,_,hc⟩ := Decay21.bound hg
  exact ⟨_,Cell15.summable_cube C,Cell15.summable_weighted_cube C,hc⟩

theorem local_pair {g : ℝ → ℂ} (hg : FoldPairs.test g)
    {t : ℂ} (ht : |(Complex.I * t).re| ≤ 1) :
    HasSum (fun i => Opposite20.moment (Complex.I * t) (Tensors21.F g i) *
      Opposite20.moment (Complex.I * t) (Tensors21.H i))
      (2 * ∫ x in Ioi (0:ℝ), besselK (2*Complex.I*t) x * g x / (x:ℂ)) := by
  obtain ⟨_,hc,_,hf⟩ := weights hg
  exact Interchange21.separated hg hc hf ht

theorem geometric_pair {g : ℝ → ℂ} (hg : FoldPairs.test g)
    {q h n : ℕ} [NeZero q] (hh : 0 < h) (hn : 0 < n) :
    HasSum (fun i => OrbitSum19.read q h n (Tensors21.atom g i))
      (kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Kuz.signed true n) g) := by
  obtain ⟨_,hc,_,hf⟩ := weights hg
  rw [← OrbitSum19.geometric (NeZero.pos q) hh hn hg]
  exact Interchange21.read_sum hg hc hf (NeZero.pos q) hh hn
#print axioms weights
#print axioms local_pair
#print axioms geometric_pair
end Projective21
end R21
end GoldbachBelowTwo.Hydra051.Independent
