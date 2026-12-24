import S06
import S08
import S19
import Interchange21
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
namespace RankLimit21
open R18.ClassicalTrace Tensors21
variable {q : ℕ} [NeZero q]

/-- Absolute summability for one test rectangle on the mixed charts. -/
def finiteMass (A : Frame q true) (n : ℕ) (P : ℂ → ℂ) (M : ℝ) : Prop :=
  (Summable fun i => ‖Cell19.discTerm A 1 n P i‖) ∧
  Integrable (Cell08.cutoffIntegrand A 1 n P) ∧
  (∑' i, ‖Cell19.discTerm A 1 n P i‖) +
     (∫ t : ℝ, ‖Cell08.cutoffIntegrand A 1 n P t‖) ≤ M

def value (A : Frame q true) (n : ℕ) (P : ℂ → ℂ) : ℂ :=
  (∑' i, Cell19.discTerm A 1 n P i) +
    (1 / (4 * Real.pi) : ℂ) * ∫ t : ℝ, Cell08.cutoffIntegrand A 1 n P t

def spatial (g : ℝ → ℂ) (i : Idx) := Joint20.raw (Tensors21.atom g i)

theorem pairing (A : Frame q true) {n : ℕ} (hn : 0 < n)
    {g : ℝ → ℂ} (hg : FoldPairs.test g)
    {C : Idx → ℝ} (hc : Summable C) (hf : ∀ i u, ‖Tensors21.F g i u‖ ≤ C i)
    {M : Idx → ℝ} (hm : Summable M) (hd : ∀ i, finiteMass A n (spatial g i) (M i))
    (he : ∀ i, value A n (spatial g i) = OrbitSum19.read q 1 n (Tensors21.atom g i)) :
    Tendsto (Fourier20.cutoff A 1 n (Joint20.raw (Heights19.packet g))) atTop
      (𝓝 (OrbitSum19.read q 1 n (Heights19.packet g))) := by
  have lim (i : Idx) : Tendsto (Fourier20.cutoff A 1 n (spatial g i)) atTop
      (𝓝 (OrbitSum19.read q 1 n (Tensors21.atom g i))) := by
    rw [← he i]
    exact Cell19.tendsto_cutoff _ _ _ _ (hd i).1 (hd i).2.1
  have cap (i : Idx) := Cell19.cutoff_bounds A 1 n (spatial g i)
    (hd i).1 (hd i).2.1 (hd i).2.2
  refine Cell06.tendsto_spectral_dominated lim ?_
    (Interchange21.read_sum hg hc hf (NeZero.pos q) one_pos hn)
    ⟨M,hm,fun i N => (cap i N).1⟩
  intro N
  refine Cell08.hasSum_cutoff A 1 n N (F := spatial g)
    (fun _ ht => Interchange21.kernel hg hc hf ht) (fun i => (hd i).2.1.integrableOn) ?_
  exact Summable.of_nonneg_of_le (fun i => integral_nonneg fun t => norm_nonneg _)
    (fun i => (cap i N).2) hm

#print axioms pairing
end RankLimit21
end R21
end GoldbachBelowTwo.Hydra051.Independent
