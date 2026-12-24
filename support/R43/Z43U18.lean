import SelectedR42
import PhaseR42
import PairedR41
import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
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
namespace R43
open R42
open R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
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
namespace Lemma18
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Affine perturbations introduce no support outside the two original supports. -/
theorem tsupport_affine (z : ℂ) (f g : ℝ → ℂ) :
    tsupport (z • f + g) ⊆ tsupport f ∪ tsupport g :=
  (tsupport_add (z • f) g).trans
    (Set.union_subset_union (tsupport_smul_subset_right (fun _ : ℝ ↦ z) f) Set.Subset.rfl)

/-- Compact support alone suffices for the compactness of the perturbation. -/
theorem hasCompactSupport_affine {f g : ℝ → ℂ} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (z : ℂ) : HasCompactSupport (z • f + g) :=
  (hf.isCompact.union hg.isCompact).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_affine z f g)

/-- The geometric side respects affine perturbations within the test class. -/
theorem affine_test {q h n : ℕ} (b : Bool) {f g : ℝ → ℂ} (hf : FoldPairs.test f)
    (hg : FoldPairs.test g) (z : ℂ) :
    FoldPairs.test (z • f + g) ∧
      Kuz.geo q b h n (z • f + g) = z * Kuz.geo q b h n f + Kuz.geo q b h n g := by
  have hz := R11.Sampling.const_test z hf
  refine ⟨B14.test_add hz hg, ?_⟩
  rw [R11.H10.geo_add q b h n hz hg, R11.H10.geo_smul q b h n z f]

/-- A test with nonzero geometric value gives an explicit cancelling coefficient. -/
theorem cancel (q h n : ℕ) (b : Bool) {f g : ℝ → ℂ} (hf : FoldPairs.test f)
    (hg : FoldPairs.test g) (he : Kuz.geo q b h n g ≠ 0) :
    let k := -(Kuz.geo q b h n f / Kuz.geo q b h n g)
    FoldPairs.test (k • g + f) ∧ Kuz.geo q b h n (k • g + f) = 0 := by
  intro k
  obtain ⟨ht, hk⟩ := affine_test (q := q) (h := h) (n := n) b hg hf k
  refine ⟨ht, ?_⟩
  rw [hk]
  dsimp only [k]
  rw [neg_mul, div_mul_cancel₀ _ he, neg_add_cancel]

#print axioms tsupport_affine
#print axioms hasCompactSupport_affine
#print axioms affine_test
#print axioms cancel

end Lemma18
end R43
end GoldbachBelowTwo.Hydra051.Independent
