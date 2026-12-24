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

namespace Lemma11

/-- The sum of the three scattering kernel norms is essentially bounded on the band square. -/
theorem K3 {ι : Type} [Fintype ι] (P : R26.ScatterR26.Scattering ι) (j k : ι) {S : Set ℝ}
    (hs : R26.ScatterR26.Band S) :
    ∃ B : ℝ, ∀ᵐ p ∂R26.LocalBoundR26.sqμ S,
      ‖R26.ScatterR26.kerD P j k p‖ + ‖R26.ScatterR26.kerP P j k p‖ +
        ‖R26.ScatterR26.kerM P j k p‖ ≤ B := by
  obtain ⟨r, hr, h⟩ := hs.sep
  obtain ⟨R, hu⟩ := hs.seg.2
  obtain ⟨B, L, hB, hL, H⟩ := R26.Lemma20.compact_bound P.phi r R hr P.reg
  have ss : S ⊆ Icc r (R : ℝ) := fun _ ht ↦ ⟨h ht, (hu ht).2⟩
  refine ⟨(Fintype.card ι : ℝ) * B * L + B / r + B / r, ?_⟩
  filter_upwards [R26.Lemma04.mem_prod S hs.seg.1] with p hp
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact R26.Lemma19.lip_bound P.phi B L hB hL j k p.1 p.2
      (P.unitary j k p.1 (hr.trans_le (h hp.1))) (fun l ↦ (H j l).1 _ (ss hp.1))
      (fun l ↦ (H k l).2 _ (ss hp.1) _ (ss hp.2))
  · exact R26.Lemma21.plus_bound hr (h hp.1) (h hp.2) (conj (P.phi k j p.2))
      (by rw [Complex.norm_conj]; exact (H k j).1 _ (ss hp.2))
  · exact R26.Lemma21.plus_bound hr (h hp.1) (h hp.2) (-P.phi j k p.1)
      (by rw [norm_neg]; exact (H j k).1 _ (ss hp.1))

#print axioms K3

end Lemma11
end R27
end GoldbachBelowTwo.Hydra051.Independent
