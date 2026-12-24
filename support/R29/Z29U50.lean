import FloorR29
import Z29U23
import SeparationR29
import Z29U24
import Z29U22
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
namespace R29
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
namespace Lemma50

/-- A complete and separated family of coset representatives indexes the canonical tiles. -/
theorem index {q : ℕ} [NeZero q] {I : Type} (g : I → SL(2,ℤ))
    (hi : ∀ i j, InGamma0 q (R22.Cast22.liftZ (g i * (g j)⁻¹)) → i = j)
    (hs : ∀ g' : SL(2,ℤ), ∃ i, InGamma0 q (R22.Cast22.liftZ (g' * (g i)⁻¹))) :
    ∃ e : I ≃ ↥(repsAt q), ∀ i, InGamma0 q (R22.Cast22.liftZ ((e i).val * (g i)⁻¹)) := by
  have hr : Reps q (repsAt q) := repsAt_ok (NeZero.pos q)
  let f : I → ↥(repsAt q) := fun i ↦ (hr (g i)).exists.choose
  have hf (i : I) : g i * (f i).val⁻¹ ∈ CongruenceSubgroup.Gamma0 q :=
    (hr (g i)).exists.choose_spec
  have hinj : Function.Injective f := by
    intro i j h
    have hfi := hf i
    rw [h] at hfi
    apply hi i j
    apply R22.Cast22.to_real
    rw [show g i * (g j)⁻¹ = (g i * (f j).val⁻¹) * (g j * (f j).val⁻¹)⁻¹ by group]
    exact (CongruenceSubgroup.Gamma0 q).mul_mem hfi
      ((CongruenceSubgroup.Gamma0 q).inv_mem (hf j))
  have hsurj : Function.Surjective f := by
    intro r
    obtain ⟨i, h⟩ := hs r.val
    obtain ⟨d, hd, he⟩ := R22.Cast22.of_real h
    have hd' : d = r.val * (g i)⁻¹ := by
      apply Matrix.SpecialLinearGroup.ext
      intro a b
      apply Int.cast_injective (α := ℝ)
      rw [← R22.Cast22.entry, ← R22.Cast22.entry, he]
    rw [hd'] at hd
    refine ⟨i, (hr (g i)).unique (hf i) ?_⟩
    simpa only [mul_inv_rev, inv_inv] using (CongruenceSubgroup.Gamma0 q).inv_mem hd
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i ↦ R22.Cast22.to_real ?_⟩
  change (f i).val * (g i)⁻¹ ∈ CongruenceSubgroup.Gamma0 q
  simpa only [mul_inv_rev, inv_inv] using (CongruenceSubgroup.Gamma0 q).inv_mem (hf i)

#print axioms index

end Lemma50
end R29
end GoldbachBelowTwo.Hydra051.Independent
