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

namespace Lemma08

open TopologicalSpace

/-- A continuous pair bound passes to the diagonal without measurability of `u`. -/
theorem diagonal {α E : Type} [MeasurableSpace α] (μ : Measure α)
    [TopologicalSpace E] [SecondCountableTopology E] (u : α → E) (f : E → E → ℝ)
    (hc : Continuous (Function.uncurry f)) (B : ℝ)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, f (u x) (u y) ≤ B) :
    ∀ᵐ x ∂μ, f (u x) (u x) ≤ B := by
  obtain ⟨𝒱, hcount, -, hb⟩ := exists_countable_basis E
  let bad (V : Set E) : Prop := ∀ v ∈ V, ∀ w ∈ V, B < f v w
  -- A bad set with non-null preimage would supply a pair violating the bound.
  have hnull (V : Set E) (hV : bad V) : ∀ᵐ x ∂μ, u x ∉ V := by
    by_contra hn
    have hfreq : ∃ᶠ x in ae μ, u x ∈ V := hn
    obtain ⟨x, hx, hrow⟩ := (hfreq.and_eventually h).exists
    obtain ⟨y, hy, hxy⟩ := (hfreq.and_eventually hrow).exists
    exact (not_lt_of_ge hxy) (hV (u x) hx (u y) hy)
  have havoid : ∀ᵐ x ∂μ, ∀ V ∈ 𝒱, bad V → u x ∉ V := by
    refine (ae_ball_iff hcount).2 ?_
    intro V _
    by_cases hV : bad V
    · exact (hnull V hV).mono fun _ hx _ => hx
    · exact ae_of_all μ fun _ hv => (hV hv).elim
  filter_upwards [havoid] with x hx
  apply le_of_not_gt
  intro hgt
  -- Shrink both sides of the open rectangle to the same basis element.
  have hmem : Function.uncurry f ⁻¹' Set.Ioi B ∈ 𝓝 (u x, u x) :=
    (isOpen_Ioi.preimage hc).mem_nhds hgt
  obtain ⟨P, Q, hP, hxP, hQ, hxQ, hrect⟩ := mem_nhds_prod_iff'.1 hmem
  obtain ⟨V, hV, hxV, hsub⟩ :=
    hb.exists_subset_of_mem_open (show u x ∈ P ∩ Q from ⟨hxP, hxQ⟩) (hP.inter hQ)
  refine hx V hV ?_ hxV
  intro v hv w hw
  exact hrect (show (v, w) ∈ P ×ˢ Q from ⟨(hsub hv).1, (hsub hw).2⟩)

#print axioms diagonal

end Lemma08
end R27
end GoldbachBelowTwo.Hydra051.Independent
