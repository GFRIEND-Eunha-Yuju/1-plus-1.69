import V05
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
namespace R24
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
namespace Small24
variable {q : ℕ} [NeZero q] {X Y : ℍ → ℂ}
def CompactMod (q : ℕ) (X : ℍ → ℂ) : Prop :=
  ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, X z ≠ 0 →
      ∃ γ : SL2R, InGamma0 q γ ∧ γ • z ∈ K
def Small (q : ℕ) (X : ℍ → ℂ) := Bound23.Bdd X ∧ CompactMod q X

theorem seed (q : ℕ) [NeZero q] {n : ℕ} (b : Bool) (hn : 0 < n) {F : ℝ → ℂ}
    (hf : FoldPairs.test F) : Small q (Period21.series q n b F) :=
  ⟨Bound23.seed q b hn hf,Unit05.seed_compact q b hn hf⟩

theorem add (hx : Small q X) (hy : Small q Y) (c : ℂ) : Small q (Space23.mix X Y c) := by
  refine ⟨Bound23.add hx.1 hy.1 c,?_⟩
  obtain ⟨K,hK,a⟩ := hx.2
  obtain ⟨L,hL,b⟩ := hy.2
  refine ⟨K ∪ L,hK.union hL,fun z hz => ?_⟩
  by_cases h : X z = 0
  · obtain ⟨γ,hγ,u⟩ := b z (by intro y; simp [Space23.mix,h,y] at hz)
    exact ⟨γ,hγ,Or.inr u⟩
  · obtain ⟨γ,hγ,u⟩ := a z h
    exact ⟨γ,hγ,Or.inl u⟩
#print axioms seed
#print axioms add

end Small24
end R24
end GoldbachBelowTwo.Hydra051.Independent
