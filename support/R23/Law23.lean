import Cut23
import Apply23
import U19
import U20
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
namespace Law23
open Parse23 Columns23 Cut23 R18.ClassicalTrace
attribute [local instance] Incident.fin
variable {ι : Type} [Fintype ι]

def amount (E : ℝ → ι → ℂ) (N : ℕ) : ENNReal :=
  ∫⁻ t in Icc (-(N:ℝ)) N, ∑ j, ENNReal.ofReal (‖E t j‖^2)

def scalar (D : ℕ → ℂ) (E : ℝ → ι → ℂ) (M : ℝ) : Prop :=
  (∀ j, AEStronglyMeasurable (fun t => E t j) volume) ∧
  (∀ N : ℕ, amount E N ≠ ⊤) ∧
  Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, ‖D i‖^2) +
    (1/(4*Real.pi)) * (amount E N).toReal) atTop (𝓝 M)

theorem iff_norm (D : ℕ → ℂ) (E : ℝ → ι → ℂ) (M : ℝ) :
    scalar D E M ↔ exactNorm D E M := by
  constructor
  · rintro ⟨hm,hf,hl⟩
    obtain ⟨hi,hc⟩ := Part19.local_of_finite E hm hf
    apply Cut23.complete D E M hm hi
    simp only [amount,hc] at hl
    exact hl
  · rintro ⟨hd,he,rfl⟩
    have hm (j : ι) := (he j).aestronglyMeasurable
    have ht := Part20.finite E he
    refine ⟨hm,ht,?_⟩
    have hc := (Part19.local_of_finite E hm ht).2
    simp only [amount,hc]
    exact Cut23.limit D E hd he

def NormLaw : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ C : Spatial.CuspBasis q, ∃ J : Incident q,
    ∀ X, Space23.Good q X → scalar (d C X) (e J X) (mass q X)

theorem iff_plan : NormLaw ↔ Apply23.Plancherel := by
  constructor
  · intro u q _
    obtain ⟨C,J,h⟩ := u q
    exact ⟨C,J,fun X hx => (iff_norm _ _ _).mp (h X hx)⟩
  · intro u q _
    obtain ⟨C,J,h⟩ := u q
    exact ⟨C,J,fun X hx => (iff_norm _ _ _).mpr (h X hx)⟩

theorem spectral (u : NormLaw) : DI21.Spectral := Apply23.spectral (iff_plan.mp u)

theorem minus (u : NormLaw) : Frames21.Row true := Orbits22.minus (spectral u)

def SameSign : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∀ g, FoldPairs.test g →
    ∃ A : Frame q true, Identity A false 1 n g

theorem restrict (v : R18.ClassicalTrace.AtChart true) : SameSign := by
  intro q _ n hn g hg
  obtain ⟨A,h⟩ := v q
  exact ⟨A,h false 1 n one_pos hn g hg⟩

theorem plus (p : SameSign) : Frames21.Plus := by
  apply Frames21.plus_iff.mpr
  intro q _ n hn g hg
  obtain ⟨A,h⟩ := p q n hn g hg
  refine ⟨A,?_⟩
  have t := to_spectral h (geom_limit q true false one_pos hn hg)
  rw [N06.side] at t
  exact t

#print axioms iff_norm
#print axioms iff_plan
#print axioms spectral
#print axioms minus
#print axioms restrict
#print axioms plus
end Law23
end R23
end GoldbachBelowTwo.Hydra051.Independent
