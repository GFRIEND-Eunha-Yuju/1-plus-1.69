
import CuspPatch24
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
namespace R25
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
namespace SpectrumR25
open R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {ι : Type} [Fintype ι]
def factor : ℝ := 1 / (2 * Real.pi)
theorem pos : 0 < factor := by unfold factor; positivity
theorem scale : factor / 2 = 1 / (4 * Real.pi) := by unfold factor; ring

def energy (b : ℝ → ι → ℂ) (t : ℝ) : ℝ := ∑ j, ‖b t j‖^2
def Sq (S : Set ℝ) (b : ℝ → ι → ℂ) :=
  ∀ j, MemLp (fun t => b t j) 2 (volume.restrict S)
def segment (S : Set ℝ) :=
  MeasurableSet S ∧ ∃ N : ℕ, S ⊆ Icc (-(N:ℝ)) N
def side (o : Bool) : Set ℝ := if o then Ioi 0 else (Ioi 0)ᶜ
theorem side_meas (o : Bool) : MeasurableSet (side o) := by
  cases o <;> simp [side,measurableSet_Ioi]
theorem sub_segment {S T : Set ℝ} (s : segment S) (h : MeasurableSet T)
    (sub : T ⊆ S) : segment T :=
  ⟨h,s.2.imp fun _ hs => sub.trans hs⟩
theorem sq_sub {S T : Set ℝ} {b : ℝ → ι → ℂ} (h : Sq S b) (sub : T ⊆ S) :
    Sq T b := fun j => (h j).mono_measure (Measure.restrict_mono sub le_rfl)

def disc (C : Spatial.CuspBasis q) (a : ℕ → ℂ) (M : ℕ) (z : ℍ) :=
  ∑ i ∈ Finset.range M, a i * C.form i z
def mode (J : Incident q) (b : ℝ → J.ι → ℂ) (t : ℝ) (z : ℍ) :=
  ∑ j, b t j * J.E j z (spectral t)
def wave (J : Incident q) (b : ℝ → J.ι → ℂ) (S : Set ℝ) (z : ℍ) :=
  (factor:ℂ) * (∫ t in S, mode J b t z)
def series (A : Frame q true) (a : ℕ → ℂ) (M : ℕ) (b : ℝ → A.J.ι → ℂ)
    (S : Set ℝ) (z : ℍ) := disc A.C a M z + wave A.J b S z
def cost (a : ℕ → ℂ) (M : ℕ) (b : ℝ → ι → ℂ) (S : Set ℝ) :=
  (∑ i ∈ Finset.range M, ‖a i‖^2) + factor * (∫ t in S, energy b t)
def density (A : Frame q true) (o : Bool) (X : ℍ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (a : ℕ → ℂ) (M : ℕ) (b : ℝ → A.J.ι → ℂ) (S : Set ℝ),
    segment S ∧ S ⊆ side o ∧ (∀ j, MemLp (fun t => b t j) 2 volume) ∧
    (∫ z, ‖series A a M b S z - X z‖^2 ∂areaAt q) < ε

/-- One-sided wave-packet formula. The density condition is kept separate. -/
structure Orthogonal (A : Frame q true) (o : Bool) : Prop where
  packet : ∀ (b : ℝ → A.J.ι → ℂ) (S : Set ℝ), segment S → S ⊆ side o → Sq S b →
    (∀ᵐ z ∂areaAt q, IntegrableOn (fun t => mode A.J b t z) S) ∧
    MemLp (wave A.J b S) 2 (areaAt q) ∧
    (∫ z, ‖wave A.J b S z‖^2 ∂areaAt q) = factor * ∫ t in S, energy b t ∧
    (∀ i, (∫ z, A.C.form i z * conj (wave A.J b S z) ∂areaAt q) = 0)

def OneSide (A : Frame q true) (o : Bool) : Prop :=
  Orthogonal A o ∧ ∀ X : ℍ → ℂ, Space23.Good q X → Small24.Small q X → density A o X
def Spectral : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ A : Frame q true, ∀ o, OneSide A o

#print axioms scale
#print axioms sq_sub
#print axioms sub_segment
#print axioms side_meas
end SpectrumR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
