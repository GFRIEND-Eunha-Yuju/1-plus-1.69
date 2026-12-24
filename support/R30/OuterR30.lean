import AtlasR30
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
namespace R30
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
namespace OuterR30
open R18.ClassicalTrace R29.FanR29 R27.AtlasR27
attribute [local instance] Incident.fin Packet24.finite_area CollarR26.finite_x
variable {q : ℕ} [NeZero q] {J : Incident q} (P : Fans J) {H : ℍ → ℂ}

open R26.ScatterR26 R26.LocalBoundR26 R27.VolumeR27 R27.OrbitR27
variable {A : Frame q true}

def Expansion (J : Incident q) (P : Scattering J.ι) : Prop :=
  ∀ j, ∀ᵐ t : ℝ, 0 < t → ∃ B : ℝ, ∀ᵐ r ∂VolumeR27.cyl J.ι,
    (∫ x, J.E j (OrbitR27.point J r x) (spectral t) ∂CollarR26.dx) = avg0 P j t r ∧
    ∀ᵐ x ∂CollarR26.dx, ‖J.E j (OrbitR27.point J r x) (spectral t) - avg0 P j t r‖ ≤ B

structure Spectrum (A : Frame q true) where
  matrix : Scattering A.J.ι
  modes : Expansion A.J matrix
  line : ∀ᵐ z ∂areaAt q, ∀ j, Continuous (fun t : ℝ => A.J.E j z (spectral t))

theorem realize (s : Spectrum A) : Nonempty (RawR27.Exterior A) := by
  obtain ⟨a,hν,ho⟩ := AtlasR30.geometry A.J
  refine ⟨⟨a,s.matrix,hν,ho,?_,s.line⟩⟩
  unfold IncomingR27.Expansion
  rw [hν]
  exact s.modes

theorem realization_iff : Nonempty (Spectrum A) ↔ Nonempty (RawR27.Exterior A) := by
  refine ⟨fun ⟨s⟩ => realize s,?_⟩
  rintro ⟨e⟩
  refine ⟨⟨e.P,?_,e.line⟩⟩
  have hm := e.modes
  unfold IncomingR27.Expansion at hm
  rw [e.measure] at hm
  exact hm

def Law : Prop := ∀ (q : ℕ) [NeZero q], ∃ A : Frame q true,
    Nonempty (Spectrum A) ∧ TotalR26.Unique A
theorem convert_law (d : Law) : BridgeR29.Law := by
  intro q _
  obtain ⟨A,⟨e⟩,hu⟩ := d q
  exact ⟨A,realize e,hu⟩
theorem equiv : Law ↔ BridgeR29.Law := by
  refine ⟨convert_law,fun d q _ => ?_⟩
  obtain ⟨A,e,hu⟩ := d q
  exact ⟨A,OuterR30.realization_iff.mpr e,hu⟩
#print axioms realize
#print axioms realization_iff
#print axioms convert_law
#print axioms equiv
end OuterR30
end R30
end GoldbachBelowTwo.Hydra051.Independent
