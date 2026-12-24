import CylR32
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
namespace R32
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
namespace LowerR32
open R18.ClassicalTrace R25.CuspR25 R26.MixR26 R26.ScatterR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q]

/-- All the spectral tests here are determined by J. -/
def Complete (J : Incident q) : Prop :=
  ∀ G : ℍ → ℂ, MemLp G 2 (areaAt q) →
    (∀ X, Smooth q X → (∫ z, X z * conj (G z) ∂areaAt q) = 0) →
    (∀ (b : ℝ → J.ι → ℂ) S, Band S → Global b →
      (∫ z, SpectrumR25.wave J b S z * conj (G z) ∂areaAt q) = 0) →
    ∃ a : ℂ, ∀ᵐ z ∂areaAt q, G z = a

def Radiation (J : Incident q) : Prop :=
  ∃ p : J.ι → J.ι → ℝ → ℂ,
    (∀ j l, ContDiffOn ℝ 1 (p j l) (Set.Ioi 0)) ∧
    ∀ j, ∀ᵐ t : ℝ, 0 < t → ∃ B : ℝ, ∀ᵐ r ∂VolumeR27.cyl J.ι, ∀ᵐ x ∂CollarR26.dx,
    ‖RealizationR27.E J j t (OrbitR27.point J r x) -
      PlaneR32.wave0 p j ((Fintype.equivFin J.ι).symm r.1) t r.2‖ ≤ B

def Law : Prop := ∀ (q : ℕ) [NeZero q], ∃ J : Incident q, Radiation J ∧ Complete J

theorem realize (A : Frame q true) (h : Radiation A.J) :
    Nonempty (R31.OuterR31.Spectrum A) := by
  obtain ⟨p,reg,h⟩ := h
  exact CylR32.spectrum (A:=A) (p:=p) h reg

theorem spectrum_iff (A : Frame q true) :
    Radiation A.J ↔ Nonempty (R31.OuterR31.Spectrum A) := by
  refine ⟨realize A,?_⟩
  rintro ⟨P⟩
  refine ⟨P.matrix.phi,P.matrix.reg,?_⟩
  intro j
  filter_upwards [P.modes j] with t h ht
  obtain ⟨B,hB⟩ := h ht
  exact ⟨B,hB.mono fun _ hr => hr.2⟩

theorem from_basis (s : Mixed18.SieveInfty) (d : Law) : R31.OuterR31.Law := by
  obtain ⟨D,_⟩ := s
  intro q hq
  obtain ⟨J,h,u⟩ := d q
  obtain ⟨A,_,_,e⟩ := ClassicalTrace.realize (D q) (D.atQ q).H (D.atQ q).area J true
  have hA : Radiation A.J := e.symm ▸ h
  have uA : Complete A.J := e.symm ▸ u
  exact ⟨A,realize A hA,uA⟩

theorem equiv (s : Mixed18.SieveInfty) : Law ↔ R31.OuterR31.Law := by
  refine ⟨from_basis s,?_⟩
  intro d q hq
  obtain ⟨A,h,u⟩ := d q
  exact ⟨A.J,(spectrum_iff A).mpr h,u⟩

theorem canonical (D : Original.Bases) (h : ∀ (q : ℕ) [NeZero q],
    Radiation (D.atQ q).J ∧ Complete (D.atQ q).J) : Law :=
  fun q _ => ⟨(D.atQ q).J,h q⟩

#print axioms realize
#print axioms spectrum_iff
#print axioms from_basis
#print axioms equiv
#print axioms canonical
end LowerR32
end R32
end GoldbachBelowTwo.Hydra051.Independent
