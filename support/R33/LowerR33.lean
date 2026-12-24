import ExplicitR33
import Z33U12
import Z33U15
import Z33U20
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
namespace R33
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
namespace LowerR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open ExplicitR33

/-- A test on the actual incident wave only. There is no unknown matrix in the statement. -/
def Remainder (J : Incident q) : Prop :=
  ∀ j, ∀ᵐ t : ℝ, 0 < t → ∃ B : ℝ, ∀ᵐ r ∂VolumeR27.cyl J.ι, ∀ᵐ x ∂CollarR26.dx,
    ‖RealizationR27.E J j t (OrbitR27.point J r x) -
      PlaneR32.wave0 (axis J) j ((Fintype.equivFin J.ι).symm r.1) t r.2‖ ≤ B

def Law : Prop := ∀ (q : ℕ) [NeZero q], ∃ J : Incident q, Remainder J ∧ LowerR32.Complete J

theorem raw (A : Frame q true) {p : A.J.ι → A.J.ι → ℝ → ℂ} (h : FluxR32.Tail A p) :
    Remainder A.J :=
  Lemma12.transfer A p (axis A.J) h (Lemma15.mean_eq A (CylR32.slabs h))

theorem tail (A : Frame q true) (h : Remainder A.J) :
    FluxR32.Tail A (coeff A.J) := by
  refine Lemma12.transfer A (axis A.J) (coeff A.J) h ?_
  intro j
  filter_upwards [agree_axis A.J j] with t he _
  exact he

theorem realize (A : Frame q true) (h : Remainder A.J) :
    Nonempty (R31.OuterR31.Spectrum A) :=
  Lemma20.spectrum_of_mean A (coeff A.J) (tail A h) (fun j l t _ ↦ analytic A.J j l t)

theorem of_raw (A : Frame q true) {p : A.J.ι → A.J.ι → ℝ → ℂ} (h : FluxR32.Tail A p) :
    Nonempty (R31.OuterR31.Spectrum A) :=
  realize A (raw A h)

theorem rad_iff (A : Frame q true) : Remainder A.J ↔ LowerR32.Radiation A.J := by
  refine ⟨fun h => Lemma20.radiation_of_mean A (coeff A.J) (tail A h)
    (fun j l t _ ↦ analytic A.J j l t),?_⟩
  rintro ⟨p,_,hp⟩
  exact raw A (p:=p) hp

theorem from_basis (s : Mixed18.SieveInfty) (d : Law) : R31.OuterR31.Law := by
  obtain ⟨D,_⟩ := s
  intro q hq
  obtain ⟨J,h,u⟩ := d q
  obtain ⟨A,_,_,e⟩ := ClassicalTrace.realize (D q) (D.atQ q).H (D.atQ q).area J true
  have hA : Remainder A.J := e.symm ▸ h
  have uA : LowerR32.Complete A.J := e.symm ▸ u
  exact ⟨A,realize A hA,uA⟩

theorem equiv (s : Mixed18.SieveInfty) : Law ↔ LowerR32.Law := by
  refine ⟨fun h => (LowerR32.equiv s).mpr (from_basis s h),?_⟩
  intro d q hq
  obtain ⟨A,h,u⟩ := LowerR32.from_basis s d q
  exact ⟨A.J,(rad_iff A).mpr ((LowerR32.spectrum_iff A).mpr h),u⟩

theorem canonical (D : Original.Bases) (h : ∀ (q : ℕ) [NeZero q],
    Remainder (D.atQ q).J ∧ LowerR32.Complete (D.atQ q).J) : Law :=
  fun q _ => ⟨(D.atQ q).J,h q⟩

#print axioms raw
#print axioms tail
#print axioms realize
#print axioms of_raw
#print axioms rad_iff
#print axioms from_basis
#print axioms equiv
#print axioms canonical
end LowerR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
