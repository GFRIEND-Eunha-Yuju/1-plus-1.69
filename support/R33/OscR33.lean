import SeedR33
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
namespace OscR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
def avg (J : Incident q) (j : J.ι) (t : ℝ) (r : AtlasR27.Base J.ι) :=
  ∫ x, RealizationR27.E J j t (OrbitR27.point J r x) ∂CollarR26.dx

def Small (J : Incident q) : Prop :=
  ∀ j, ∀ᵐ t : ℝ, 0 < t → ∃ B : ℝ, ∀ᵐ r ∂VolumeR27.cyl J.ι, ∀ᵐ x ∂CollarR26.dx,
    ‖RealizationR27.E J j t (OrbitR27.point J r x) - avg J j t r‖ ≤ B

theorem pos (J : Incident q) : ∀ᵐ r ∂VolumeR27.cyl J.ι, 0 < r.2 := by
  unfold VolumeR27.cyl
  rw [ae_withDensity_iff (by fun_prop)]
  have h : ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)), 0 < y :=
    ae_restrict_mem measurableSet_Ioi
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with r hr _
  exact hr

theorem visible (A : Frame q true) (h : LowerR33.Remainder A.J) :
    Small A.J := by
  have he := LowerR33.tail A h
  intro j
  filter_upwards [he j, CylR32.average (CylR32.slabs he) j] with t hb hz ht
  obtain ⟨B,hB⟩ := hb ht
  refine ⟨B, ?_⟩
  filter_upwards [hB] with r hr
  unfold avg
  rw [hz ht r]
  exact hr

#print axioms pos
#print axioms visible
end OscR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
