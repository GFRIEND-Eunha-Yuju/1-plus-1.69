import PairR34
import Z34U03
import Z33U14
import SplitR33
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
namespace R34
open R33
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
namespace NoFrameR34
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
set_option maxHeartbeats 550000
theorem slab (J : Incident q) (j : J.ι) :
    ∀ᵐ t : ℝ, 0 < t → ∀ l,
      let F := WaveR28.lift J (RealizationR27.E J j t) l
      FieldR28.Smooth F ∧ FieldR28.Periodic F ∧ FieldR28.PDE F (t^2) := by
  filter_upwards [SpatialR28.incident J j, R33.Lemma14.incident_regular J j] with t he hp ht l
  have h := TransferR28.chart J _ l (he ht)
  rw [show (1/4 : ℝ) + t^2 - 1/4 = t^2 by ring] at h
  exact ⟨h.1, fun u x ↦ R28.Lemma23.scaled_periodic J hp.2 l u x, h.2⟩

theorem shape (J : Incident q) (j l : J.ι) :
    ∀ᵐ t : ℝ, 0 < t → ∃ a b : ℂ, ∀ y : ℝ, ExplicitR33.mean J j l y t =
      (Real.exp (Real.pi*y):ℂ) * Lemma02.val t a b (2*Real.pi*y) := by
  filter_upwards [slab J j,ExplicitR33.agree J j] with t h hr ht
  obtain ⟨hs,hp,hw⟩ := h ht l
  obtain ⟨a,b,he⟩ := PairR34.two_mean hs hp ht hw
  refine ⟨a,b,fun y => ?_⟩
  have hm := Lemma03.wave J (RealizationR27.E J j t) l y
  rw [he] at hm
  simp only [hr] at hm
  exact hm

#print axioms slab
#print axioms shape
end NoFrameR34
end R34
end GoldbachBelowTwo.Hydra051.Independent
