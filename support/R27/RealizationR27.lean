import CutoffR27
import Z27U16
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
namespace RealizationR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 CutoffR27
variable (J : Incident q) (a : Atlas q J.ι)
def E (j : J.ι) (t : ℝ) (z : ℍ) := J.E j z (spectral t)
def U (N : ℕ) (j : J.ι) (t : ℝ) := cut a N (E J j t)

theorem meas (N : ℕ) (j : J.ι) (S : Set ℝ) :
    AEStronglyMeasurable (Function.uncurry (U J a N j))
      ((volume.restrict S).prod (areaAt q)) := by
  obtain ⟨g,hg,he⟩ := Lemma16.joint_meas_version q J j
  have hm := CutoffR27.joint a N (E := fun t w => g (t,w)) hg
  apply hm.aestronglyMeasurable.congr
  have h : ∀ᵐ p ∂(volume.restrict S).prod (areaAt q), ∀ z, g (p.1,z) = E J j p.1 z :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae he)
  filter_upwards [h] with p hp
  exact congrArg (fun F => cut a N F p.2) (funext hp)
theorem match_inside (S : Set ℝ) (N : ℕ) (j : J.ι) :
    ∀ᵐ p ∂(volume.restrict S).prod (areaAt q),
      p.2 ∈ AtlasR27.D a N → U J a N j p.1 p.2 = J.E j p.2 (spectral p.1) :=
  Eventually.of_forall fun _ hz => inner_eq a N _ hz

#print axioms meas
#print axioms match_inside
end RealizationR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
