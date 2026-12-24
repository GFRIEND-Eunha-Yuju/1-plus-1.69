import Packet24
import Small24
import V19
import V20
import V21
import V22
import V23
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
namespace Spectral24
open Packet24 Small24 Columns23 R18.ClassicalTrace Cell24
attribute [local instance] Incident.fin finite_area finite_band
variable {q : ℕ} [NeZero q] {X : ℍ → ℂ}

theorem joint (A : Frame q true) (hx : Space23.Good q X) : Joint A.J X := by
  intro j
  have h := Unit19.joint_of_sections (fun z t => A.J.E j z (spectral t)) (areaAt q)
    (Unit20.section_meas A j) ((Part06.eis_reg A j).mono fun _ ht => ht.1)
  exact h.mul (Complex.continuous_conj.measurable.comp
    (hx.meas.comp measurable_snd)).aestronglyMeasurable

def BoundedOn (J : Incident q) (X : ℍ → ℂ) :=
  ∀ j : J.ι, ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂band N, ∀ z : ℍ, X z ≠ 0 →
    ‖J.E j z (spectral t)‖ ≤ C

theorem local_int (A : Frame q true) (hx : Space23.Good q X) (hb : BoundedOn A.J X) :
    LocalInt A.J X := by
  intro N
  haveI : IsFiniteMeasure (band N) := by unfold band; infer_instance
  refine Unit23.local_int_incident _ A.J (band N) (fun j t z => A.J.E j z (spectral t))
    X (fun j => ?_)
  obtain ⟨C,hC,b⟩ := hb j N
  refine Unit21.paired_int (areaAt q) (band N) (fun t z => A.J.E j z (spectral t)) X
    (Space23.one hx) ?_ C hC b
  exact (joint A hx j).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

def Regular (J : Incident q) : Prop :=
  ∀ j : J.ι, ∃ B : ℝ → ℍ → ℂ, Continuous (fun p : ℝ × ℍ => B p.1 p.2) ∧
    ∀ᵐ t : ℝ, ∀ z, J.E j z (spectral t) = B t z

def LocallyBounded (J : Incident q) : Prop :=
  ∀ j : J.ι, ∀ K : Set ℍ, IsCompact K → ∀ N : ℕ, ∃ C : ℝ, ∀ᵐ t ∂band N,
    ∀ z ∈ K, ‖J.E j z (spectral t)‖ ≤ C

theorem bounded_of_reg (A : Frame q true) (hk : CompactMod q X) (h : Regular A.J) :
    BoundedOn A.J X := by
  intro j N
  exact Unit22.compact_bound_ae (fun t z => A.J.E j z (spectral t))
    ((Part06.eis_reg A j).mono fun _ ht => ht.2) (h j) X hk N

theorem norm_of_bound (A : Frame q true) (hx : Space23.Good q X)
    (hb : BoundedOn A.J X) (h : Recovers A.C A.J X) :
    Parse23.exactNorm (d A.C X) (e A.J X) (Parse23.mass q X) :=
  Packet24.norm A hx (joint A hx) (local_int A hx hb) h
#print axioms joint
#print axioms local_int
#print axioms bounded_of_reg
#print axioms norm_of_bound
end Spectral24
end R24
end GoldbachBelowTwo.Hydra051.Independent
