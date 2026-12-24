import Z39U03
import Z39U04
import Z39U05
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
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
namespace R39
open R38
open R37
open R36
open R35
open R34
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
namespace RepR39
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R38.LimitR38

structure Auto (q : ℕ) (f : ℍ → ℂ) : Prop where
  meas : Measurable f
  inv : Space23.invariant q f
  two : MemLp f 2 (areaAt q)

theorem Auto.of_good (hx : Space23.Good q X) : Auto q X :=
  ⟨hx.meas, hx.inv, hx.two⟩

theorem Auto.sub (h : Auto q X) (k : Auto q Y) : Auto q (fun z => X z - Y z) :=
  ⟨h.meas.sub k.meas,fun γ hg z => by rw [h.inv γ hg z,k.inv γ hg z],h.two.sub k.two⟩

theorem exists_version (C : Spatial.CuspBasis q) (hx : Space23.Good q X) :
    ∃ f, Auto q f ∧ f =ᵐ[areaAt q] ⇑(output C hx) := by
  obtain ⟨φ,_,h⟩ := subseq C hx
  obtain ⟨f,hm,hi,he⟩ := Lemma05.rep
    (fun n => Packet24.packet C (incident q) X (φ n))
    (fun n => Lemma04.packet_meas C hx.meas (φ n))
    (fun n => Lemma03.packet_inv C X (φ n)) (output C hx) h
  exact ⟨f,⟨hm,hi,(Lp.memLp (output C hx)).ae_eq he.symm⟩,he⟩

def version (C : Spatial.CuspBasis q) (hx : Space23.Good q X) : ℍ → ℂ :=
  (exists_version C hx).choose

theorem auto (C : Spatial.CuspBasis q) (hx : Space23.Good q X) :
    Auto q (version C hx) := (exists_version C hx).choose_spec.1

theorem agrees (C : Spatial.CuspBasis q) (hx : Space23.Good q X) :
    version C hx =ᵐ[areaAt q] ⇑(output C hx) := (exists_version C hx).choose_spec.2

#print axioms Auto.of_good
#print axioms Auto.sub
#print axioms exists_version
#print axioms auto
#print axioms agrees
end RepR39
end R39
end GoldbachBelowTwo.Hydra051.Independent
