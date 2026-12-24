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
namespace R19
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
namespace Trace19

open ClassicalTrace Functional19
/-- Only the first incoming mode. The other mode is any positive integer
and the sign is retained. The probes use the same bases at every frequency. -/
def MixedOn (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ) (hn : 0 < n),
    Probes (Q06.A_pos (NeZero.pos q) one_pos hn)
      (spect (Read19.row D q true) b 1 n) (Read19.mWeight q b 1 n)

def SameOn (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (b : Bool) (h n : ℕ)
    (hh : 0 < h) (hn : 0 < n), Rows14.supported q h →
    Probes (Q08.A_pos (NeZero.pos q) hh hn)
      (spect (Read19.row D q false) b h n) (Read19.aWeight q b h n)

def Mixed : Prop := ∃ D, MixedOn D
def Same : Prop := ∃ D, SameOn D

theorem recover (D : Original.Bases) (s : Journals.LargeSieve)
    (v : MixedOn D) : Samples.Mixed D := by
  intro q _ b n hn c f hf _ e
  rw [← Sampling.unit_geo b e]
  exact (Read19.mixed D s b one_pos hn).mp (v q b n hn) f hf

theorem trace (s : Mixed18.SieveInfty) (v : Mixed) : Concrete23 := by
  obtain ⟨D,t⟩ := v
  have a := Mixed18.sieve s
  exact (Samples.iff_trace D (a D)).mpr (recover D a t)

theorem reverse (s : Mixed18.SieveInfty) (v : Concrete23) (D : Original.Bases) :
    MixedOn D := by
  have a := Mixed18.sieve s
  have all := (Canon.mixed_chart D (a D)).mp v
  intro q _ b n hn
  apply (Read19.mixed D a b one_pos hn).mpr
  intro f hf
  have e := all q (D q) _ (D.atQ q).J (D.atQ q).area b 1 n one_pos hn f hf
  rw [TwoCusps.identity,TwoCusps.at_W (D q) (D.atQ q).H (D.atQ q).J (D.atQ q).area b one_pos hn] at e
  exact e

theorem iff_trace (s : Mixed18.SieveInfty) : Mixed ↔ Concrete23 :=
  ⟨trace s,fun v => ⟨s.choose,reverse s v s.choose⟩⟩

theorem iff_same (D : Original.Bases) (s : Journals.LargeSieve) :
    SameOn D ↔ Samples.Same D := by
  unfold Samples.Same SameOn
  refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun b => forall_congr' fun h => forall_congr' fun n =>
    forall_congr' fun hh => forall_congr' fun hn => forall_congr' fun _ => ?_
  exact (Read19.same D s b hh hn).trans
    (Samples.reconstruct (Rotate.sieve D (s D)) (D.atQ q).area hh hn).symm

theorem data (s : Mixed18.SieveInfty) (v : Mixed) (a : Same) :
    T17Data ∧ F07Data := by
  obtain ⟨D,u⟩ := a
  have t := Mixed18.sieve s
  exact Samples.data D (t D) ((Samples.iff_trace D (t D)).mp (trace s v))
    ((iff_same D t).mp u)

theorem at_chart (s : Mixed18.SieveInfty) :
    Mixed ↔ ClassicalTrace.AtChart true := by
  have t := Journals.sieve_iff.mp (Mixed18.sieve s)
  have z := Original.bases_iff.mp ⟨s.choose⟩
  rw [iff_trace s,ClassicalTrace.iff_mixed t,and_iff_right z]

theorem both (s : Mixed18.SieveInfty) :
    (Mixed ∧ Same) ↔ (ClassicalTrace.AtChart true ∧ ClassicalTrace.AtChart false) := by
  have t := Mixed18.sieve s
  rw [ClassicalTrace.iff_both (Journals.sieve_iff.mp t)]
  constructor
  · rintro ⟨v,D,a⟩
    exact (Samples.iff_two D (t D)).mpr
      ⟨(Samples.iff_trace D (t D)).mp (trace s v),(iff_same D t).mp a⟩
  intro j
  obtain ⟨u,a⟩ := (Samples.iff_two s.choose (t s.choose)).mp j
  exact ⟨(iff_trace s).mpr ((Samples.iff_trace s.choose (t s.choose)).mpr u),
       s.choose,(iff_same s.choose t).mpr a⟩

#print axioms trace
#print axioms data
#print axioms both
#print axioms iff_trace
#print axioms at_chart

end Trace19
end R19
end GoldbachBelowTwo.Hydra051.Independent
