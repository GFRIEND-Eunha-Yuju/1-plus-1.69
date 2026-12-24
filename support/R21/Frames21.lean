import Seed21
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
namespace R21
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
namespace Frames21
open R18.ClassicalTrace
variable {q : ℕ} [NeZero q] {n : ℕ}

/-- Only the first incoming mode is used. The chart may be chosen after
the level, sign, outgoing mode and test. -/
def Row (b : Bool) : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∀ g, FoldPairs.test g →
    ∃ A : Frame q true,
      Tendsto (spect A b 1 n g) atTop (𝓝 (Kuz.geo q b 1 n g))

def Plus : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∀ g, FoldPairs.test g →
    ∃ A : Frame q true, Tendsto (spect A false 1 n g) atTop (𝓝 (Signs20.positiveValue q 1 n g))

def Seeds : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n →
    ∃ A : Frame q true, Seed21.Caps A n ∧ Seed21.Bilinear A n

theorem plus_iff : Plus ↔ Row false := by
  unfold Plus Row
  refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun n =>
    forall_congr' fun hn => forall_congr' fun g => forall_congr' fun hg => ?_
  rw [Signs20.evaluate q one_pos hn hg]

theorem spectral_limit (A : Frame q true) (hn : 0 < n)
    (cap : Seed21.Caps A n) (pair : Seed21.Bilinear A n) {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    Tendsto (spect A true 1 n g) atTop (𝓝 (Kuz.geo q true 1 n g)) := by
  have t := Seed21.transfer hn cap pair hg
  rw [OrbitSum19.unfold_packet one_pos hn hg] at t
  refine t.congr' (Eventually.of_forall fun N => ?_)
  have he : holPart A true 1 n g N = 0 := by simp [holPart, P13.printedWeight]
  rw [spect,he,add_zero,Joint20.finite A 1 n hg N]

theorem minus (s : Seeds) : Row true := by
  intro q _ n hn g hg
  obtain ⟨A,c,p⟩ := s q n hn
  exact ⟨A,spectral_limit A hn c p hg⟩

theorem journal_row (v : R18.ClassicalTrace.AtChart true) (b : Bool) : Row b := by
  intro q _ n hn g hg
  obtain ⟨A,t⟩ := v q
  refine ⟨A,?_⟩
  have h := to_spectral (t b 1 n one_pos hn g hg) (geom_limit q true b one_pos hn hg)
  rw [N06.side] at h
  exact h

theorem mixed (s : Mixed18.SieveInfty) (hm : Row true) (hp : Row false) : Trace19.Mixed := by
  obtain ⟨D,d⟩ := s
  have L := Mixed18.sieve ⟨D,d⟩
  have sv := Rotate.sieve D d
  have di := Journals.sieve_iff.mp L
  have z := Original.bases_iff.mp ⟨D⟩
  have rb : ∀ b, Row b := by intro b;cases b;exact hp;exact hm
  refine ⟨D,?_⟩
  intro q _ b n hn
  apply (Read19.mixed D L b one_pos hn).mpr
  intro f hf
  obtain ⟨A,a⟩ := rb b q n hn f hf
  have e := tendsto_nhds_unique a (Q10.spec_mixed di z A b one_pos hn hf)
  let P := (R7.fixed (classical_large (unpack sv)) q).toPair
  exact (Sampling.frame Proven.topa sv b one_pos hn hf (D q) (D.atQ q).H
    (D.atQ q).J (D.atQ q).area P).mpr
    ((Sampling.frame Proven.topa sv b one_pos hn hf A.C A.H A.J A.area P).mp e)

theorem assemble (s : Mixed18.SieveInfty) (neg : Seeds) (pos : Plus) : Signs20.SpatialPair :=
  Signs20.of_mixed s (mixed s (minus neg) (plus_iff.mp pos))

theorem trace (s : Mixed18.SieveInfty) (neg : Seeds) (pos : Plus) : Concrete23 :=
  Signs20.trace s (assemble s neg pos)

theorem from_paper (s : Mixed18.SieveInfty) (v : R18.ClassicalTrace.AtChart true) : Signs20.SpatialPair :=
  Signs20.of_mixed s (mixed s (journal_row v true) (journal_row v false))
#print axioms plus_iff
#print axioms spectral_limit
#print axioms minus
#print axioms journal_row
#print axioms mixed
#print axioms trace
#print axioms from_paper
end Frames21
end R21
end GoldbachBelowTwo.Hydra051.Independent
