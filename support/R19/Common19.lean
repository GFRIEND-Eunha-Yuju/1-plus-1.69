import Separate10
import Trace19
import Infinity13
import Forum19
import Reuse19
import Paper19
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
namespace Common19
/-- A single ordinary pair per level for all diagonal and spectral series.
No mixed trace, tests, signs, or frequencies occur before its choice. -/
def Infty (q : ℕ) [NeZero q] (D : Article4.Pair q) : Prop :=
  ∀ h : ℕ, 0 < h → FDiagonal D.F q h ∧
    NegativeSeries D.F q h (infinityCol q h) ∧ Plus D.F D.K q h (sameII q h)

/-- One pair serves all mixed tests with the canonical incident columns. -/
def AcrossAll (q : ℕ) [NeZero q] (D : Article4.Pair q) : Prop :=
  ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f, FoldPairs.test f →
    Across q D.F D.K b h n f
      (FoldPairs.product (printed (E02.c q) h) (printed (E02.d q) (Review101.idx b n)))

def Uniform : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ D : Article4.Pair q, Infty q D ∧ AcrossAll q D

theorem fixed (s : Mixed18.SieveInfty) (a : ClassicalTrace.AtChart false)
    (q : ℕ) [NeZero q] : ∃ D : Article4.Pair q, Infty q D := by
  have sv := Rotate.sieve s.choose s.choose_spec
  obtain ⟨A,J,t⟩ := Forum19.levels s a q
  refine ⟨A.toPair,?_⟩
  intro h hh
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  have val := (G13.exact_at Proven.topa A J hh).mp (t h hh)
  obtain ⟨mi,pl⟩ := R10.Local.axes Proven.topa sv A hh val
  exact ⟨G19.diagonal_all sv A.S hh,
    neg_axis mi (fun j ↦ Eventually.of_forall (infinityCol_rawF q h j)),
    pos_axis pl (fun l _ ↦ Eventually.of_forall (sameII_rawF q h l))⟩

theorem across (s : Mixed18.SieveInfty) (mix : Concrete23)
    (q : ℕ) [NeZero q] (D : Article4.Pair q) : AcrossAll q D := by
  have sv := Rotate.sieve s.choose s.choose_spec
  have page := R10.Kuz.Fiber.reverse Proven.topa sv mix
  intro b h n hh hn f hf
  have cross := R10.Local.on_pair Proven.topa page sv D b hh hn hf
  exact E05.across_fixed (spatial_constructed q) cross (E02.enum q) EventuallyEq.rfl
    (E02.charts q).1 (E02.charts q).2 hh hn

theorem joint (s : Mixed18.SieveInfty) (v : Trace19.Mixed)
    (a : ClassicalTrace.AtChart false) : Uniform := by
  intro q hq
  obtain ⟨D,t⟩ := fixed s a q
  exact ⟨D,t,across s (Trace19.trace s v) q D⟩

theorem extract_data (u : Uniform) : T17Data ∧ F07Data := by
  constructor
  · intro q hq b f hf h n hh hn
    obtain ⟨D,t,c⟩ := u q
    obtain ⟨fd,mi,pl⟩ := t h hh
    refine ⟨D.F,D.K,D.base.discrete,_,E02.U q,E02.c q,E02.d q,D.ei,D.ew,
      fun i ↦ ⟨_,D.base.cusp i⟩,?_,(E02.charts q).1,(E02.charts q).2,G19.squared q,
      Reuse19.diag D.F hh fd,Reuse19.minus D.F hh mi,
      fun _ ↦ ⟨fun w i ↦ (D.hol w).cusp i,Reuse19.plus D.F D.K hh pl⟩,c b h n hh hn f hf⟩
    filter_upwards [E01.smooth_actual q] with t ht hp j
    exact (ht hp (E02.enum q j)).1
  · intro q hq h hh
    obtain ⟨D,t,_⟩ := u q
    exact ⟨D.F,D.K,D.base,D.ei,D.ew,D.hol,E01.classicalRows q,t h hh⟩

theorem from_journals (s : Mixed18.SieveInfty) (v : ClassicalTrace.AtChart true)
    (a : ClassicalTrace.AtChart false) : Uniform ∧ T17Data ∧ F07Data ∧ Concrete23 := by
  have m := Paper19.mixed_from_journal s v
  have u := joint s m a
  exact ⟨u,(extract_data u).1,(extract_data u).2,Trace19.trace s m⟩

#print axioms fixed
#print axioms across
#print axioms joint
#print axioms extract_data
#print axioms from_journals
end Common19
end R19
end GoldbachBelowTwo.Hydra051.Independent
