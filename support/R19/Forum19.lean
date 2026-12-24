import Separate10
import Trace19
import Infinity13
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
namespace Forum19
open TwoCusps
attribute [local instance] Incident.fin

/-- Supply the same-cusp values for all levels, including one, from the
infinity chart alone. The frame is independent of h, n and the test. -/
theorem levels (s : Mixed18.SieveInfty) (a : ClassicalTrace.AtChart false)
    (q : ℕ) [NeZero q] :
    ∃ (A : R7.Level q) (J : Incident q), ∀ h : ℕ, 0 < h → SamePage.values A J h := by
  obtain ⟨C,t⟩ := a q
  have di := Journals.sieve_iff.mp (Mixed18.sieve s)
  have z := ClassicalTrace.bases a
  refine ⟨Fiber.level C.C C.H C.J C.area,C.J,?_⟩
  intro h hh n hn f hf
  have e := fun b => (ClassicalTrace.intrinsic di z C b hh hn hf).mp (t b h n hh hn f hf)
  constructor
  · rw [negative,same_integral]
    have k := e true
    rw [identity,same_discrete C.C true hh hn,show TwoCusps.regular q C.H false true h n f = 0 by simp [TwoCusps.regular],
      add_zero] at k
    exact k
  · rw [same_integral]
    have k := e false
    rw [identity,same_discrete C.C false hh hn] at k
    exact k

/-- Both axes use the same data at every frequency, including level one. -/
theorem axes (s : Mixed18.SieveInfty) (a : ClassicalTrace.AtChart false) : R8.II := by
  obtain ⟨D,d⟩ := s
  have sv := Rotate.sieve D d
  intro q hq h hh
  obtain ⟨A,J,t⟩ := levels ⟨D,d⟩ a q
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  have u := Proven.topa
  have val := (G13.exact_at u A J hh).mp (t h hh)
  obtain ⟨mi,pl⟩ := R10.Local.axes u sv A hh val
  exact ⟨A,neg_axis mi (fun j ↦ Eventually.of_forall (infinityCol_rawF q h j)),
    pos_axis pl (fun l _ ↦ Eventually.of_forall (sameII_rawF q h l))⟩

theorem data (s : Mixed18.SieveInfty) (a : ClassicalTrace.AtChart false) : F07Data :=
  R10.Local.forum_separate (Rotate.sieve s.choose s.choose_spec) (axes s a)

#print axioms levels
#print axioms axes
#print axioms data
end Forum19
end R19
end GoldbachBelowTwo.Hydra051.Independent
