import Back10
import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest


namespace Kuz.Fiber
open R8
theorem all_iff (u : Topa24) (s : Sieve) :
    OneTest ↔ Spatial.SpectralBases ∧ Concrete23 := by
  constructor
  · exact fun v => ⟨bases v,F06.concrete u (one u s v) s⟩
  · rintro ⟨e,c⟩
    apply of_all e
    intro q hq b h n hh hn f hf C H J a
    exact (raw C H J a b hh hn hf).mp (back u s c _ b hh hn hf)

/-- The space of inputs to the number-theoretic step requires exactly the
mixed scalar identity once the kernel estimates and large sieve are fixed. -/
theorem printed_iff (u : Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ OneTest := by
  obtain ⟨D,ds⟩ := s
  exact exact_residual.trans (iff_test D (Journal.kernels.mp u) ((G17.diBound_iff D).mpr ds))

theorem universal_iff (u : Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ AllTests := by
  rw [printed_iff u s]
  obtain ⟨D,ds⟩ := s
  have w := Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds))
  exact ⟨all (Journal.kernels.mp u) w,of_all (Original.bases_iff.mp ⟨D⟩)⟩

#print axioms all_iff
#print axioms printed_iff
#print axioms universal_iff
#check @all_iff
#check @printed_iff
#check @universal_iff
end Kuz.Fiber
end R10
end GoldbachBelowTwo.Hydra051.Independent
