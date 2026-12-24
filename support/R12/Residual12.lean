import Maass12
import Forum11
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
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Remainder
open R11.Sampling R11.Moves R11.PrimeStep R10.Kuz
variable {q : ℕ} [NeZero q] {f : ℝ → ℂ}

def other (q : ℕ) [NeZero q] (H : HolData) (J : Incident q) (b : Bool)
    (f : ℝ → ℂ) (h n : ℕ) : ℂ :=
  Kuz.continuous J b h n (Kuz.transform b f) + Kuz.hol q H b h n f

def Tail : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (X : ℝ) (f : ℝ → ℂ), Window X f →
    ∃ (H : HolData) (J : Incident q), B2.AreaHol q H ∧ Recurs q (other q H J b f)

omit [NeZero q] in
theorem cancel {F G : ℕ → ℕ → ℂ} (hf : Recurs q F) :
    Recurs q (fun h n => F h n + G h n) ↔ Recurs q G := by
  refine ⟨?_, hf.add⟩
  intro ht p h n hp hh hn
  have a := hf p h n hp hh hn
  have c := ht p h n hp hh hn
  unfold PrimeStep.lower at a c ⊢
  split_ifs at * <;> linear_combination c - a

theorem on_frame (u : Topa24) (s : Sieve) (C : Spatial.CuspBasis q)
    (H : HolData) (J : Incident q) (b : Bool) (hf : FoldPairs.test f) :
    Recurs q (side C H J b f) ↔ Recurs q (other q H J b f) := by
  have a : side C H J b f = (fun h n => Fiber.maass C b h n (Kuz.transform b f) + other q H J b f h n) := by
    funext h n
    exact add_assoc _ _ _
  rw [a]
  exact
    (cancel (G := other q H J b f) (Action.maass_recursion u s C b hf))

theorem all_rows (u : Topa24) (s : Sieve) (C : Spatial.CuspBasis q)
    (H : HolData) (J : Incident q) (b : Bool) (hf : FoldPairs.test f) :
    (∀ h n, 0 < h → 0 < n → geo q b h n f = side C H J b f h n) ↔
      FirstRow C H J b f ∧ Recurs q (other q H J b f) := by
  rw [Moves.law C H J b hf, on_frame u s C H J b hf]

theorem split (u : Topa24) (s : Sieve) (D : Original.Bases) :
    Recurrence ↔ Tail := by
  constructor
  · intro e q hq b X f w
    obtain ⟨C,H,J,a,d⟩ := e q b X f w
    exact ⟨H,J,a,(on_frame u s C H J b w.2.1).mp d⟩
  · intro e q hq b X f w
    obtain ⟨H,J,a,d⟩ := e q b X f w
    exact ⟨D q,H,J,a,(on_frame u s (D q) H J b w.2.1).mpr d⟩

theorem iff_initial (u : R10.Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ Initial ∧ Tail := by
  rw [Sampling.exact_initial u s]
  obtain ⟨D,ds⟩ := s
  rw [split (R10.Journal.kernels.mp u)
    (Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds))) D]

def Channels : Prop :=
  (∀ (q : ℕ) [NeZero q] (b : Bool), ∃ J : Incident q, ContinuousAction J b) ∧
  (∀ (q : ℕ) [NeZero q], ∃ H : HolData, B2.AreaHol q H ∧ HolAction q H)

theorem tail_of_channels (u : Topa24) (s : Sieve) (d : Channels) : Tail := by
  intro q hq b X f w
  obtain ⟨J,i⟩ := d.1 q b
  obtain ⟨H,a,k⟩ := d.2 q
  exact ⟨H,J,a,(Moves.cont u i w.2.1).add (Moves.hol s a b k w.2.1)⟩

#print axioms cancel
#print axioms on_frame
#print axioms all_rows
#print axioms split
#print axioms iff_initial
#print axioms tail_of_channels
end Remainder
end R12
end GoldbachBelowTwo.Hydra051.Independent
