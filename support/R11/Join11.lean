import Law11
import Hol11
import Cont11
import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Moves
open PrimeStep R10.Kuz
variable {q : ℕ} [NeZero q] {f : ℝ → ℂ}
theorem actions {C : Spatial.CuspBasis q} {H : HolData} {J : Incident q} {b : Bool}
    (u : Topa24) (s : Sieve) (a : B2.AreaHol q H) (d : MaaAction C b)
    (i : ContinuousAction J b) (k : b = false → HolAction q H) (hf : FoldPairs.test f) :
    Recurs q (side C H J b f) := by
  have z : Recurs q (fun h n => R10.Kuz.hol q H b h n f) := by
    cases b
    · exact hol s a false (k rfl) hf
    · intro p h n _ _ _
      simp [R10.Kuz.hol,PrimeStep.lower]
  exact ((maa u s d hf).add (cont u i hf)).add z

def Witness : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (X : ℝ) (f : ℝ → ℂ), Window X f →
    ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
      FirstRow C H J b f ∧ MaaAction C b ∧ ContinuousAction J b ∧ (b = false → HolAction q H)

theorem local_of_actions (u : Topa24) (s : Sieve) (w : Witness) : Local := by
  intro q hq b X f hf
  obtain ⟨C,H,J,a,r,d,i,k⟩ := w q b X f hf
  exact ⟨C,H,J,a,r,actions u s a d i k hf.2.1⟩

theorem concrete (u : Topa24) (s : Sieve) (w : Witness) : Concrete23 :=
  F06.concrete u (Fiber.one u s (one (local_of_actions u s w))) s

theorem from_first (u : Topa24) (s : Sieve) (w : Witness) : Fiber.AllTests :=
  Fiber.all u s (one (local_of_actions u s w))

#print axioms actions
#print axioms local_of_actions
#print axioms concrete
#print axioms from_first
end Moves
end R11
end GoldbachBelowTwo.Hydra051.Independent
