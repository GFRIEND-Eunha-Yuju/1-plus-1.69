import H17
import Step11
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
open PrimeStep
open R10.Kuz
open H17
variable {q : ℕ} [NeZero q] {f : ℝ → ℂ}
def down (q p m : ℕ) : ℕ :=
  if p ∣ q then 0 else if p ∣ m then m / p else 0

omit [NeZero q] in
theorem eval_down (p m : ℕ) (g : ℕ → ℂ) (z : g 0 = 0) :
    g (down q p m) = PrimeStep.lower q p m g := by
  unfold down PrimeStep.lower
  split_ifs <;> simp only [z]

def MaaAction (C : Spatial.CuspBasis q) (b : Bool) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ a : ℝ, ∃ A : Block C a → Block C a → ℂ,
    (∀ (i : Block C a) (m : ℕ), X C i (p*m) + X C i (down q p m) =
      ∑' j, A i j * X C j m) ∧
    (∀ (i : Block C a) (m : ℕ),
      Y C i (signed b (p*m)) + Y C i (signed b (down q p m)) =
        ∑' j, conj (A j i) * Y C j (signed b m))

theorem maa {C : Spatial.CuspBasis q} {b : Bool} (u : Topa24) (s : Sieve)
    (d : MaaAction C b) (hf : FoldPairs.test f) :
    Recurs q (fun x y => Fiber.maass C b x y (transform b f)) := by
  intro p h n hp hh hn
  have e := H17.four_eq_of_adjoint C u s b (p * ·) (down q p) (d p hp) h n hf
  rw [← eval_down (q:=q) p h (fun x => Fiber.maass C b x n (transform b f)) (by simp [Fiber.maass]),
      ← eval_down (q:=q) p n (fun y => Fiber.maass C b h y (transform b f)) (by simp [Fiber.maass])]
  exact e

#print axioms maa
end Moves
end R11
end GoldbachBelowTwo.Hydra051.Independent
