import Maa11
import H12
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
open H12
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {f : ℝ → ℂ}

def ContinuousAction (J : Incident q) (b : Bool) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ h n : ℕ, 0 < h → 0 < n →
  ∀ᵐ t : ℝ, ∃ M : Matrix J.ι J.ι ℂ,
    M.mulVec (X J t h) = X J t (p*h) + X J t (down q p h) ∧
    M.conjTranspose.mulVec (Y J b t n) = Y J b t (p*n) + Y J b t (down q p n)

theorem cont {J : Incident q} {b : Bool} (u : Topa24)
    (d : ContinuousAction J b) (hf : FoldPairs.test f) :
    Recurs q (fun x y => Kuz.continuous J b x y (transform b f)) := by
  intro p h n hp hh hn
  have e := H12.continuous_four_ae J b h n (p*h) (down q p h) (p*n) (down q p n)
    (kernel151 b f) (term_integrable J b u hf _ _) (term_integrable J b u hf _ _)
    (term_integrable J b u hf _ _) (term_integrable J b u hf _ _) (d p hp h n hh hn)
  have z (a : ℕ) : Kuz.continuous J b 0 a (kernel151 b f) = 0 := by
    simp [Kuz.continuous]
  have z' (a : ℕ) : Kuz.continuous J b a 0 (kernel151 b f) = 0 := by
    simp [Kuz.continuous]
  simp only [Kuz.normalized]
  rw [← eval_down (q:=q) p h (fun x => Kuz.continuous J b x n (kernel151 b f)) (z n),
      ← eval_down (q:=q) p n (fun y => Kuz.continuous J b h y (kernel151 b f)) (z' h)]
  exact e

#print axioms cont
end Moves
end R11
end GoldbachBelowTwo.Hydra051.Independent
