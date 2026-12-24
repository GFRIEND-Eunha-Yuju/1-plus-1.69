import Step11
import H11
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
open PrimeStep H11
variable {q : ℕ} [NeZero q] {H : HolData} {f : ℝ → ℂ}

def UpDual (q : ℕ) [NeZero q] (H : HolData) (k : W) (p h n : ℕ) : Prop :=
  ∃ M : Matrix (Ix H k) (Ix H k) ℂ,
    (∀ i, col H 1 k (p*h) i = ∑ j, M i j * col H 1 k h j) ∧
    (∀ j, col H (fricke q (NeZero.pos q)) k (p*n) j =
      ∑ i, conj (M i j) * col H (fricke q (NeZero.pos q)) k n i)

def HolAction (q : ℕ) [NeZero q] (H : HolData) : Prop :=
  ∀ (p h n : ℕ), p.Prime → 0 < h → 0 < n → ∀ k : W,
    if p ∣ q then UpDual q H k p h n else H11.Dual q H k p h n

theorem up_row {k : W} {p h n : ℕ} (u : UpDual q H k p h n)
    (b : Bool) (f : ℝ → ℂ) : H11.row q H b f (p*h) n k = H11.row q H b f h (p*n) k := by
  obtain ⟨M,r,s⟩ := u
  unfold H11.row H11.entry
  rw [funext r,funext s,H11.transfer]

theorem hol (s : Sieve) (a : B2.AreaHol q H) (b : Bool) (d : HolAction q H)
    (hf : FoldPairs.test f) : Recurs q (fun x y => R10.Kuz.hol q H b x y f) := by
  intro p h n hp hh hn
  by_cases bad : p ∣ q
  · simp only [PrimeStep.lower,bad,ite_true,add_zero]
    rw [H11.hol_eq,H11.hol_eq]
    apply tsum_congr
    intro k
    exact up_row (by simpa only [bad,ite_true] using d p h n hp hh hn k) b f
  · simp only [PrimeStep.lower,bad,ite_false]
    apply hol_four (selected (classical_large (unpack s))) a b hp.pos hh hn hf
    intro k
    simpa only [bad,ite_false] using d p h n hp hh hn k
#print axioms up_row
#print axioms hol
end Moves
end R11
end GoldbachBelowTwo.Hydra051.Independent
