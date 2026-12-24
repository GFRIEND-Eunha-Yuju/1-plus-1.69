import Lift11
import H03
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

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open scoped BigOperators
open GoldbachBelowTwo.Spectral (ePhase)
namespace Selberg
variable {c p : ℕ} [NeZero c]

theorem total_one (c : ℕ) [NeZero c] (a b : ℤ) : total c 1 a b = kloosterman a b c := by
  simpa only [total,packet,Nat.cast_one] using (H03.sum_ePhase_eq_kloosterman (c:=c) a b)

theorem split_K (c p : ℕ) [NeZero c] (a b : ℤ) :
    total c p a b = kloosterman a (p*b) c + rest c p a b := by
  rw [split_total,← one,total_one]

theorem exchange (c p : ℕ) [NeZero c] (a b : ℤ) :
    kloosterman (p*a) b c + rest c p b a = kloosterman a (p*b) c + rest c p a b := by
  rw [H03.kloosterman_symm (p*a) b,← split_K,← split_K,swap]

variable [NeZero p] [NeZero (p*c)]

def shift (x : ZMod c) (j : ZMod p) : ZMod (p*c) :=
    (x.val : ZMod (p*c)) + c * (j.val:ZMod (p*c))

theorem block (x y : ZMod c) (a b : ℤ)
    (osc : ∀ z : ZMod (p*c), (∑ j : ZMod p, ePhase (p*c)
      (z + (b:ZMod (p*c)) * c * j.val)) =
      if (p:ℤ) ∣ b then (p:ℂ) * ePhase (p*c) z else 0) :
    (∑ j : ZMod p, packet (p*c) p a b (lift p x) (shift y j)) =
      if (p:ℤ) ∣ b then (p:ℂ)*packet c 1 a (b/p) x y else 0 := by
  unfold packet shift
  simp only [condition,Nat.cast_one]
  by_cases h : x*y = 1
  · simp only [ite_eq_left h]
    rw [show (fun j : ZMod p => ePhase (p*c)
         ((a:ZMod (p*c))*lift p x+(b:ZMod (p*c))*((y.val:ZMod (p*c)) + c*j.val))) =
       (fun j : ZMod p => ePhase (p*c)
         ((a:ZMod (p*c))*lift p x+(b:ZMod (p*c))*y.val + (b:ZMod (p*c))*c*j.val)) by
          funext j; congr 1; ring,osc]
    split_ifs with d
    · have hr := phase_reduce p a (b/p) x y
      rw [Int.mul_ediv_cancel' d] at hr
      rw [hr]
    · rfl
  · simp [h]
#print axioms exchange
#print axioms block
end Selberg
end R11
end GoldbachBelowTwo.Hydra051.Independent
