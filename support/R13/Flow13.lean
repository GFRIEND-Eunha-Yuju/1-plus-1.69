import Moves13
import Columns13
import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Absolute
open R11.Moves R11.PrimeStep R11.H12 R10.Kuz
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {f : ℝ → ℂ}

theorem terms (J : Incident q) (b : Bool) (u : PerTest) (hf : FoldPairs.test f)
    (h n : ℕ) (j : J.ι) :
    Integrable (H12.term J b h n (kernel151 b f) j) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · unfold H12.term
    simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold H12.term
    simp
  cases b
  · exact waves u J false hh hn hf j
  · exact waves u J true hh hn hf j

theorem recurrence {J : Incident q} {b : Bool} (u : PerTest)
    (d : Moves.ContinuousAction J b) (hf : FoldPairs.test f) :
    Recurs q (fun x y => Kuz.continuous J b x y (transform b f)) := by
  intro p h n hp hh hn
  have e := H12.continuous_four_ae J b h n (p*h) (down q p h) (p*n) (down q p n)
    (kernel151 b f) (terms J b u hf _ _) (terms J b u hf _ _)
    (terms J b u hf _ _) (terms J b u hf _ _) (d p hp h n hh hn)
  have z (a : ℕ) : Kuz.continuous J b 0 a (kernel151 b f) = 0 := by
    simp [Kuz.continuous]
  have z' (a : ℕ) : Kuz.continuous J b a 0 (kernel151 b f) = 0 := by
    simp [Kuz.continuous]
  simp only [Kuz.normalized]
  rw [← eval_down (q:=q) p h (fun x => Kuz.continuous J b x n (kernel151 b f)) (z n),
      ← eval_down (q:=q) p n (fun y => Kuz.continuous J b h y (kernel151 b f)) (z' h)]
  exact e

theorem identify (u : PerTest) (J : Incident q) (b : Bool) (hf : FoldPairs.test f)
    {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    Kuz.continuous J b h n (Kuz.transform b f) = Axis.value q b f h n := by
  rw [Axis.value,← J.axis_eq b hh hn,← Page.swap J b h n f (waves u J b hh hn hf)]
  simp only [Kuz.continuous,Kuz.normalized,Page.continuous,← Finset.mul_sum]
  cases b <;> rfl

theorem every (u : PerTest) : Axis.AllBalance := by
  intro q hq b f hf
  obtain ⟨J,_⟩ := R7.D08.all_real q
  exact (Axis.recurs_congr fun _ _ hh hn => identify u J b hf hh hn).mp
    (recurrence u (Cusp.action_eis J b) hf)

#print axioms terms
#print axioms recurrence
#print axioms identify
#print axioms every
end Absolute
end R13
end GoldbachBelowTwo.Hydra051.Independent
