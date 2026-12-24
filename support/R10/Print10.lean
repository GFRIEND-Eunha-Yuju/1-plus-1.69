import Line10
import G12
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

namespace Kuz
open G12
variable (D : Original.Bases)

/-- The J transform takes its continuous value at the central point. -/
def transform (b : Bool) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  if b then kRaw f z else if z = 0 then jZero f else jRaw f z

theorem normalized (b : Bool) (f : ℝ → ℂ) : transform b f = kernel151 b f := by
  funext z
  cases b
  · by_cases e : z = 0
    · subst z
      simpa [transform] using (at_zero f).1.symm
    · simp [transform,j_eq f e,e]
  · exact (k_eq f z).symm

def equality (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  geo q b h n f =
    maass D q b h n (transform b f) +
    continuous (D.atQ q).J b h n (transform b f) +
    hol q (D.atQ q).H b h n f

def Restricted : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ X : ℝ, 0 < X → ∀ f, FoldPairs.test f →
    tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
    equality D q b h n f

def Full : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ f, FoldPairs.test f → equality D q b h n f

theorem restricted_iff : Restricted D ↔ Original.Kuznetsov D := by
  unfold Restricted Original.Kuznetsov
  refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun b =>
    forall_congr' fun h => forall_congr' fun n => forall_congr' fun hh =>
    forall_congr' fun hn => forall_congr' fun X => forall_congr' fun hX =>
    forall_congr' fun f => forall_congr' fun hf => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  rw [equality,normalized]
  exact (line_iff D b hh hn hf).symm

theorem iff_full (u : Topa24) (s : Original.diBound D) : Restricted D ↔ Full D := by
  constructor
  · intro v q hq b h n hh hn f hf
    rw [equality,normalized]
    have r := Spatial.restore (Original.sieve D s)
    exact (line_iff D b hh hn hf).mp (Paper.on_all u r
      (Original.one D u r ((restricted_iff D).mp v)) _ b hh hn hf)
  · exact fun v q _ b h n hh hn _ _ f hf _ _ => v q b h n hh hn f hf

theorem concrete (u : Topa24) (s : Original.diBound D) (v : Restricted D) : Concrete23 :=
  Original.trace D u s ((restricted_iff D).mp v)
#print axioms restricted_iff
#print axioms iff_full
#print axioms concrete
end Kuz
end R10
end GoldbachBelowTwo.Hydra051.Independent
