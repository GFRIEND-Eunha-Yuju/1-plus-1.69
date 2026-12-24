import Weak17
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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Approx
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Truncated
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

def Mixed (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n →
    ∀ (c : AdmC q) (f : ℝ → ℂ), FoldPairs.test f → White f → UnitAt q 1 n c f →
      Agreement D q true b 1 n f

def Same (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    Rows14.supported q h →
    ∀ (c : E11.Moduli q) (f : ℝ → ℂ), FoldPairs.test f → White f →
      (∀ d, f (Samples.pt q h n d) = if d = c then 1 else 0) →
        Agreement D q false b h n f

theorem iff_trace (D : Original.Bases) (s : Rotate.Infinity D) :
    Mixed D ↔ Concrete23 := by
  constructor
  · intro v
    apply (Minimal.trace_iff ⟨D,(Rotate.theorem2 D).mpr s⟩).mpr
    apply Special.initial.mpr
    intro q _ b n hn c f hf hw e
    let H := (D.atQ q).H
    let J := classicalFamily q
    have a : B2.AreaHol q H := (D.atQ q).area
    have y := (at_classical D s q true b one_pos hn hf).mp (v q b n hn c f hf hw e)
    rw [TwoCusps.identity,TwoCusps.at_W (D q) H J a b one_pos hn] at y
    refine ⟨D q,H,J,a,?_⟩
    rw [← Sampling.unit_geo b e]
    exact y
  intro v q _ b n hn _ f hf _ _
  exact (at_classical D s q true b one_pos hn hf).mpr
    ((Canon.mixed_chart D s).mp v q (D q) (D.atQ q).H (classicalFamily q)
      (D.atQ q).area b 1 n one_pos hn f hf)

theorem iff_same (D : Original.Bases) (s : Rotate.Infinity D) :
    Same D ↔ Samples.Same D := by
  refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun b => forall_congr' fun h => forall_congr' fun n =>
    forall_congr' fun hh => forall_congr' fun hn => forall_congr' fun _ => ?_
  rw [Samples.atoms]
  refine forall_congr' fun c => forall_congr' fun f => forall_congr' fun hf =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  exact (at_classical D s q false b hh hn hf).trans
    (Canon.change (Rotate.sieve D s) q (D q) (D q) (D.atQ q).H (D.atQ q).H (classicalFamily q)
      (D.atQ q).J (D.atQ q).area (D.atQ q).area b hh hn hf)

theorem iff_formula (D : Original.Bases) (s : Rotate.Infinity D) :
    Formula D ↔ Mixed D ∧ Same D := by
  rw [ClassicalSeries.iff_samples D s, iff_trace D s, Samples.iff_trace D s, iff_same D s]

theorem data (D : Original.Bases) (s : Rotate.Infinity D) (v : Mixed D) (a : Same D) :
    T17Data ∧ F07Data :=
  Samples.data D s ((Samples.iff_trace D s).mp ((iff_trace D s).mp v)) ((iff_same D s).mp a)

#print axioms iff_trace
#print axioms iff_same
#print axioms iff_formula
#print axioms data
end Approx
end R17
end GoldbachBelowTwo.Hydra051.Independent
