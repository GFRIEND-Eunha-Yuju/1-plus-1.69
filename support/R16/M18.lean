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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace M18

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open WitnessMove Paper39 P39

private theorem transfer (D E : Original.Bases)
    (eqM : ∀ (q : ℕ) [NeZero q] (N n : ℕ), 1 ≤ N → 0 < n →
      R15.Ranges.M D q N n = R15.Ranges.M E q N n)
    (eqH : ∀ (q : ℕ) [NeZero q] (N n : ℕ), 1 ≤ N → 0 < n →
      R15.Ranges.H D q N n = R15.Ranges.H E q N n) :
    (Original.Point D → Original.Point E) ∧
    (R15.L16.MaassNat D → R15.L16.MaassNat E) ∧
    (Original.Hol D → Original.Hol E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h ε hε
    obtain ⟨A, B, bound⟩ := h ε hε
    refine ⟨A, B, ?_⟩
    intro q _ _level N hN n hn
    change R15.Ranges.M E q N n ≤ A * R15.Ranges.T q N n ε ∧
      R15.Ranges.H E q N n ≤ B * R15.Ranges.T q N n ε
    rw [← eqM q N n hN hn, ← eqH q N n hN hn]
    exact bound q N hN n hn
  · intro h ε hε
    obtain ⟨C, bound⟩ := h ε hε
    refine ⟨C, ?_⟩
    intro q _ N hN n hn
    change R15.Ranges.M E q N n ≤ C * _ * _ * _
    rw [← eqM q N n hN hn]
    exact bound q N hN n hn
  · intro h ε hε
    obtain ⟨C, bound⟩ := h ε hε
    refine ⟨C, ?_⟩
    intro q hq
    let _ : NeZero q := ⟨hq.ne'⟩
    intro N hN n hn
    have h1 : 1 ≤ N := le_trans (by decide : 1 ≤ (2 : ℕ)) hN
    change B5.qMoment (E.atQ q).H N n ≤ C * _ * _
    rw [R15.Ranges.hol_scale E hn, ← eqH q N n h1 hn, ← R15.Ranges.hol_scale D hn]
    exact bound q hq N hN n hn

/-- Equality of both masses on positive natural windows transports all three estimates. -/
theorem three (D E : Original.Bases)
    (eqM : ∀ (q : ℕ) [NeZero q] (N n : ℕ), 1 ≤ N → 0 < n →
      R15.Ranges.M D q N n = R15.Ranges.M E q N n)
    (eqH : ∀ (q : ℕ) [NeZero q] (N n : ℕ), 1 ≤ N → 0 < n →
      R15.Ranges.H D q N n = R15.Ranges.H E q N n) :
    (G14.First D ∧ G14.Third D ↔ G14.First E ∧ G14.Third E) ∧
    (G15.BHM215 D ↔ G15.BHM215 E) ∧ (G16.Hol D ↔ G16.Hol E) := by
  have f := transfer D E eqM eqH
  have g := transfer E D
    (by intro q _ N n hN hn; exact (eqM q N n hN hn).symm)
    (by intro q _ N n hN hn; exact (eqH q N n hN hn).symm)
  rw [G14.point_iff D, G14.point_iff E, G15.bhm215_iff D, G15.bhm215_iff E,
    R15.L16.maass_iff_maassNat D, R15.L16.maass_iff_maassNat E, G16.hol_iff D, G16.hol_iff E]
  exact ⟨⟨f.1, g.1⟩, ⟨f.2.1, g.2.1⟩, ⟨f.2.2, g.2.2⟩⟩

#print axioms three
end M18
end R16
end GoldbachBelowTwo.Hydra051.Independent
