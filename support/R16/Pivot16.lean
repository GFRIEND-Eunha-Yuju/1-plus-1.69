import M01
import M02
import M03
import M18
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

namespace Canon
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R14.Fixed14

theorem three (D E : Original.Bases) :
    (G14.First D ∧ G14.Third D ↔ G14.First E ∧ G14.Third E) ∧
    (G15.BHM215 D ↔ G15.BHM215 E) ∧ (G16.Hol D ↔ G16.Hol E) :=
  M18.three D E (M01.maass D E) (M02.hol D E)

theorem ordered (D : Original.Bases)
    (r : ∃ E : Original.Bases, G14.First E ∧ G14.Third E)
    (m : ∃ E : Original.Bases, G15.BHM215 E)
    (h : ∃ E : Original.Bases, G16.Hol E) :
    (G14.First D ∧ G14.Third D) ∧ G15.BHM215 D ∧ G16.Hol D := by
  obtain ⟨A,a⟩ := r
  obtain ⟨B,b⟩ := m
  obtain ⟨C,c⟩ := h
  exact ⟨(three A D).1.mp a,(three B D).2.1.mp b,(three C D).2.2.mp c⟩

theorem estimates (D : Original.Bases) (s : Rotate.Infinity D) :
    ((∃ E : Original.Bases, G14.First E ∧ G14.Third E) ∧
      (∃ E : Original.Bases, G15.BHM215 E) ∧
      (∃ E : Original.Bases, G16.Hol E)) ↔
    (Ranges.Midpoint D ∧ Ranges.SmallM D ∧ Ranges.SmallH D) := by
  rw [← Ranges.iff_all D s]
  exact ⟨fun a => ordered D a.1 a.2.1 a.2.2, fun t => ⟨⟨D,t.1⟩,⟨D,t.2.1⟩,⟨D,t.2.2⟩⟩⟩

theorem one_chart (D : Original.Bases) :
    (∃ E : Original.Bases, Rotate.Infinity E) ↔ Rotate.Infinity D := by
  exact ⟨fun ⟨E,s⟩ => M03.rotate E D s, fun s => ⟨D,s⟩⟩

theorem one_gap (D : Original.Bases) :
    (∃ E : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((E.atQ q).S.t i).im| ≤ (7:ℝ)/64) ↔
    (∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7:ℝ)/64) := by
  refine ⟨?_,fun k => ⟨D,k⟩⟩
  rintro ⟨E,k⟩
  exact (G20.gap_iff_abs_im_on E D).mp ((G20.gap_iff_abs_im E).mpr k)

#print axioms three
#print axioms ordered
#print axioms estimates
#print axioms one_chart
#print axioms one_gap
end Canon

end R16
end GoldbachBelowTwo.Hydra051.Independent
