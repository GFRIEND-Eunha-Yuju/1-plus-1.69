import Pivot16
import M17
import Every16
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

namespace Papers
open R8 R10.Journal Moves
def eigenvalues : Prop :=
  ∀ (q : ℕ) [NeZero q] (e : ℝ), e ∈ Review207.Scalar216.CuspValues q → (975:ℝ)/4096 ≤ e

def original : Prop :=
  (∃ D : Original.Bases, Rotate.Infinity D) ∧ TwoCusps.Theorem23 ∧
  (∃ D : Original.Bases, G14.First D ∧ G14.Third D) ∧
  (∃ D : Original.Bases, G15.BHM215 D) ∧
  (∃ D : Original.Bases, G16.Hol D) ∧
  (∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64)

def uniform : Prop :=
  (∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) ∧ TwoCusps.Theorem23 ∧
  (∀ D : Original.Bases, G14.First D ∧ G14.Third D) ∧
  (∀ D : Original.Bases, G15.BHM215 D) ∧
  (∀ D : Original.Bases, G16.Hol D) ∧ eigenvalues

theorem iff_uniform : original ↔ uniform := by
  constructor
  · rintro ⟨s,v,r,m,h,k⟩
    obtain ⟨E⟩ := Canon.bases v
    exact ⟨fun D => (Rotate.theorem2 D).mpr ((Canon.one_chart D).mp s), v,
      fun D => (Canon.ordered D r m h).1,fun D => (Canon.ordered D r m h).2.1,
      fun D => (Canon.ordered D r m h).2.2,(M17.ks E).mp ((Canon.one_gap E).mp k)⟩
  rintro ⟨s,v,r,m,h,k⟩
  obtain ⟨D⟩ := Canon.bases v
  exact ⟨⟨D,(Rotate.theorem2 D).mp (s D)⟩,v,⟨D,r D⟩,⟨D,m D⟩,⟨D,h D⟩,
    ⟨D,(M17.ks D).mpr k⟩⟩

theorem on_basis (D : Original.Bases) :
    original ↔ (Rotate.Infinity D ∧ TwoCusps.Theorem23 ∧
    (Ranges.Midpoint D ∧ Ranges.SmallM D ∧ Ranges.SmallH D) ∧ eigenvalues) := by
  constructor
  · rintro ⟨s,v,r,m,h,k⟩
    have a := (Canon.one_chart D).mp s
    exact ⟨a,v,(Canon.estimates D a).mp ⟨r,m,h⟩,(M17.ks D).mp ((Canon.one_gap D).mp k)⟩
  rintro ⟨s,v,t,k⟩
  obtain ⟨r,m,h⟩ := (Canon.estimates D s).mpr t
  exact ⟨⟨D,s⟩,v,r,m,h,⟨D,(M17.ks D).mpr k⟩⟩

#print axioms iff_uniform
#print axioms on_basis
end Papers

end R16
end GoldbachBelowTwo.Hydra051.Independent
