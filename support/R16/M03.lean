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

namespace M03
open WitnessMove Paper39 P39

/-- The estimate at infinity transfers to an independently chosen family of bases. -/
theorem rotate (D E : Original.Bases) (s : R15.Rotate.Infinity D) :
    R15.Rotate.Infinity E := by
  have sel := R7.selected (R7.classical_large (R7.Published.unpack (R15.Rotate.sieve D s)))
  intro ε hε
  obtain ⟨Ch, Cm, bound⟩ := P39.all_bases sel ε hε
  refine ⟨max 0 (max Ch Cm), le_max_left _ _, ?_⟩
  intro q _ m hm N hN u _
  have hq := NeZero.pos q
  have ch : P39.Chart q q 1 := .inl ⟨rfl, rfl⟩
  obtain ⟨hs, hμ⟩ := P39.chart_data hq ch
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : (1 : ℝ) / 2 ≤ m := by linarith
  obtain ⟨hol, maa⟩ := bound q hq q 1 ch hs m hk N hN u
  rw [hμ] at hol maa
  have hn : 0 ≤ N := by linarith
  have nn : 0 ≤ ((m : ℝ)^2 + 1 / (q : ℝ) * N^(1+ε)) * bandNorm N u ^ 2 := by
    positivity
  let F := (E q).rows
  constructor
  · have p := B2.hol_of_area F.level.area
    exact (hol _ p _ (P39.slashExpansion p hs)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left Ch Cm).trans (le_max_right _ _)) nn)
  · let T := F.catalogue.data
    have d : T.book.Discrete := T.finite
    have b : T.book.BasisAt q :=
      B2.maass_of_area hq d (area_of_hilbert hq d ((T.series.rows hq).hilbert hq))
    have e : P39.MaassExpansion T.book 1 (F.coeff 1) := fun i z ↦
      C18.series_upgrade (F.positive i) (spec_sq _) (F.series hs i) z
    exact (maa T.book b _ e).trans
      (mul_le_mul_of_nonneg_right ((le_max_right Ch Cm).trans (le_max_right _ _)) nn)

#print axioms rotate
end M03
end R16
end GoldbachBelowTwo.Hydra051.Independent
