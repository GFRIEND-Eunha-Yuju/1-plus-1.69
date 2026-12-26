import FrickeBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000

noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open Review207.Scalar216 (rate14)
open GoldbachBelowTwo.Zhu
namespace R62Q13
open Review189 Review161 Cut59
open Independent

/-- The exact premise consumed by the source producer in Independent.f07Data_of_fricke. -/
def F07Core : Prop :=
  forall (q : ℕ) [NeZero q], forall h : ℕ, 0 < h →
    exists (F : Maa) (K : HolData) (_base : (table F K).BasisAt q) (eta : ℕ → ℂ),
      Audit236.Expansion F 1 ∧
      (∀ i z, F.form i (fricke q (NeZero.pos q) • z) = eta i * F.form i z) ∧
      Petersson (areaAt q) q K ∧ ClassicalRows q ∧ FDiagonal F q h ∧
      NegativeSeries F q h (infinityCol q h) ∧ Plus F K q h (sameII q h)

/-- This is a genuine source-level bridge. It still consumes F07Core. -/
theorem f07Data_of_core (h : F07Core) : Independent.F07Data :=
  Independent.f07Data_of_fricke h

/-- Every accepted F07Data witness has the seven declared payload fields. -/
theorem f07Data_payload (h : Independent.F07Data) (q : ℕ) [NeZero q]
    (n : ℕ) (hn : 0 < n) :
    exists (F : Maa) (K : HolData) (_base : (table F K).BasisAt q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧
      Petersson (areaAt q) q K ∧ ClassicalRows q ∧
      FDiagonal F q n ∧ NegativeSeries F q n (infinityCol q n) ∧
      Plus F K q n (sameII q n) :=
  h q n hn

end R62Q13
end GoldbachBelowTwo.Hydra051
