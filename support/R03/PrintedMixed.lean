import IncomingMixed
import ExceptionalBasis
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

open SeriesBridge

/-- Theorem 2.3 in weight zero at the cusps infinity and zero, with the
sum of whole-line integrals still taken outside the integrals. The particular
incoming series is not fixed on the critical axis. -/
def Printed23 : Prop := ∀ (q : ℕ) [NeZero q],
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q)
      (E : IndexB q → Review208.Series) (c d : Unscaled q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      IncomingSeries E ∧ IncomingExpansions E c d ∧
      ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f : ℝ → ℂ, test f →
        ∃ u v : ℂ, HasSum (Fricke64.wm q F b h n f) u ∧
        (∀ i, Integrable (sourceTerm b h n f c d i)) ∧
        (if b then v = 0 else HasSum (fun k : Weights b =>
          ∑ i, Fricke64.wk q F K h n f k.val i) v) ∧
        kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
          u + SeriesBridge.full b h n f c d + v

theorem mixed_of_print (p : Printed23) : Mixed23 := by
  intro q hq
  obtain ⟨F,K,base,E,c,d,ei,ew,pe,he,hx,r⟩ := p q
  refine ⟨F,K,base,E,c,d,ei,ew,pe,he,hx,?_⟩
  intro b h n hh hn f hf
  obtain ⟨u,v,hu,hi,hv,hf'⟩ := r b h n hh hn f hf
  obtain ⟨h0,h1⟩ := SeriesBridge.integrate b h n f c d hi
  refine ⟨u,v,hu,hv,h0,?_⟩
  rw [hf',← h1]
  rfl

theorem printed_formula (p : Printed23) : Fricke64.Formula :=
  mixed23_formula (mixed_of_print p)

/-- Obtain the exceptional spectrum from this same formula. -/
theorem printed_gap (p : Printed23)
    (s : ∀ q : ℕ, 1 ≤ q → ∀ B : Book, B.BasisAt q → BoundKS B) :
    KSReal58.RealGap := by
  apply real_gap_of_books
  intro q hq
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨F,K,base,_⟩ := p q
  exact ⟨table F K,base,s q hq _ base⟩

#print axioms printed_formula
#print axioms printed_gap
end GoldbachBelowTwo.Hydra051.Independent
