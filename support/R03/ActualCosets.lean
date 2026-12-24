import MixedFinal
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

open Projective59 SeriesBridge

variable {q : ℕ} [NeZero q]

/-- All incident coset series exist, with regular values on the entire real
axis. This statement has no trace, Fourier, GRH or journal hypothesis. -/
theorem prescribed_incoming (q : ℕ) [NeZero q] :
    IncomingSeries (q := q) Regular60.E ∧
    ∀ (i : IndexB q) (z : ℍ) (t : ℝ), AnalyticAt ℂ (Regular60.E i z) (spectral t) := by
  refine ⟨?_,Regular60.analytic⟩
  intro i z
  refine ⟨((Regular60.extends_seed i).extendsHalf z).1,?_⟩
  intro s
  exact ((Regular60.numerator i).choose_spec.2.2 z s).trans
    (coset_hasSum (chart_ok i).1 z s).tsum_eq.symm

theorem incoming_unique {E : IndexB q → Review208.Series} (he : IncomingSeries E)
    (i : IndexB q) {z : ℍ} {t : ℝ} (ha : AnalyticAt ℂ (E i z) (spectral t)) :
    E i z (spectral t) = Regular60.E i z (spectral t) :=
  ((source_germ he i).at_regular z ha).symm.trans (Regular60.wave i t z)

/-- These are only spatial Fourier expansions at the two scaling matrices. -/
def SpatialRows (c d : Unscaled q) : Prop :=
  ∀ᵐ t : ℝ, ∀ i,
    Fourier t (fun z => Regular60.E i z (spectral t)) (c t i) ∧
    Fourier t (fun z => Regular60.E i (fricke q (NeZero.pos q) • z) (spectral t)) (d t i)

theorem spatial_iff (c d : Unscaled q) :
    (∃ E, IncomingSeries E ∧ IncomingExpansions E c d) ↔ SpatialRows c d := by
  constructor
  · rintro ⟨E,hE,h⟩
    filter_upwards [h] with t ht i
    obtain ⟨ha,hl,hr⟩ := ht i
    have e (z : ℍ) := incoming_unique hE i (ha z)
    simp only [e] at hl hr
    exact ⟨hl,hr⟩
  · intro h
    refine ⟨Regular60.E,(prescribed_incoming q).1,?_⟩
    filter_upwards [h] with t ht i
    exact ⟨fun z => (prescribed_incoming q).2 i z t, ht i⟩

/-- Exactly the remaining input, after constructing the continuations. -/
def Concrete23 : Prop := ∀ (q : ℕ) [NeZero q],
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q)
      (c d : Unscaled q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      SpatialRows c d ∧
      ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f : ℝ → ℂ, test f →
        ∃ u v : ℂ, HasSum (Fricke64.wm q F b h n f) u ∧
        (∀ i, Integrable (sourceTerm b h n f c d i)) ∧
        (if b then v = 0 else HasSum (fun k : Weights b =>
          ∑ i, Fricke64.wk q F K h n f k.val i) v) ∧
        kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
          u + SeriesBridge.full b h n f c d + v


theorem exact_residual : Printed23 ↔ Concrete23 := by
  constructor
  · intro p q hq
    obtain ⟨F,K,b,E,c,d,ei,ew,pe,hE,h,r⟩ := p q
    exact ⟨F,K,b,c,d,ei,ew,pe,(spatial_iff c d).mp ⟨E,hE,h⟩,r⟩
  · intro p q hq
    obtain ⟨F,K,b,c,d,ei,ew,pe,h,r⟩ := p q
    obtain ⟨E,hE,hx⟩ := (spatial_iff c d).mpr h
    exact ⟨F,K,b,E,c,d,ei,ew,pe,hE,hx,r⟩

theorem trace_concrete (c : Concrete23) : Fricke64.Formula :=
  printed_formula (exact_residual.mpr c)

#print axioms prescribed_incoming
#print axioms incoming_unique
#print axioms exact_residual
#print axioms trace_concrete
end GoldbachBelowTwo.Hydra051.Independent
