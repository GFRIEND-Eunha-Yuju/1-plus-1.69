import Period7
import Spectrum7
import D11
import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open WitnessMove Paper39 P39 B2 C18

/-- Completeness restricted to smooth bounded square-integrable functions
whose averages over all normalized horocycles vanish. -/
def Orthogonal (q : ℕ) (F : ℕ → ℍ → ℂ) : Prop :=
  ∀ u : ℍ → ℂ, ContDiffOn ℝ ∞ (u ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} →
    Invar q u → (∃ B : ℝ, ∀ z, ‖u z‖ ≤ B) → MemLp u 2 (areaAt q) →
    (∀ σ, IsScalingMatrix q σ → ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0:ℝ)..1, u (σ • hpt x y hy)) = 0) →
    (∀ i, (∫ z, u z * conj (F i z) ∂areaAt q) = 0) →
    (∫ z, u z * conj (u z) ∂areaAt q) = 0

theorem total_of_orthogonal {q : ℕ} [NeZero q] {F : ℕ → ℍ → ℂ}
    (h : Orthogonal q F) : Total q F :=
  fun u hu hi => h u hu.smooth hu.inv hu.bound hi hu.norm_zero

structure Catalogue (q : ℕ) where
  ev : ℕ → ℝ
  form : ℕ → ℍ → ℂ
  positive : ∀ i, 0 < ev i
  sum : Summable (fun i => (ev i ^ 2)⁻¹)
  row : ∀ i, FourierRow q (ev i) (form i)
  gram : ∀ i j, (∫ z, form i z * conj (form j z) ∂areaAt q) = if i = j then 1 else 0
  orth : Orthogonal q form

variable {q : ℕ}

theorem Catalogue.finite (D : Catalogue q) (L : ℝ) : {i | D.ev i ≤ L}.Finite := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((D11.escape D.positive D.sum).eventually (eventually_gt_atTop L))
  exact (Set.finite_Iio a).subset (fun i hi => lt_of_not_ge (fun h => (ha i h).not_ge hi))

def Catalogue.data [NeZero q] (D : Catalogue q) : ListData q :=
  ⟨D.ev,D.form,D.positive,D.finite,D.row,D.gram,total_of_orthogonal D.orth⟩

/-- The Maass line of the large sieve in the DI radial convention. -/
def line230 (q : ℕ) (σ : SL2R) (m : ℕ) (N : ℝ) (u : ℕ → ℂ) (A : ℝ) : Prop :=
  ∃ (D : Catalogue q) (κ : ℕ → ℂ) (ρ : ℕ → ℤ → ℂ) (S : Finset ℕ),
    (∀ i, 1/4 + κ i ^ 2 = (D.ev i : ℂ)) ∧
    (∀ i, DIseries (κ i) (ρ i) (fun z ↦ D.form i (σ • z))) ∧
    (∀ i, i ∈ S ↔ ‖κ i‖ ≤ (m:ℝ)) ∧
    ∑ i ∈ S, ((Complex.cosh (Real.pi * κ i))⁻¹).re *
      ‖∑ n ∈ dyadic N, u n * ρ i n‖^2 ≤ A

/-- DI 1.28-29 on the restricted range. Only a separate classical witness
per test is required, with no specified ordering or seed correspondence. -/
def DI82 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (hq : 0 < q),
  ∀ σ, C18.Canonical q hq σ → ∀ m L : ℕ, 1 ≤ m → 1 ≤ L →
  ∀ u, UnitTest ((L:ℝ)/2) u →
    let A := C * C18.price ε q m ((L:ℝ)/2)
    (∃ H : HolData, B2.AreaHol q H ∧ ∃ ψ, B7.Ordered H σ ψ ∧
      holSum H ψ m ((L:ℝ)/2) u ≤ A) ∧ line230 q σ m ((L:ℝ)/2) u A

theorem classical_large (s : DI82) : Large := by
  intro ε he
  obtain ⟨C,hC,F⟩ := s ε he
  refine ⟨C,hC,?_⟩
  intro q hq σ hs m L hm hL u hu
  obtain ⟨a,D,κ,ρ,S,w⟩ := F q hq σ hs m L hm hL u hu
  let : NeZero q := ⟨hq.ne'⟩
  exact ⟨a,D.data,κ,ρ,S,w⟩

#print axioms classical_large
#print FourierRow
#print DI82
#print Catalogue
#print Orthogonal

end R7
end GoldbachBelowTwo.Hydra051.Independent
