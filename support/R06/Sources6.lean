import Bare6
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
namespace R6

open Article4 Article5 FullTest
open WitnessMove Paper39 P39

namespace Sources
open C18 B2 Finset
def Maass230 (q : ℕ) (σ : SL2R) (m : ℕ) (N : ℝ) (u : ℕ → ℂ) (A : ℝ) : Prop :=
  ∃ (P : Book) (κ : ℕ → ℂ) (ρ : ℕ → ℤ → ℂ) (S : Finset ℕ),
    SeriesRows q P ∧ Tendsto P.ev atTop atTop ∧
    (∀ i, 1/4 + κ i ^ 2 = (P.ev i : ℂ)) ∧
    (∀ i, DIseries (κ i) (ρ i) (fun z ↦ P.form i (σ • z))) ∧
    (∀ i, i ∈ S ↔ ‖κ i‖ ≤ (m:ℝ)) ∧
    ∑ i ∈ S, ((Complex.cosh (Real.pi * κ i))⁻¹).re *
      ‖∑ n ∈ dyadic N, u n * ρ i n‖^2 ≤ A

/-- DI Theorem 2, integer height and half-integer length, restricted to two charts. -/
def DI : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (hq : 0 < q),
  ∀ σ, C18.Canonical q hq σ → ∀ m L : ℕ, 1 ≤ m → 1 ≤ L →
  ∀ u, UnitTest ((L:ℝ)/2) u →
    let D := C * C18.price ε q m ((L:ℝ)/2)
    (∃ H : HolData, B2.AreaHol q H ∧ ∃ ψ, B7.Ordered H σ ψ ∧
      holSum H ψ m ((L:ℝ)/2) u ≤ D) ∧ Maass230 q σ m ((L:ℝ)/2) u D

theorem to_DI230 (s : DI) : C18.DI230 := by
  intro ε he
  obtain ⟨C,hC,F⟩ := s ε he
  refine ⟨C,hC,?_⟩
  intro q hq σ hs m L hm hL u hu
  obtain ⟨hol,P,κ,ρ,S,b,h⟩ := F q hq σ hs m L hm hL u hu
  exact ⟨hol,P,κ,ρ,S,b.rows hq,h⟩

theorem to_sieve (s : DI) : B2.Printed39 := C18.printed_of_DI230 (to_DI230 s)

variable {q : ℕ} [NeZero q]

def wt (S : Bare q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (i : ℕ) : ℂ :=
  conj (S.F.rhoW i 1 h) * S.F.rhoW i (fricke q (NeZero.pos q)) (Review101.idx b n) *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / Complex.cosh (Real.pi * S.t i)) * kernel151 b f (S.t i)

/-- One admissible choice per test. The rows require no separate growth,
pointwise spanning, Green identity or cuspidal interval-integral premise.
The holomorphic entries are canonical slash coefficients. -/
def T17 : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ X : ℝ, 0 < X → ∀ f : ℝ → ℂ, ∀ hf : FoldPairs.test f,
      tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
      ∃ (S : Bare q) (H : HolData) (J : Incident q)
        (Ds : ℝ → Finset ℝ) (As : ℝ → ℝ → ℝ), B2.AreaHol q H ∧
        (∀ γ ∈ Geometry17.moduli q h n hf,
          B10.DeltaSystem q (fricke q (NeZero.pos q)) γ (Ds γ) (As γ)) ∧
      B10.rawSide q b h n hf Ds As = (∑' i, wt S b h n f i) +
        J.axis b h n f + (if b then 0 else ∑' k, B7.qBlock (P39.slashCoeff H 1)
          (P39.slashCoeff H (fricke q (NeZero.pos q))) h n f k)

theorem to_mixed (p : T17) : Mixed23L2 := by
  intro q hq b l n hl hn X hX f hf ht hr
  obtain ⟨S,H,J,Ds,As,hol,charts,val⟩ := p q b l n hl hn X hX f hf ht hr
  obtain ⟨hi,hw⟩ := B7.canonical_IW (B2.hol_of_area hol)
  exact ⟨S.extend H hol _ _ hi hw,J,Ds,As,charts,val⟩

theorem from_articles (u : Topa24) (v : T17) (s : DI)
    (r : Transfer38.Printed27) (m : B4.Printed215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : B6.LaplacianKS) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  journal_b170 u (mixed_to_kuznetsov (to_mixed v))
    (P39.all_bases (B2.selected_of_printed (to_sieve s))) r m h g k

theorem from_articles_strict (u : Topa24) (v : T17) (s : DI)
    (r : Transfer38.Printed27) (m : B4.Printed215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : B6.LaplacianKS) : StrictPair.pairs :=
  journal_strict u (mixed_to_kuznetsov (to_mixed v))
    (P39.all_bases (B2.selected_of_printed (to_sieve s))) r m h g k

#print axioms to_sieve
#print axioms to_mixed
#print axioms from_articles
#print axioms from_articles_strict
end Sources
end R6
end GoldbachBelowTwo.Hydra051.Independent
