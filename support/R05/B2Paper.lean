import B2Height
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

open Projective59 SeriesBridge LongBar66 T17Bridge74
open WitnessMove Paper39 Finset P39
namespace B2
variable {q : ℕ} {H : HolData} {P : Book}

/-- Gram in the printed slot order, with unnormalized hyperbolic area.
The factor y^k is inside the integral. -/
def AreaHol (q : ℕ) (H : HolData) : Prop :=
  ∀ k : Weights false,
    (∀ i, IsHoloCuspForm q k.val (H.form k.val i)) ∧
    (∀ f, IsHoloCuspForm q k.val f → f ∈ Submodule.span ℂ (Set.range (H.form k.val))) ∧
    ∀ i j, (∫ z, H.form k.val i z * conj (H.form k.val j z) *
      (z.im:ℂ) ^ k.val ∂areaAt q) = if i = j then 1 else 0

theorem hol_of_area (h : AreaHol q H) : Petersson (areaAt q) q H := by
  intro k
  refine ⟨(h k).1,(h k).2.1,?_⟩
  intro i j
  simpa only [UpperHalfPlane.petersson, zpow_natCast, mul_comm,
    eq_comm] using (h k).2.2 j i

def AreaM (q : ℕ) (P : Book) : Prop :=
  (∀ i, 0 < P.ev i) ∧
  (∀ i, IsMaassCuspForm q (spec (P.ev i)) (P.form i)) ∧
  (∀ i j, (∫ z, P.form i z * conj (P.form j z) ∂areaAt q) = if i = j then 1 else 0) ∧
  ∀ x : ℝ, 0 < x → ∀ f, IsMaassCuspForm q (spec x) f → f ∈ P.Space x

theorem maass_of_area (hq : 0 < q) (d : P.Discrete) (h : AreaM q P) : P.BasisAt q := by
  obtain ⟨pos,cusp,g,span⟩ := h
  refine ⟨d,pos,cusp,⟨repsAt q,repsAt_ok hq,?_⟩,span⟩
  intro i j
  exact (PairArea58.pair hq (nice (cusp i)) (nice (cusp j))).trans (g i j)

/-- A sufficient restriction of the first two estimates. The eigenvalue
cut is λ ≤ 1/4 + m². Each witness is chosen only for this unit test. -/
def Printed39 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Ch Cm : ℝ, ∀ q : ℕ, 0 < q →
  ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
  ∀ m : ℕ, 1 ≤ m → ∀ N : ℝ, 1/2 ≤ N →
  ∀ u : ℕ → ℂ, UnitTest N u →
    let D := (m:ℝ)^2 + N^(1+ε)/(q:ℝ)
    (∃ H : HolData, AreaHol q H ∧ ∃ ψ, HolExpansion H σ ψ ∧
      holSum H ψ m N u ≤ Ch * D) ∧
    (∃ (P : Book) (d : P.Discrete) (ρ : ℕ → ℤ → ℂ), AreaM q P ∧ MaassExpansion P σ ρ ∧
      ∑ i ∈ mc17 d m, mWeight (P.ev i) * ‖∑ n ∈ dyadic N, u n * ρ i n‖^2 ≤ Cm * D)

theorem selected_of_printed (s : Printed39) : Selected39 := by
  apply selected_of_integer
  intro ε hε
  obtain ⟨Ch,Cm,F⟩ := s ε hε
  refine ⟨Ch,Cm,?_⟩
  intro q hq σ hc m hm N hN u hu
  obtain ⟨⟨H,p,ψ,hψ,A⟩,⟨P,d,ρ,t,hρ,B⟩⟩ := F q hq σ hc m hm N hN u hu
  refine ⟨⟨H,hol_of_area p,ψ,hψ,A⟩,⟨P,maass_of_area hq d t,ρ,hρ,?_⟩⟩
  simp only [maassSum,spectralRows_eq,← spectral_weight,Complex.ofReal_re]
  exact B

end B2
end GoldbachBelowTwo.Hydra051.Independent
