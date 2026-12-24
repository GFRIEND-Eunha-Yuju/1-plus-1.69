import Basis6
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

open WitnessMove Paper39 Finset P39 B2

/-- Only Hilbert completeness is requested, without spectral support,
orthogonality between distinct eigenvalues or pointwise spanning. -/
def Sieve39L2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Ch Cm : ℝ, ∀ q : ℕ, 0 < q →
  ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
  ∀ m : ℕ, 1 ≤ m → ∀ N : ℝ, 1/2 ≤ N →
  ∀ u : ℕ → ℂ, UnitTest N u →
    let D := (m:ℝ)^2 + N^(1+ε)/(q:ℝ)
    (∃ H : HolData, AreaHol q H ∧ ∃ ψ, HolExpansion H σ ψ ∧
      holSum H ψ m N u ≤ Ch * D) ∧
    (∃ (P : Book) (d : P.Discrete) (ρ : ℕ → ℤ → ℂ), HilbertM q P ∧ MaassExpansion P σ ρ ∧
      ∑ i ∈ mc17 d m, mWeight (P.ev i) * ‖∑ n ∈ dyadic N, u n * ρ i n‖^2 ≤ Cm * D)

theorem sieve_to_printed (h : Sieve39L2) : B2.Printed39 := by
  intro ε he
  obtain ⟨Ch,Cm,H⟩ := h ε he
  refine ⟨Ch,Cm,?_⟩
  intro q hq σ hs m hm N hN u hu
  obtain ⟨hol,P,d,ρ,t,hρ,B⟩ := H q hq σ hs m hm N hN u hu
  exact ⟨hol,P,d,ρ,area_of_hilbert hq d t,hρ,B⟩

#print axioms sieve_to_printed
end R6
end GoldbachBelowTwo.Hydra051.Independent
