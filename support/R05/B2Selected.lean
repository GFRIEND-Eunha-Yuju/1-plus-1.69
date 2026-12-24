import B2Window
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

/-- The two positive-frequency estimates for one test. The witnesses
can depend on all parameters, even the vector. The signed Maass expansion
identifies the coefficients; only positive modes enter the estimate. -/
def TwoSums (q : ℕ) (σ : SL2R) (K : ℝ) (hK : 1/2 ≤ K)
    (N : ℝ) (u : ℕ → ℂ) (X Y : ℝ) : Prop :=
  (∃ H : HolData, Petersson (areaAt q) q H ∧ ∃ ψ, HolExpansion H σ ψ ∧
    holSum H ψ K N u ≤ X) ∧
  (∃ (P : Book) (b : P.BasisAt q) (ρ : ℕ → ℤ → ℂ),
    MaassExpansion P σ ρ ∧ maassSum b ρ K hK N u ≤ Y)

/-- P26, Lemma 3.9, first two terms on the unit sphere, restricted
to the two specified charts. No all-bases inequality is assumed. -/
def Unit39 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Ch Cm : ℝ, ∀ q : ℕ, 0 < q →
  ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
  ∀ K : ℝ, ∀ hK : 1/2 ≤ K, ∀ N : ℝ, 1/2 ≤ N →
  ∀ u : ℕ → ℂ, UnitTest N u →
    let D := K^2 + N^(1+ε) / (q:ℝ)
    TwoSums q σ K hK N u (Ch * D) (Cm * D)

theorem selected_of_unit (s : Unit39) : Selected39 := by
  intro ε hε
  obtain ⟨Ch,Cm,F⟩ := s ε hε
  refine ⟨Ch,Cm,?_⟩
  intro q hq w σ c hs K hK N hN a
  obtain ⟨u,hu,e⟩ := polar_window hN a
  have hc : σ = 1 ∨ σ = sigmaCusp q 1 :=
    c.imp (fun h => h.2) (fun h => h.2)
  obtain ⟨⟨H,p,ψ,hψ,A⟩,⟨P,b,ρ,hρ,B⟩⟩ := F q hq σ hc K hK N hN u hu
  have hD : mu q w * N^(1+ε) = N^(1+ε) / (q:ℝ) := by
    rw [(chart_data hq c).2, div_mul_eq_mul_div, one_mul]
  refine ⟨⟨H,p,?_⟩,⟨P,b,ρ,hρ,?_⟩⟩
  · rw [hol_polar H σ K e, ← equal_hol p p hs hψ hN u, hD, ← mul_assoc, mul_comm _ (bandNorm N a ^ 2)]
    exact mul_le_mul_of_nonneg_left A (sq_nonneg _)
  · rw [maass_polar b ρ hK e, hD, ← mul_assoc, mul_comm _ (bandNorm N a ^ 2)]
    exact mul_le_mul_of_nonneg_left B (sq_nonneg _)

theorem unit_of_selected (s : Selected39) : Unit39 := by
  intro ε hε
  obtain ⟨Ch,Cm,F⟩ := s ε hε
  refine ⟨Ch,Cm,?_⟩
  intro q hq σ hc K hK N hN u hu
  obtain ⟨w,c⟩ : ∃ w, Chart q w σ := by
    rcases hc with rfl|rfl
    · exact ⟨q,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨1,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨hs,hm⟩ := chart_data hq c
  have h := F q hq w σ c hs K hK N hN u
  have hn : bandNorm N u ^ 2 = 1 := by simp [bandNorm,hu.2]
  have hd : mu q w * N^(1+ε) = N^(1+ε) / (q:ℝ) := by
    rw [hm,div_mul_eq_mul_div,one_mul]
  simp only [hn,mul_one,hd] at h
  obtain ⟨⟨H,p,A⟩,M⟩ := h
  exact ⟨⟨H,p,_,slashExpansion p hs,A⟩,M⟩

theorem unit_iff_selected : Unit39 ↔ Selected39 :=
  ⟨selected_of_unit, unit_of_selected⟩

/-- All exceptional rows are counted even at the smallest admissible K.
Their real weights are strictly positive. -/
theorem exceptional_half {q : ℕ} {P : Book} (b : P.BasisAt q)
    (i : ℕ) (he : P.ev i < 1/4) :
    i ∈ spectralRows b (1/2) le_rfl ∧
    0 < ((Complex.cosh (Real.pi * spec (P.ev i)))⁻¹).re := by
  constructor
  · rw [spectralRows, Set.Finite.mem_toFinset]
    change ‖spec (P.ev i)‖ ≤ (1:ℝ)/2
    exact (kappa_iff (b.pos i) le_rfl).mpr (by linarith)
  · rw [← spectral_weight, Complex.ofReal_re]
    exact weight_pos_of_pos (b.pos i)

end B2
end GoldbachBelowTwo.Hydra051.Independent
