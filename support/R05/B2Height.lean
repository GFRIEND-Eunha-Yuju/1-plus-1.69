import B2Selected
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

variable {q : ℕ} {σ : SL2R} {K L N X Y U V : ℝ} {u : ℕ → ℂ}

theorem restrict_height {hK : 1/2 ≤ K} {hL : 1/2 ≤ L}
    (h : TwoSums q σ L hL N u X Y) (hkl : K ≤ L) (hx : X ≤ U) (hy : Y ≤ V) :
    TwoSums q σ K hK N u U V := by
  obtain ⟨⟨H,p,ψ,hψ,A⟩,⟨P,b,ρ,hρ,B⟩⟩ := h
  refine ⟨⟨H,p,ψ,hψ,le_trans ?_ (A.trans hx)⟩,⟨P,b,ρ,hρ,le_trans ?_ (B.trans hy)⟩⟩
  · unfold holSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [evenWeights, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk ⊢
      exact le_trans hk hkl
    · intro k _ _
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · unfold maassSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [spectralRows, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
      exact le_trans hi hkl
    · intro i _ _
      rw [← spectral_weight,Complex.ofReal_re]
      exact mul_nonneg (weight_pos_of_pos (b.pos i)).le (sq_nonneg _)

/-- Only positive integer heights need be tested. -/
def Integer39 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Ch Cm : ℝ, ∀ q : ℕ, 0 < q →
  ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
  ∀ m : ℕ, ∀ hm : 1 ≤ m, ∀ N : ℝ, 1/2 ≤ N →
  ∀ u : ℕ → ℂ, UnitTest N u →
    let D := (m:ℝ)^2 + N^(1+ε) / (q:ℝ)
    TwoSums q σ m (by have : (1:ℝ) ≤ m := by exact_mod_cast hm
                      linarith) N u (Ch * D) (Cm * D)

theorem unit_of_integer (s : Integer39) : Unit39 := by
  intro ε hε
  obtain ⟨Ch,Cm,F⟩ := s ε hε
  refine ⟨4*|Ch|,4*|Cm|,?_⟩
  intro q hq σ hc K hK N hN u hu
  have hm : 1 ≤ ⌈K⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have lo := Nat.le_ceil K
  have hi : (⌈K⌉₊:ℝ) ≤ 2*K := by
    by_cases h : K ≤ 1
    · have h1 : ⌈K⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using h)
      have h2 : (⌈K⌉₊:ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
    · linarith [Nat.ceil_lt_add_one (show 0 ≤ K by linarith)]
  have sq : (⌈K⌉₊:ℝ)^2 ≤ (2*K)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
  let W := N^(1+ε) / (q:ℝ)
  have hw : 0 ≤ W := div_nonneg (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  have cost (C : ℝ) : C * ((⌈K⌉₊:ℝ)^2 + W) ≤ 4 * |C| * (K^2+W) := by
    calc
      _ ≤ |C| * ((⌈K⌉₊:ℝ)^2 + W) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg (sq_nonneg _) hw)
      _ ≤ |C| * (4*(K^2+W)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = _ := by ring
  exact restrict_height (F q hq σ hc _ hm N hN u hu) lo (cost Ch) (cost Cm)

theorem selected_of_integer (s : Integer39) : Selected39 :=
  selected_of_unit (unit_of_integer s)

end B2
end GoldbachBelowTwo.Hydra051.Independent
