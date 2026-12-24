import Page151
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

variable {N K : ℝ} {a u : ℕ → ℂ} {q : ℕ} {P : Book}

/-- A test has finite support in the printed interval and has unit energy. -/
def UnitTest (N : ℝ) (u : ℕ → ℂ) : Prop :=
  (∀ n, u n ≠ 0 → N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N) ∧
  ∑ n ∈ dyadic N, ‖u n‖^2 = 1

theorem unit_exists (hN : 1/2 ≤ N) : ∃ u, UnitTest N u := by
  let m := ⌊2*N⌋₊
  have hm : N < (m : ℝ) ∧ (m : ℝ) ≤ 2*N := by
    refine ⟨?_, Nat.floor_le (by linarith)⟩
    by_cases h : 1 ≤ N
    · dsimp [m]
      linarith [Nat.lt_floor_add_one (2*N)]
    · have h1 : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
      have h2 : (1:ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
  refine ⟨fun n => if n = m then 1 else 0, ?_, ?_⟩
  · intro n hn
    by_cases e : n = m
    · exact e.symm ▸ hm
    · simp [e] at hn
  · rw [Finset.sum_eq_single_of_mem m ((dyadic_ends m hN).mpr hm)]
    · simp
    · intro n _ h
      simp [h]

/-- The zero vector still gets a unit test at the very same N. -/
theorem polar_window (hN : 1/2 ≤ N) (a : ℕ → ℂ) :
    ∃ u, UnitTest N u ∧ ∀ n ∈ dyadic N, a n = (bandNorm N a : ℂ) * u n := by
  let r := bandNorm N a
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have sq : r^2 = ∑ n ∈ dyadic N, ‖a n‖^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hz : r = 0
  · obtain ⟨u,hu⟩ := unit_exists hN
    refine ⟨u,hu,?_⟩
    intro n hn
    have h0 : ∑ m ∈ dyadic N, ‖a m‖^2 = 0 := by rw [← sq,hz]; norm_num
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 n hn
    change a n = (r:ℂ) * u n
    simpa [hz] using h
  · let u := fun n => if n ∈ dyadic N then a n / (r:ℂ) else 0
    refine ⟨u,⟨?_,?_⟩,?_⟩
    · intro n hn
      apply (dyadic_ends n hN).mp
      by_contra e
      simp [u,e] at hn
    · calc
        _ = ∑ n ∈ dyadic N, ‖a n‖^2 / r^2 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          simp only [u, ite_eq_left hn, norm_div, Complex.norm_of_nonneg hr, div_pow]
        _ = 1 := by rw [← Finset.sum_div, ← sq, div_self (pow_ne_zero _ hz)]
    · intro n hn
      change a n = (r:ℂ) * u n
      rw [show u n = a n / (r:ℂ) by simp [u,hn], mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz)]

theorem hol_polar (H : HolData) (σ : SL2R) (K : ℝ)
    (e : ∀ n ∈ dyadic N, a n = (bandNorm N a : ℂ) * u n) :
    holSum H (slashCoeff H σ) K N a =
    bandNorm N a ^ 2 * holSum H (slashCoeff H σ) K N u := by
  unfold holSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm (bandNorm N a ^ 2)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr : 0 ≤ bandNorm N a := Real.sqrt_nonneg _
  rw [← Complex.norm_of_nonneg hr, ← mul_pow, ← norm_mul, Finset.mul_sum]
  apply congrArg (fun t : ℂ => ‖t‖^2)
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [e n hn, mul_assoc]

theorem maass_polar (b : P.BasisAt q) (ρ : ℕ → ℤ → ℂ) (hK : 1/2 ≤ K)
    (e : ∀ n ∈ dyadic N, a n = (bandNorm N a : ℂ) * u n) :
    maassSum b ρ K hK N a = bandNorm N a ^ 2 * maassSum b ρ K hK N u := by
  unfold maassSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (bandNorm N a ^ 2)]
  congr 1
  have hr : 0 ≤ bandNorm N a := Real.sqrt_nonneg _
  rw [← Complex.norm_of_nonneg hr, ← mul_pow, ← norm_mul, Finset.mul_sum]
  apply congrArg (fun t : ℂ => ‖t‖^2)
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [e n hn, mul_assoc]

end B2
end GoldbachBelowTwo.Hydra051.Independent
