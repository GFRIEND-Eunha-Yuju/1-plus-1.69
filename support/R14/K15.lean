import K14
import Printed13
import I14
import H13
import H18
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace K15

open scoped Matrix
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {f : ℝ → ℂ}

/-- The fixed-level estimate covers positive modes. Missing lower neighbours
contribute the zero integrand, including when both modes vanish. -/
theorem waveII_integrable (u : Topa24) (J : Incident q) (b : Bool)
    (hf : FoldPairs.test f) (h n : ℕ) (j : J.ι) :
    Integrable (R8.E19.waveII J b h n f j) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · unfold R8.E19.waveII
    simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold R8.E19.waveII
    simp
  let e := (Fintype.equivFin (IndexB q)).symm
  exact (R10.G13.continuous_II u J e b hh hn hf).2.2.1 j

/-- Both columns are in the first chart. The kernel is common to all modes. -/
def weighted (J : Incident q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (star (H12.X J t h) ⬝ᵥ K14.YI J b t n) *
    (kernel151 b f t / (Real.cosh (Real.pi * t) : ℂ))

theorem integral_eq (u : Topa24) (J : Incident q) (b : Bool)
    (hf : FoldPairs.test f) (h n : ℕ) :
    Integrable (weighted J b h n f) ∧
    TwoCusps.integral J false b h n f =
      (1 / (4 * Real.pi) : ℂ) * ∫ t : ℝ, weighted J b h n f t := by
  have sum_eq (t : ℝ) : (∑ j, R8.E19.waveII J b h n f j t) = weighted J b h n f t := by
    rw [weighted, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases b <;> simp only [R8.E19.waveII, Pi.star_apply, H12.X, K14.YI, Complex.star_def,
      map_mul, Complex.conj_ofReal, Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul,
      Kuz.signed, Review101.idx, Bool.false_eq_true, ↓reduceIte] <;> ring
  obtain ⟨hi, he⟩ := R8.join_waves (d := weighted J b h n f)
    (waveII_integrable u J b hf h n) (Filter.Eventually.of_forall sum_eq)
  refine ⟨hi, ?_⟩
  rw [← TwoCusps.same_integral, R8.SamePage.incoming, ← Finset.mul_sum, he]

/-- Good-prime Hecke recursion for the continuous part at the same cusp,
with either sign on the second frequency. -/
theorem continuous_hecke (u : Topa24) (J : Incident q) (b : Bool) (hf : FoldPairs.test f) :
    let F := fun h n => TwoCusps.integral J false b h n f
    ∀ p h n : ℕ, p.Prime → 0 < h → 0 < n → ¬ p ∣ q →
      F (p*h) n + PrimeStep.lower q p h (fun m => F m n) =
      F h (p*n) + PrimeStep.lower q p n (F h) := by
  intro F p h n hp hh hn d
  have z : F 0 n = 0 := by simp [F, TwoCusps.integral]
  have z' : F h 0 = 0 := by simp [F, TwoCusps.integral]
  rw [← Moves.eval_down (q := q) p h (fun m => F m n) z,
      ← Moves.eval_down (q := q) p n (F h) z']
  obtain ⟨ia, ea⟩ := integral_eq u J b hf (p*h) n
  obtain ⟨ic, ec⟩ := integral_eq u J b hf (Moves.down q p h) n
  obtain ⟨id', ed⟩ := integral_eq u J b hf h (p*n)
  obtain ⟨ie, ee⟩ := integral_eq u J b hf h (Moves.down q p n)
  dsimp only [F]
  rw [ea, ec, ed, ee, ← mul_add, ← mul_add, ← integral_add ia ic, ← integral_add id' ie]
  apply congrArg ((1 / (4 * Real.pi) : ℂ) * ·)
  apply integral_congr_ae
  filter_upwards [K14.coefficients_ae J b hp d hh hn] with t ht
  obtain ⟨M, hx, hy⟩ := ht
  unfold weighted
  rw [← add_mul, ← add_mul, ← add_dotProduct, ← star_add, ← hx,
      ← dotProduct_add, ← hy, Matrix.star_mulVec, Matrix.dotProduct_mulVec]

#print axioms waveII_integrable
#print axioms integral_eq
#print axioms continuous_hecke
end K15
end R14
end GoldbachBelowTwo.Hydra051.Independent
