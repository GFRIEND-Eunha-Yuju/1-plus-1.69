import Sieve9
import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Spatial
open WitnessMove Paper39 P39 B2 C18 Finset
variable {q : ℕ}

/-- Counting hypothesis on the cuspidal eigenvalues alone, with multiplicities.
    The asymptotic constant may depend on the level. -/
def Weyl (e : ℕ → ℝ) : Prop :=
  ∃ (a : ℝ), 0 < a ∧ ∃ N : ℝ → Finset ℕ, (∀ x i, i ∈ N x ↔ e i ≤ x) ∧
    Tendsto (fun x => ((N x).card : ℝ) / x) atTop (𝓝 a)

theorem summable_of_weyl {e : ℕ → ℝ} (pos : ∀ i, 0 < e i)
    (mono : Monotone e) (w : Weyl e) :
    Summable (fun i => (e i ^ 2)⁻¹) := by
  obtain ⟨a,ha,N,hN,lim⟩ := w
  have esc : Tendsto e atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    obtain ⟨B,hB⟩ := (N b).finite_toSet.bddAbove
    filter_upwards [eventually_gt_atTop B] with i hi
    exact le_of_not_ge (fun hi' => hi.not_ge (hB ((hN b i).mpr hi')))
  have H := (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2:ℕ))).mul_left ((a+1)^2)
  refine Summable.of_norm_bounded_eventually_nat H ?_
  filter_upwards [((lim.comp esc).eventually (gt_mem_nhds (show a < a + 1 by linarith))),
      eventually_gt_atTop (0:ℕ)] with i hi ip
  have sub : Finset.range i ⊆ N (e i) := fun j hj =>
    (hN _ _).mpr (mono (Finset.mem_range.mp hj).le)
  have card : (i:ℝ) ≤ ((N (e i)).card:ℝ) := by
    have cv := Finset.card_le_card sub
    rw [Finset.card_range] at cv
    exact_mod_cast cv
  change ((N (e i)).card:ℝ) / e i < a+1 at hi
  have be : (i:ℝ) ≤ (a+1) * e i := card.trans ((div_lt_iff₀ (pos i)).mp hi).le
  have ep := pos i
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (e i ^ 2)⁻¹)]
  change (e i ^ 2)⁻¹ ≤ (a+1)^2 * ((i:ℝ)^2)⁻¹
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) be 2

#print axioms summable_of_weyl
end Spatial

end R9
end GoldbachBelowTwo.Hydra051.Independent
