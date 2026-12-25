import EKHolSmallJ051
import EKHolBump051
import EKHolDCT051
import EKHolSubst051
import EKHolMoment051
import EKHolLowerJ051
import EKHolLowerInt051
import EKHolScale051
import EKHolRatio051
import EKHolSingle051
/-! One fixed test controls the summability of every shrinking-test coefficient
sequence whose ordered partial sums tend to zero at this single test. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
open scoped ContDiff Classical
open Filter Topology Review207.Budget.Fold.Journal.Book Z216.Fold.Print.T17
open Z216.Fold.Print (holo)
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

theorem test_supply : ∃ (u : ℝ → ℝ → ℂ) (B : Weights false → ℝ) (g : ℝ → ℂ),
    Leading u B ∧
    (∀ x : ℝ, 0 < x → ContDiff ℝ ∞ (u x) ∧ HasCompactSupport (u x) ∧
        tsupport (u x) ⊆ Set.Ioi 0) ∧
    (ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Set.Ioi 0) ∧
    ∀ a : Weights false → ℂ,
      Tendsto (fun j : ℕ => ∑ k ∈ below false j, a k * holo g k.val) atTop (𝓝 0) →
      Summable (fun k => ‖a k‖ * B k) := by
  obtain ⟨η,hc,hp,he,hs,ht⟩ := small_bump
  have hu := leading_by_integration η hc (fun k _ hx => holo_subst k η hs hx)
    smallJ_lim smallJ_bound (fun m => moment_ne m hc hp he)
  obtain ⟨c,hc',low⟩ := holo_lower η hc hp he hs smallJ_lower smallJ_bound
  let g := fun t : ℝ => (η (t/(1/2)):ℂ)
  refine ⟨_,_,g,leading_shrink hu,fun x hx => ht _ (mul_pos (by norm_num) hx),
    ht (1/2) (by norm_num),?_⟩
  intro a h
  obtain ⟨C,_,b⟩ := single_bounded (fun k => a k * holo g k.val) h
  exact ratio_summable a (fun k => holo g k.val) hc' low b (bumpSize η)

#print axioms test_supply
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
