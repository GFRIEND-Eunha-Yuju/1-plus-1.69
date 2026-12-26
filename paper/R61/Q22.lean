import Route60.Pool60

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
open scoped Classical

namespace Article169.BQ22

open Article169
open Article169.Sift
open Article169.Bonferroni

/-- Pooled estimates are monotone in the error parameter in the valid
direction. A proof at the smaller parameter implies a proof at a larger
parameter, because the left-hand side decreases. -/
theorem pooled_mono {N : ℕ} {e₁ e₂ : ℝ}
    (hH : 0 ≤ H N) (h₁₂ : e₂ ≤ e₁) (h : Joint.Pooled N e₂) :
    Joint.Pooled N e₁ := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  change (R - 18 * e₁) * H N ≤ Bonferroni.lower N ordinary k (Joint.combined N)
  change (R - 18 * e₂) * H N ≤ Bonferroni.lower N ordinary k (Joint.combined N) at hk
  have hcoef : R - 18 * e₁ ≤ R - 18 * e₂ := by linarith
  exact (mul_le_mul_of_nonneg_right hcoef hH).trans hk

/-- A pooled bound with a positive right-hand side contains a positive
Bonferroni lower bound at its witnessing depth. -/
theorem pooled_lower_pos {N : ℕ} {e : ℝ}
    (hn : threshold ≤ N) (h : Joint.Pooled N e) (he : 18 * e < R) :
    ∃ k, 0 < Article169.Bonferroni.lower N ordinary k (Joint.combined N) := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hH : 0 < H N := P13.hpos (above hn)
  have hcoef : 0 < R - 18 * e := by linarith
  exact (mul_pos hcoef hH).trans_le hk

/-- The checked R60 estimate therefore propagates to every larger error
parameter, with no additional mathematical assumption. -/
theorem pooled_from_r60 {N : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N) {e : ℝ} (heps : (1.85744223 : ℝ) ≤ e) :
    Joint.Pooled N e := by
  apply pooled_mono (P13.hpos (above hn)).le heps
  exact Pool60.pooled hn he hb

end Article169.BQ22
