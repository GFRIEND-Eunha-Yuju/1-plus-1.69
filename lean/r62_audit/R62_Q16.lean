import Route60.Pool60

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
open scoped Classical

namespace Article169.R62Q16

open Filter
open Article169
open Article169.Pool60
open Article169.Sift
open Article169.Bonferroni

/-- The classical Bombieri--Vinogradov maximum form already checked in the pinned
Lean library. Its use here carries no additional project premise. -/
theorem bombieri_vinogradov_max_verified :
    LeanLab.PNTPort.BVMax.BombieriVinogradovMax :=
  LeanLab.PNTPort.BVMax.bombieriVinogradovMax

/-- The checked formal development proves eventual prefix uniformity, with an
unspecified cutoff. This declaration deliberately exposes that exact scope. -/
theorem prefix_uniform_eventual_verified :
    ∀ᶠ N : ℕ in atTop, Prefix54.Uniform N :=
  Prefix54.eventual

/-- The R60 pooled lower bound is checked under its explicit uniformity input. -/
theorem pooled_185744223_verified {N : ℕ}
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.85744223 :=
  Pool60.pooled hn he hb

/-- The corresponding joint mass is strictly positive under the same checked
inputs. -/
theorem joint_mass_positive_verified {N : ℕ}
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0 < Sift.sumAP N (Sift.small N ordinary) (Joint.combined N) := by
  have h := Pool60.lower hn he hb
  have hp := P13.hpos (above hn)
  linarith

/-- A checked pooled estimate yields a positive Bonferroni witness whenever its
right-hand side is positive. This is an algebraic consequence, not an analytic
producer for the missing target estimate. -/
theorem pooled_lower_positive_verified {N : ℕ} {e : ℝ}
    (hn : threshold ≤ N) (h : Joint.Pooled N e) (he : 18 * e < R) :
    ∃ k, 0 < Bonferroni.lower N ordinary k (Joint.combined N) := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hH : 0 < H N := P13.hpos (above hn)
  have hcoef : 0 < R - 18 * e := by linarith
  exact (mul_pos hcoef hH).trans_le hk

end Article169.R62Q16

