import CalibrationMellin051
/-! Recover all pairings of a weight-zero block from cross-sign measurements.
    No same-sign trace, choice of parity, or avoidance of embedded eigenvalues.
    The analytic ray data are still hypotheses of these *local* lemmas. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
open Filter Set Module
namespace GoldbachBelowTwo.Hydra051.Calibration
variable {W X Y : Type*} [AddCommGroup W] [Module ℂ W] [Fintype X] [Fintype Y]

/-- Here `c i` is the coefficient at absolute frequency i+1. -/
def RayExpansion (c : ℕ → ℂ) : Prop :=
  ∃ (a : ℕ → ℂ) (F D A B : ℝ → ℂ) (b : ℝ), b < 0 ∧
    AnalyticOnNhd ℝ F univ ∧ AnalyticOnNhd ℝ D univ ∧ AnalyticOnNhd ℝ A (Ioi b) ∧ A 0 ≠ 0 ∧
    (∀ᶠ x : ℝ in atTop, D x = A x * F x) ∧
    (∀ᶠ x : ℝ in atTop, -D (-x) = A x * F (-x)) ∧ LSeries.abscissaOfAbsConv a < ⊤ ∧
    (∀ᶠ x : ℝ in atTop, B x ≠ 0 ∧ F x = B x * LSeries a x) ∧
    (∀ i : ℕ, ∃ w : ℂ, w ≠ 0 ∧ a (i+1) = w * c i)

theorem RayExpansion.vanish {c : ℕ → ℂ} (r : RayExpansion c) (i : ℕ) : c i = 0 := by
  obtain ⟨a,F,D,A,B,b,hb,hf,hd,ha,hn,hp,hm,habs,hl,hw⟩ := r
  obtain ⟨w,hne,heq⟩ := hw i
  have h := ray_coefficients hb hf hd ha hn hp hm habs hl (i+1) (Nat.succ_ne_zero _)
  rw [heq] at h
  exact (mul_eq_zero.mp h).resolve_left hne

variable [FiniteDimensional ℂ W]

theorem cross_only (u : X → W) (v : Y → W) (P M : ℕ → Dual ℂ W)
    (sep : ∀ w : W, (∀ i, P i w = 0) → (∀ i, M i w = 0) → w = 0)
    (plus : ∀ w : W, (∀ i, M i w = 0) → RayExpansion (fun i => P i w))
    (minus : ∀ w : W, (∀ i, P i w = 0) → RayExpansion (fun i => M i w))
    (pm : ∀ i j, gram u (P i) (M j) = gram v (P i) (M j)) : gram u = gram v :=
  extend_pair P M (fun w h => sep w h (minus w h).vanish)
    (fun w h => sep w (plus w h).vanish h) _ _ pm

/-- No nonzero reference block can go undetected by the comparison list. -/
theorem cross_bound (u : X → W) (v : Y → W) (P M : ℕ → Dual ℂ W)
    (sep : ∀ w : W, (∀ i, P i w = 0) → (∀ i, M i w = 0) → w = 0)
    (plus : ∀ w : W, (∀ i, M i w = 0) → RayExpansion (fun i => P i w))
    (minus : ∀ w : W, (∀ i, P i w = 0) → RayExpansion (fun i => M i w))
    (pm : ∀ i j, gram u (P i) (M j) = gram v (P i) (M j))
    (a : X) (d : Dual ℂ W) (ha : d (u a) = 1) (hz : ∀ b, b ≠ a → d (u b) = 0)
    (t : ℝ) (bound : ∀ b, v b ≠ 0 → t ≤ 7/64) : t ≤ 7/64 := by
  obtain ⟨b,hb⟩ := detected_row u v (cross_only u v P M sep plus minus pm) a d ha hz
  exact bound b (fun hv => hb (by rw [hv, map_zero]))

#print axioms RayExpansion.vanish
#print axioms cross_only
#print axioms cross_bound
end GoldbachBelowTwo.Hydra051.Calibration
