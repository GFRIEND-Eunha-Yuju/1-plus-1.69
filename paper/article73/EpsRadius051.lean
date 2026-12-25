import Mathlib

/-! Convert epsilon growth on powers of a fixed base to geometric growth. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Hydra051.Satake

/-- At each strict radius `S`, choose `ε = log_p S - θ` and keep the same
constant for all `k`. The base need not be prime. -/
theorem eps_radius {θ : ℝ} {p : ℕ} {a : ℕ → ℂ} (hp : 1 < p)
    (growth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k : ℕ,
      ‖a (p ^ k)‖ ≤ C * ((p ^ k : ℕ) : ℝ) ^ (θ + ε)) :
    ∀ S : ℝ, (p : ℝ) ^ θ < S → ∃ C : ℝ, ∀ k : ℕ, ‖a (p ^ k)‖ ≤ C * S ^ k := by
  intro S hS
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp1
  have hS0 : 0 < S := (Real.rpow_pos_of_pos hp0 θ).trans hS
  have hε : 0 < Real.logb (p : ℝ) S - θ :=
    sub_pos.mpr ((Real.lt_logb_iff_rpow_lt hp1 hS0).mpr hS)
  obtain ⟨C, hC⟩ := growth _ hε
  refine ⟨C, fun k => ?_⟩
  specialize hC k
  rw [Nat.cast_pow, add_comm θ, sub_add_cancel, ← Real.rpow_pow_comm hp0.le,
    Real.rpow_logb hp0 hp1.ne' hS0] at hC
  exact hC

end GoldbachBelowTwo.Hydra051.Satake
