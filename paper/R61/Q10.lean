import R61.Base61

/-! Q10 audit.

The release proof has `Prefix54.eventual`, but the downstream R60 statements
need the same property from the explicit tower threshold `E 7 14000`.
This file isolates the exact finite-witness bridge. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Q10
open Filter

/-- The existing eventual theorem supplies an unspecified natural cutoff. -/
theorem eventual_witness :
    ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N → Prefix54.Uniform N := by
  rcases eventually_atTop.mp Prefix54.eventual with ⟨n₀, hn₀⟩
  exact ⟨n₀, fun N hN => hn₀ N hN⟩

/-- An explicit upper bound on that cutoff transfers the result to `threshold`. -/
theorem transfer_of_witness {n₀ : ℕ}
    (hU : ∀ N : ℕ, n₀ ≤ N → Prefix54.Uniform N)
    (hcut : n₀ ≤ threshold) :
    ∀ N : ℕ, threshold ≤ N → Prefix54.Uniform N := by
  intro N hN
  exact hU N (hcut.trans hN)

/-- Exact missing finite theorem required to close the Q10 assignment. -/
theorem threshold_transfer_of_bounded_eventual_witness
    (hfinite : ∃ n₀ : ℕ, n₀ ≤ threshold ∧
      ∀ N : ℕ, n₀ ≤ N → Prefix54.Uniform N) :
    ∀ N : ℕ, threshold ≤ N → Prefix54.Uniform N := by
  rcases hfinite with ⟨n₀, hcut, hU⟩
  exact transfer_of_witness hU hcut

end Article169.Q10
