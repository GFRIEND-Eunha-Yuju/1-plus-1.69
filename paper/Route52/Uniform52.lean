import Route52.Barrier52
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000
open scoped Classical
namespace Article169.Uniform52
open Finset Filter Real Assembly51 Thin RowsFloor52 Barrier52

/-- Even dropping both other nonnegative charges cannot pay this marked cost. -/
theorem obstruction : ∀ᶠ k : ℕ in atTop, ∀ (d : ℕ → ℕ → ℕ), (∀ r q, 1 ≤ d r q) →
    (∀ r ∈ latePrimes (2^k), ∀ q ∈ segment (2^k) r, (d r q:ℝ) ≤ (↑(2^k:ℕ):ℝ)^(0.225:ℝ)) →
    Wider51.mainTerm (2^k) + Diagonal51.rebate (2^k)
      - log (2^k:ℕ) * Radii52.price (2^k) d + 3 * ((↑(2^k:ℕ):ℝ) / log (2^k:ℕ))
        ≤ tolerance (2^k) := by
  filter_upwards [paid,grows.eventually (eventually_ge_atTop threshold),eventually_ge_atTop 1]
    with k h hn hk
  intro d hd hu
  have hl : 0 < log (2^k:ℕ) := by linarith only [K15.huge hn]
  have hcharge : 118 * ((↑(2^k:ℕ):ℝ) / log (2^k:ℕ)) ≤
      log (2^k:ℕ) * Radii52.price (2^k) d := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (Radii52.price_lower hn (even_power hk) d hd hu) hl.le)
    field_simp
  linarith only [h,hcharge]
end Article169.Uniform52
