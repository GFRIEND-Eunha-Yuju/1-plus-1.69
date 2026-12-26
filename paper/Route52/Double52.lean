import Route52.L05
import Route52.L06

/-! Explicit bounds for the ordered convolution over reduced residues modulo 30. -/
set_option autoImplicit false
namespace Article169.Double52
open Finset Real

/-- Filtering by the first factor retains every pair on the product boundary. -/
theorem convolution_le_double (D : ℕ) :
    L06.convolution D ≤
      ∑ m ∈ Icc 1 D with m.Coprime 30,
        ∑ n ∈ Icc 1 (D / m) with n.Coprime 30, 1 / ((m : ℝ) * n) :=
  (L06.convolution_eq D).le

/-- Evaluate the leading coefficient using the eight reduced residues. -/
theorem convolution_le_sharp (D : ℕ) :
    L06.convolution D ≤ 8 / 225 * (log D) ^ 2 + 16 / 15 * log D + 4 := by
  have h := (convolution_le_double D).trans (L05.double_le_sharp D)
  rw [L05.totient30, Nat.cast_ofNat] at h
  linarith only [h]

/-- The rounded bound also covers the empty convolution at zero. -/
theorem convolution_le (D : ℕ) :
    L06.convolution D ≤ 0.036 * (log D) ^ 2 + 2 * log D + 4 := by
  linarith only [convolution_le_sharp D, sq_nonneg (log D), log_natCast_nonneg D]

end Article169.Double52
