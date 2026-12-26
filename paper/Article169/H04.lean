import Article169.Weighted
import Article169.G20

/-! Absolute prime-power errors for the grouped band coefficients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.H04
open Finset Real Weighted F20

variable {N d : ℕ} {w : Finset ℕ → ℝ}

private theorem coeff_bound (hn : threshold ≤ N)
    (h : ∀ q ∈ interval N d, |coeff N d w q| ≤ 36 * tau q ^ 3) :
    ∀ q ∈ Icc 1 (G12.level N d), |coeff N d w q| ≤ (1 + log N) * G20.tau q ^ 3 := by
  have hl : 36 ≤ 1 + log N := by linarith only [Sector.at_tower hn]
  intro q hq
  exact (h q hq).trans (mul_le_mul_of_nonneg_right hl (by unfold tau; positivity))

/-- Absolute mass on the entire interval, including noncoprime moduli. -/
theorem coeff_mass (hn : threshold ≤ N) (hd : (d : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ))
    (h : ∀ q ∈ interval N d, |coeff N d w q| ≤ 36 * tau q ^ 3) :
    ∑ q ∈ interval N d, |coeff N d w q| ≤ (G12.level N d : ℝ) * (1 + log N)^513 :=
  G20.coeff_mass hn (G12.level_bound (Nat.zero_lt_one.trans (above hn)) hd)
    (by decide : 3 ≤ 9) (coeff_bound hn h)

/-- Dropping the coprimality restriction only enlarges the absolute error. -/
theorem weighted_powers_le_strong (hn : threshold ≤ N) (hd : (d : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ))
    (h : ∀ q ∈ interval N d, |coeff N d w q| ≤ 36 * tau q ^ 3) :
    (∑ q ∈ coprime N d, |coeff N d w q| * |psiAP (x N) q N - thetaAP (x N) q N|) ≤
      H N / 10^150 := by
  have hx : x N ≤ N := Nat.cast_le.mpr (Nat.sub_le N 2)
  have hl := G12.level_bound (Nat.zero_lt_one.trans (above hn)) hd
  refine le_trans ?_ (G20.weighted_powers_le hn hl (by decide : 3 ≤ 9)
    (coeff_bound hn h) (fun _ => N) (fun _ => x N) (fun _ _ => hx))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The prime-power contribution fits the stated error allowance. -/
theorem weighted_powers_le (hn : threshold ≤ N) (hd : (d : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ))
    (h : ∀ q ∈ interval N d, |coeff N d w q| ≤ 36 * tau q ^ 3) :
    (∑ q ∈ coprime N d, |coeff N d w q| * |psiAP (x N) q N - thetaAP (x N) q N|) ≤
      H N / 10^120 :=
  (weighted_powers_le_strong hn hd h).trans
    (div_le_div_of_nonneg_left (P13.hpos (above hn)).le (by norm_num) (by norm_num))

end Article169.H04
