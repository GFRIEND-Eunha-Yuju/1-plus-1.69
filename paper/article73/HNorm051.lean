import HydraGrowth051

/-! Width-one q-expansion bounds and the holomorphic rows of `HGrowth`.
The normalization preserves each individual constant, even for a vanishing first coefficient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped UpperHalfPlane
open GoldbachBelowTwo.V7Port.Spectral (ent)
open Review207.Budget.Fold.Journal.Book (Weights holoScale)
open Review207.Budget.Fold.Print (raw root)
open Z216.Fold.Print.T17 (power17 power17_ne)
open Audit236 (HolData psiQ slashH root_power Petersson gammaGL)

namespace GoldbachBelowTwo.Hydra051

variable {k n : ℕ} {H : HolData}

/-- At the identity chart `psiQ` reads the actual Mathlib coefficient, divided by `holoScale`. -/
theorem psiQ_one_mul_holoScale (k : ℕ) (f : ℍ → ℂ) (hn : 0 < n) :
    psiQ k f 1 n * holoScale k n = PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 f) := by
  have hs : slashH 1 k f = f := by
    funext w
    simp [slashH, ent]
  have hne : holoScale k n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [psiQ, Int.toNat_natCast, hs, div_mul_cancel₀ _ hne]

/-- `raw` restores the square root of `n`; the entire archimedean constant cancels. -/
theorem raw_psiQ_eq (f : ℍ → ℂ) (hk : Even k) (hn : 0 < n) :
    raw (fun m ↦ ((4 * Real.pi : ℝ) : ℂ) ^ (k / 2) * psiQ k f 1 m) n =
      PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 f) /
        (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  have hp : power17 k n = (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    rw [power17, Int.cast_natCast]
  have hs : holoScale k n = ((4 * Real.pi : ℝ) : ℂ) ^ (k / 2) * (root n * power17 k n) := by
    rw [holoScale, Complex.ofReal_mul, Complex.ofReal_natCast, mul_pow, root_power hk hn]
  rw [← hp, eq_div_iff (power17_ne k hn), raw, ← psiQ_one_mul_holoScale k f hn, hs]
  ac_rfl

/-- The real power is positive before coercion to `ℂ`, so no phase or absolute value remains. -/
theorem norm_raw_psiQ (f : ℍ → ℂ) (hk : Even k) (hn : 0 < n) :
    ‖raw (fun m ↦ ((4 * Real.pi : ℝ) : ℂ) ^ (k / 2) * psiQ k f 1 m) n‖ =
      ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 f)‖ / (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  rw [raw_psiQ_eq f hk hn, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

/-- Pointwise equivalence for the very same `C` and `ε`, without a sign condition on either. -/
theorem norm_raw_psiQ_le_iff (f : ℍ → ℂ) (hk : Even k) (hn : 0 < n) (C ε : ℝ) :
    ‖raw (fun m ↦ ((4 * Real.pi : ℝ) : ℂ) ^ (k / 2) * psiQ k f 1 m) n‖ ≤ C * (n : ℝ) ^ ε ↔
      ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 f)‖ ≤
        C * (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε) := by
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [norm_raw_psiQ f hk hn, div_le_iff₀ (Real.rpow_pos_of_pos h _), Real.rpow_add h,
    mul_assoc, mul_comm ((n : ℝ) ^ ε)]

/-- Unnormalized growth of one row. The constant may depend on the row and on `ε`. -/
def QExpansionGrowth (k : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 f)‖ ≤
      C * (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε)

theorem hgrowth_iff_qExpansion (H : HolData) :
    HGrowth H ↔ ∀ k : Weights false, ∀ j : Fin (H.dim k.val),
      QExpansionGrowth k.val (H.form k.val j) := by
  unfold HGrowth Satake.Growth QExpansionGrowth
  refine forall_congr' fun k ↦ forall_congr' fun j ↦ forall_congr' fun ε ↦ ?_
  refine forall_congr' fun _ ↦ exists_congr fun C ↦ forall_congr' fun n ↦ ?_
  refine forall_congr' fun hn ↦ ?_
  rw [zero_add]
  exact norm_raw_psiQ_le_iff (H.form k.val j) k.property.1 hn C ε

/-- Entry point with ordinary positive even weights, including `k = 2`. -/
theorem hgrowth_of_qExpansion (h : ∀ k : ℕ, 0 < k → Even k → ∀ j : Fin (H.dim k),
    QExpansionGrowth k (H.form k j)) : HGrowth H := by
  apply (hgrowth_iff_qExpansion H).mpr
  intro k j
  exact h k.val (lt_of_lt_of_le (by decide : 0 < 2) k.property.2.1) k.property.1 j

/-- A bound stated directly on bundled Mathlib cusp forms can be specialized to a Petersson row. -/
theorem hgrowth_of_cuspForm {μ : MeasureTheory.Measure ℍ} {z : ℕ} (p : Petersson μ z H)
    (h : ∀ k : Weights false, ∀ F : CuspForm (gammaGL z) (k.val : ℤ),
      QExpansionGrowth k.val F) : HGrowth H := by
  apply (hgrowth_iff_qExpansion H).mpr
  intro k j
  obtain ⟨F, hF⟩ := (p k).cusp j
  rw [← hF]
  exact h k F

end GoldbachBelowTwo.Hydra051
