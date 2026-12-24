import ActualCosets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge

/-- A bounded lower slice and an eventual radial estimate suffice at one height.
The argument uses no division by the radial factor and leaves the zero mode free. -/
theorem summable_of_Wzero_pair {t y : ℝ} {ρ f g : ℤ → ℂ}
    (hb : ∃ C : ℝ, ∀ d : ℤ, ‖g d‖ ≤ C)
    (hf : ∀ d : ℤ, d ≠ 0 → f d = ρ d * Wzero t y d.natAbs)
    (hg : ∀ d : ℤ, d ≠ 0 → g d = ρ d * Wzero t (y / 8) d.natAbs)
    (hr : ∃ B : ℝ, 0 < B ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop,
      ‖Wzero t y m‖ ≤ B * Real.exp (-a * (m : ℝ)) * ‖Wzero t (y / 8) m‖) :
    Summable f := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, hB, a, ha, hratio⟩ := hr
  have hlt : Real.exp (-a) < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_neg_of_pos ha)
  have hs : Summable (fun m : ℕ ↦ B * Real.exp (-a) ^ m * C) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left B).mul_right C
  have side (σ : ℕ → ℤ) (hσ : ∀ m, (σ m).natAbs = m) :
      Summable (fun m : ℕ ↦ f (σ m)) := by
    refine Summable.of_norm_bounded_eventually_nat hs ?_
    filter_upwards [hratio, eventually_gt_atTop (0 : ℕ)] with m hm hm0
    have hd : σ m ≠ 0 := Int.natAbs_pos.mp (by rwa [hσ])
    have hbound := hC (σ m)
    rw [hg _ hd, norm_mul, hσ] at hbound
    rw [mul_comm (-a) (m : ℝ), Real.exp_nat_mul] at hm
    rw [hf _ hd, norm_mul, hσ]
    calc
      _ ≤ ‖ρ (σ m)‖ * (B * Real.exp (-a) ^ m * ‖Wzero t (y / 8) m‖) :=
        mul_le_mul_of_nonneg_left hm (norm_nonneg _)
      _ = B * Real.exp (-a) ^ m * (‖ρ (σ m)‖ * ‖Wzero t (y / 8) m‖) :=
        mul_left_comm _ _ _
      _ ≤ B * Real.exp (-a) ^ m * C :=
        mul_le_mul_of_nonneg_left hbound (mul_nonneg hB.le (pow_nonneg (Real.exp_pos _).le _))
  exact Summable.of_nat_of_neg (side (fun m ↦ (m : ℤ)) Int.natAbs_natCast)
    (side (fun m ↦ -(m : ℤ)) (fun m ↦ (Int.natAbs_neg _).trans (Int.natAbs_natCast m)))

/-- Absolute summability at every positive real height, allowing a proof-indexed slice. -/
theorem summable_of_Wzero_decay_pos {t : ℝ} {ρ : ℤ → ℂ} {A : (y : ℝ) → 0 < y → ℤ → ℂ}
    (hb : ∀ (y : ℝ) (hy : 0 < y), ∃ C : ℝ, ∀ d : ℤ, ‖A y hy d‖ ≤ C)
    (hf : ∀ (y : ℝ) (hy : 0 < y) (d : ℤ), d ≠ 0 → A y hy d = ρ d * Wzero t y d.natAbs)
    (hr : ∀ y : ℝ, 0 < y → ∃ B : ℝ, 0 < B ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop,
      ‖Wzero t y m‖ ≤ B * Real.exp (-a * (m : ℝ)) * ‖Wzero t (y / 8) m‖) :
    ∀ (y : ℝ) (hy : 0 < y), Summable (A y hy) := by
  intro y hy
  have h8 : 0 < y / 8 := div_pos hy (by norm_num)
  exact summable_of_Wzero_pair (hb _ h8) (hf y hy) (hf _ h8) (hr y hy)

/-- The coefficient family in the form used by `Independent.Fourier`. -/
theorem summable_of_Wzero_decay {t : ℝ} {ρ : ℤ → ℂ} {A : ℝ → ℤ → ℂ}
    (hb : ∀ y : ℝ, 0 < y → ∃ C : ℝ, ∀ d : ℤ, ‖A y d‖ ≤ C)
    (hf : ∀ y : ℝ, 0 < y → ∀ d : ℤ, d ≠ 0 → A y d = ρ d * Wzero t y d.natAbs)
    (hr : ∀ y : ℝ, 0 < y → ∃ B : ℝ, 0 < B ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop,
      ‖Wzero t y m‖ ≤ B * Real.exp (-a * (m : ℝ)) * ‖Wzero t (y / 8) m‖) :
    ∀ y : ℝ, 0 < y → Summable (A y) :=
  summable_of_Wzero_decay_pos (A := fun y _ ↦ A y) hb hf hr

#print axioms summable_of_Wzero_pair
#print axioms summable_of_Wzero_decay_pos
#print axioms summable_of_Wzero_decay

end GoldbachBelowTwo.Hydra051.Independent
