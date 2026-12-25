import RowWave60
/-! Values on the genuine width-one chart, with both signs of the integral
bottom row allowed. The index of the sum remains the parabolic quotient. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section
open scoped UpperHalfPlane Classical
open GoldbachBelowTwo.V7Port.Spectral Review189 Review208
namespace GoldbachBelowTwo.Hydra051.RowValue60
open Projective59 OrbitRead59
variable {q : ℕ} {c d : ℤ}

/-- The width rescales the entire denominator, even for a vertical row. -/
theorem row_height (i : IndexB q) (γ : GammaAt q)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = (c : ℝ))
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (d : ℝ)) (z : ℍ) :
    (((chart i)⁻¹ * γ.1) • z : ℍ).im =
      (z.im / ‖(c : ℂ) * z + d‖ ^ 2) / (height i.1 : ℝ) := by
  rw [height_action, RowWave60.scaled_entry, RowWave60.scaled_entry, hc, hd,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_intCast,
    mul_assoc, ← mul_add, Complex.normSq_mul, Complex.normSq_ofReal,
    ← sq, Real.sq_sqrt (Nat.cast_nonneg _), Complex.normSq_eq_norm_sq]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The single power identity has no half-plane restriction. Split only
nonnegative reals, not a product of arbitrary complex powers. -/
theorem row_power (i : IndexB q) (γ : GammaAt q)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = (c : ℝ))
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (d : ℝ)) (z : ℍ) (s : ℂ) :
    ((((chart i)⁻¹ * γ.1) • z : ℍ).im : ℂ) ^ s =
      (height i.1 : ℂ) ^ (-s) * ((z.im : ℂ) / (↑‖(c : ℂ) * z + d‖ ^ 2 : ℂ)) ^ s := by
  rw [row_height i γ hc hd z, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (div_nonneg z.im_pos.le (sq_nonneg _)) (Nat.cast_nonneg _),
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.cpow_neg,
    div_eq_mul_inv, mul_comm]

/-- Exact summand of `Review208.coset_hasSum`, with the unscaled integral row. -/
theorem row_value (i : IndexB q) (γ : GammaAt q)
    (hc : ent ((frame i).mat⁻¹ * γ.1) 1 0 = (c : ℝ))
    (hd : ent ((frame i).mat⁻¹ * γ.1) 1 1 = (d : ℝ)) (z : ℍ) (s : HalfPlane) :
    cosetTerm (chart_ok i).1 z s (Quotient.mk _ γ) =
      (height i.1 : ℂ) ^ (-s.1) * ((z.im : ℂ) / (↑‖(c : ℂ) * z + d‖ ^ 2 : ℂ)) ^ s.1 :=
  row_power i γ hc hd z s.1

/-- One actual representative and its integral entries, independent of z and s. -/
theorem exists_row (i : IndexB q) (x : Cosets (chart_ok i).1) :
    ∃ (γ : GammaAt q) (c d : ℤ), Quotient.mk _ γ = x ∧
      ent ((frame i).mat⁻¹ * γ.1) 1 0 = (c : ℝ) ∧
      ent ((frame i).mat⁻¹ * γ.1) 1 1 = (d : ℝ) := by
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep x
  obtain ⟨N, hN, _⟩ := γ.2
  have hi : InGamma0 1 γ.1 := ⟨N, hN, by simp⟩
  obtain ⟨M, hM, _⟩ := inGamma0_mul (inGamma0_inv (Projective59.integral (frame i))) hi
  exact ⟨γ, M 1 0, M 1 1, hγ, hM 1 0, hM 1 1⟩

/-- For any chosen representatives, no extra convergence or sign hypothesis. -/
theorem rows_hasSum (i : IndexB q) (c d : Cosets (chart_ok i).1 → ℤ)
    (h : ∀ x, ∃ γ : GammaAt q, Quotient.mk _ γ = x ∧
      ent ((frame i).mat⁻¹ * γ.1) 1 0 = (c x : ℝ) ∧
      ent ((frame i).mat⁻¹ * γ.1) 1 1 = (d x : ℝ)) (z : ℍ) (s : HalfPlane) :
    HasSum (fun x => (height i.1 : ℂ) ^ (-s.1) *
      ((z.im : ℂ) / (↑‖(c x : ℂ) * z + d x‖ ^ 2 : ℂ)) ^ s.1)
      (Review205.heightSeries (seed i).val z s) := by
  refine (coset_hasSum (chart_ok i).1 z s).congr_fun (fun x => ?_)
  obtain ⟨γ, hx, hc, hd⟩ := h x
  exact (row_value i γ hc hd z s).symm.trans (congrArg (cosetTerm (chart_ok i).1 z s) hx)

/-- A single choice of actual rows for the entire half-plane and every point.
The quotient counts each class once; there is no factor of 1/2 here. -/
theorem heightSeries_rows (i : IndexB q) :
    ∃ c d : Cosets (chart_ok i).1 → ℤ,
      (∀ x, ∃ γ : GammaAt q, Quotient.mk _ γ = x ∧
        ent ((frame i).mat⁻¹ * γ.1) 1 0 = (c x : ℝ) ∧
        ent ((frame i).mat⁻¹ * γ.1) 1 1 = (d x : ℝ)) ∧
      ∀ (z : ℍ) (s : HalfPlane), Review205.heightSeries (seed i).val z s =
        (height i.1 : ℂ) ^ (-s.1) * ∑' x, ((z.im : ℂ) / (↑‖(c x : ℂ) * z + d x‖ ^ 2 : ℂ)) ^ s.1 := by
  choose γ c d h using exists_row i
  refine ⟨c, d, fun x => ⟨γ x, h x⟩, fun z s => ?_⟩
  rw [← tsum_mul_left]
  exact (rows_hasSum i c d (fun x => ⟨γ x, h x⟩) z s).tsum_eq.symm

end GoldbachBelowTwo.Hydra051.RowValue60
