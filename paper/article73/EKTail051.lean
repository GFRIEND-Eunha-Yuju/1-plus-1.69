import EKLimit051

/-! The large-real-axis input of `approx_of_raw_and_tail` from two square masses
and a twice-transferred kernel identity. All x-integrals below use dx, not dx/x. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open MeasureTheory Set Filter GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.EKLimit
open EKUnique FoldPairs

/-- The real-axis kernel, with the spectral multiplier inside the pairing. -/
def tailKernel (t x : ℝ) : ℂ :=
  (Real.cosh (Real.pi * t) : ℂ) * besselK (2 * Complex.I * t) x

theorem tailKernel_complex (t x : ℝ) :
    tailKernel t x = Complex.cosh (Real.pi * (t : ℂ)) * besselK (2 * Complex.I * t) x := by
  rw [tailKernel, Complex.ofReal_cosh, Complex.ofReal_mul]

/-- Input 1: unweighted square mass on the positive ray, for every real parameter. -/
def tailKernelL2 : Prop := ∀ t : ℝ,
  IntegrableOn (fun x ↦ ‖tailKernel t x‖ ^ 2) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), ‖tailKernel t x‖ ^ 2) ≤ Real.pi ^ 2 / 4

/-- Input 2: one bound for the whole sequence of transferred tests at a fixed b. -/
def tailTestsL2 (h : ℕ → ℝ → ℂ) (B : ℝ) : Prop := ∀ k : ℕ,
  IntegrableOn (fun x ↦ ‖h k x‖ ^ 2) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), ‖h k x‖ ^ 2) ≤ B

/-- Input 3, pointwise: no conjugation and no further measure factor. -/
def tailPairing (b : ℝ) (h : ℕ → ℝ → ℂ) (k : ℕ) (t : ℝ) : Prop :=
  (((4 * t ^ 2) ^ 2 : ℝ) : ℂ) * negK (EKTest.u b k) t =
    8 * ∫ x in Ioi (0 : ℝ), tailKernel t x * h k x

/-- Use a real integrable majorant; no additional complex product hypothesis. -/
theorem norm_pairing_le_half_squares {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Ioi 0))
    (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) (Ioi 0)) :
    ‖∫ x in Ioi (0 : ℝ), f x * g x‖ ≤
      ((∫ x in Ioi (0 : ℝ), ‖f x‖ ^ 2) + (∫ x in Ioi (0 : ℝ), ‖g x‖ ^ 2)) / 2 := by
  rw [← integral_add hf hg, ← integral_div]
  refine norm_integral_le_of_norm_le ((Integrable.add hf hg).div_const 2)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  nlinarith only [sq_nonneg (‖f x‖ - ‖g x‖)]

/-- Keep the stronger quartic estimate before passing to the cubic majorant. -/
theorem negK_quartic_of_l2 {b B : ℝ} {h : ℕ → ℝ → ℂ} {k : ℕ} {t : ℝ}
    (hK : tailKernelL2) (hh : tailTestsL2 h B) (he : tailPairing b h k t) :
    (4 * t ^ 2) ^ 2 * ‖negK (EKTest.u b k) t‖ ≤ 4 * (Real.pi ^ 2 / 4 + B) := by
  obtain ⟨iK, mK⟩ := hK t
  obtain ⟨ih, mh⟩ := hh k
  have hp := norm_pairing_le_half_squares iK ih
  unfold tailPairing at he
  have hn := congrArg (fun z : ℂ ↦ ‖z‖) he
  have h8 : ‖(8 : ℂ)‖ = (8 : ℝ) := by simp
  rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _), norm_mul, h8] at hn
  rw [hn]
  linarith only [hp, mK, mh]

private theorem twice_cubic_le_quartic {t : ℝ} (ht : 1 < |t|) :
    2 * (1 + |t|) ^ 3 ≤ (4 * t ^ 2) ^ 2 := by
  calc
    _ ≤ 2 * (2 * |t|) ^ 3 := by
      have hs : 1 + |t| ≤ 2 * |t| := by linarith only [ht]
      gcongr
    _ ≤ 2 * (2 * |t|) ^ 3 * |t| := le_mul_of_one_le_right (by positivity) ht.le
    _ = (4 * t ^ 2) ^ 2 := by rw [← sq_abs t]; ring

/-- A single constant for every cutoff and both real rays. -/
theorem negK_tail_of_l2 {b B : ℝ} {h : ℕ → ℝ → ℂ}
    (hK : tailKernelL2) (hh : tailTestsL2 h B)
    (he : ∀ k : ℕ, ∀ t : ℝ, 1 < |t| → tailPairing b h k t) :
    ∀ k : ℕ, ∀ t : ℝ, 1 < |t| →
      ‖negK (EKTest.u b k) t‖ ≤ 2 * (Real.pi ^ 2 / 4 + B) * ((1 + |t|) ^ 3)⁻¹ := by
  intro k t ht
  have hq := negK_quartic_of_l2 hK hh (he k t ht)
  have hm := mul_le_mul_of_nonneg_right (twice_cubic_le_quartic ht)
    (norm_nonneg (negK (EKTest.u b k) t))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith only [hm, hq]

/-- The exact second argument of `approx_of_raw_and_tail`. The same h witnesses
both the mass and the pairing; it may depend on b but not on the spectral parameter. -/
theorem tail_of_l2_and_pairing (hK : tailKernelL2)
    (hh : ∀ b : ℝ, 0 < b → ∃ (h : ℕ → ℝ → ℂ) (B : ℝ), tailTestsL2 h B ∧
      ∀ k : ℕ, ∀ t : ℝ, 1 < |t| → tailPairing b h k t) :
    ∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ k : ℕ, ∀ u : ℝ, 1 < |u| →
      ‖negK (EKTest.u b k) u‖ ≤ C * ((1 + |u|) ^ 3)⁻¹ := by
  intro b hb
  obtain ⟨h, B, hi, he⟩ := hh b hb
  exact ⟨2 * (Real.pi ^ 2 / 4 + B), negK_tail_of_l2 hK hi he⟩

/-- End-to-end application; the off-centre raw integral formula remains independent. -/
theorem approx_of_raw_and_l2 (hf : ∀ b : ℝ, 0 < b → ∀ t : ℂ, strip t → t ≠ 0 →
      (∫ x in Ioi (0 : ℝ), raw b t x) = rawValue b t)
    (hK : tailKernelL2)
    (hh : ∀ b : ℝ, 0 < b → ∃ (h : ℕ → ℝ → ℂ) (B : ℝ), tailTestsL2 h B ∧
      ∀ k : ℕ, ∀ t : ℝ, 1 < |t| → tailPairing b h k t) :
    approx test negK :=
  approx_of_raw_and_tail hf (tail_of_l2_and_pairing hK hh)

end GoldbachBelowTwo.Hydra051.EKLimit
