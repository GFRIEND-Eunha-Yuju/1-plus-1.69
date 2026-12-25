import HydraGrowth051

/-! Positive modes at infinity on the given family. No uniform row constant,
nonzero first coefficient, spectral restriction or change of basis is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Budget.Fold.Print (raw root)
open Z216.Fold.Print.T17 Audit236
namespace GoldbachBelowTwo.Hydra051
open Satake

/-- Pointwise conversion, in either direction, with the very same `C` and `ε`. -/
theorem norm_raw_le_iff_rhoW (A : Maa) (i : ℕ) {n : ℕ} (hn : 0 < n) (C ε : ℝ) :
    ‖raw (fun k ↦ A.rhoW i 1 k) n‖ ≤ C * (n : ℝ) ^ ((7 : ℝ) / 64 + ε) ↔
      ‖A.rhoW i 1 (n : ℤ)‖ ≤ C * (n : ℝ) ^ ((7 : ℝ) / 64 - 1 / 2 + ε) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : (n : ℝ) ^ ((1 : ℝ) / 2) * (C * (n : ℝ) ^ ((7 : ℝ) / 64 - 1 / 2 + ε)) =
      C * (n : ℝ) ^ ((7 : ℝ) / 64 + ε) := by
    rw [mul_left_comm, ← Real.rpow_add hp,
      show (1 : ℝ) / 2 + (7 / 64 - 1 / 2 + ε) = 7 / 64 + ε by ring]
  rw [raw, root, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← he, mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hp _)]

/-- Direct W-bound input for the `MGrowth` field of `MaassFourier`. -/
theorem mgrowth_of_rhoW (D : Family)
    (h : ∀ i : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      ‖(projected D.ev D.form).rhoW i 1 (n : ℤ)‖ ≤
        C * (n : ℝ) ^ ((7 : ℝ) / 64 - 1 / 2 + ε)) :
    MGrowth (projected D.ev D.form) := by
  intro i ε hε
  obtain ⟨C, hC⟩ := h i ε hε
  exact ⟨C, fun n hn ↦ (norm_raw_le_iff_rhoW _ i hn C ε).mpr (hC n hn)⟩

/-- In the project's √y K normalization, `raw` is exactly half the sampled mode. -/
theorem raw_projected_eq_half_sampleDI (D : Family) (i : ℕ) {n : ℕ} (hn : 0 < n) :
    raw (fun k ↦ (projected D.ev D.form).rhoW i 1 k) n =
      (2 : ℂ)⁻¹ * sampleDI (D.ev i) (D.form i) (n : ℤ) := by
  simp only [projected, one_smul]
  exact wh_pos _ hn

/-- K-normalized growth on the sampled coefficients gives the constant `C / 2`. -/
theorem mgrowth_of_sampleDI (D : Family)
    (h : ∀ i : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      ‖sampleDI (D.ev i) (D.form i) (n : ℤ)‖ ≤ C * (n : ℝ) ^ ((7 : ℝ) / 64 + ε)) :
    MGrowth (projected D.ev D.form) := by
  intro i ε hε
  obtain ⟨C, hC⟩ := h i ε hε
  refine ⟨(2 : ℝ)⁻¹ * C, fun n hn ↦ ?_⟩
  rw [raw_projected_eq_half_sampleDI D i hn, norm_mul, norm_inv, Complex.norm_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n hn) (by norm_num)

/-- A totalized `tsum` need not certify convergence on a zero line. On a nonzero line
`read_maass` recovers the coefficient; on a zero line the sampled integral is zero. -/
theorem sampleDI_eq_or_zero_of_maassTotal {a : ℝ} {f : ℍ → ℂ} {r : ℤ → ℂ}
    (h : MaassTotal (spec a) f r) (m : ℤ) : sampleDI a f m = r m ∨ sampleDI a f m = 0 := by
  by_cases hw : ∃ w, radial (spec a) m w ≠ 0
  · rw [sampleDI, dite_eq_left hw]
    by_cases hx : ∃ x, lineAt f hw.choose x ≠ 0
    · left
      obtain ⟨x, hx⟩ := hx
      have he : mode (lineAt f hw.choose) m = r m * radial (spec a) m hw.choose := by
        let w := hpt x hw.choose.im hw.choose.im_pos
        have hl : lineAt f w = lineAt f hw.choose := by
          funext t
          simp [lineAt, w, hpt]
        have hr := read_maass (w := w) h hx m
        rw [hl] at hr
        simpa [radial, w, hpt] using hr
      rw [he, mul_div_cancel_right₀ _ hw.choose_spec]
    · right
      have hz : ∀ x, lineAt f hw.choose x = 0 := fun x ↦ by_contra fun hn ↦ hx ⟨x, hn⟩
      simp [mode, hz]
  · right
    rw [sampleDI, dite_eq_right hw]

/-- The original K-expansion coefficients suffice. No extra `HasSum`, nonvanishing
or agreement between an independent coefficient table and `sampleDI` is assumed. -/
theorem mgrowth_of_maassTotal (D : Family) (r : ℕ → ℤ → ℂ)
    (hs : ∀ i, MaassTotal (spec (D.ev i)) (D.form i) (r i))
    (h : ∀ i, Growth (7 / 64) (fun n ↦ r i n)) : MGrowth (projected D.ev D.form) := by
  apply mgrowth_of_sampleDI
  intro i ε hε
  obtain ⟨C, hC⟩ := h i ε hε
  refine ⟨C, fun n hn ↦ le_trans ?_ (hC n hn)⟩
  rcases sampleDI_eq_or_zero_of_maassTotal (hs i) n with he | he
  · exact le_of_eq (congrArg norm he)
  · rw [he, norm_zero]
    exact norm_nonneg _

#check mgrowth_of_rhoW
#check mgrowth_of_sampleDI
#check mgrowth_of_maassTotal
#print axioms norm_raw_le_iff_rhoW
#print axioms mgrowth_of_rhoW
#print axioms raw_projected_eq_half_sampleDI
#print axioms mgrowth_of_sampleDI
#print axioms sampleDI_eq_or_zero_of_maassTotal
#print axioms mgrowth_of_maassTotal
end GoldbachBelowTwo.Hydra051
