import Article71

/-! BHM (2.15), first line, on a given original-area holomorphic frame.
The estimate is an input, not an existence statement for spectral data. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section
open scoped UpperHalfPlane Classical ContDiff
open GoldbachBelowTwo.V7Port.Spectral (ent)
open Review207.Budget.Fold.Journal.Book (Weights holoScale)
open Z216.Fold.Print.T17 (below hc17 wh17 rh17)
open Audit236

namespace GoldbachBelowTwo.Hydra051.Cut59

/-- BHM p.704: the coefficient of `e(mz)` is `ρ(m) m^(k/2)`.
Neither the book nor its normalization enters this definition. -/
def bhmRho72 (k m : ℕ) (f : ℍ → ℂ) : ℂ :=
  PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 f) / (m : ℂ) ^ (k / 2)

/-- The printed sum uses Γ(k)/(4π)^(k-1), and includes all even 2 ≤ k ≤ Y. -/
def bhmSum72 (D : Weights false → ℕ) (F : (k : Weights false) → Fin (D k) → ℍ → ℂ)
    (Y : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ below false (⌊Y⌋₊ + 1),
    ((k.val - 1).factorial : ℝ) / (4 * Real.pi) ^ (k.val - 1) *
      ∑ i : Fin (D k), (m : ℝ) * ‖bhmRho72 k.val m (F k i)‖ ^ 2

/-- BHM p.706 (2.15), holomorphic line, in its basis-invariant form.
The bound is uniform in the level, every supplied complete frame, height
and index. This predicate supplies no frame, Maaß data, or book. -/
def BHMRaw72 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, 0 < z →
    ∀ (D : Weights false → ℕ) (F : (k : Weights false) → Fin (D k) → ℍ → ℂ),
    (∀ k, Frame (areaAt z) z k.val (F k)) → ∀ Y : ℝ, 1 ≤ Y → ∀ m : ℕ, 1 ≤ m →
    bhmSum72 D F Y m ≤ C * ((z : ℝ) * Y * m) ^ d * Y ^ 2

/-- At infinity there is no width or phase factor. -/
theorem bhmRho72_scale (k m : ℕ) (f : ℍ → ℂ) :
    bhmRho72 k m f = ((4 * Real.pi : ℝ) : ℂ) ^ (k / 2) * psiQ k f 1 m := by
  have hs : slashH 1 k f = f := by funext w; simp [slashH, ent]
  have hp : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he : holoScale k m = ((4 * Real.pi : ℝ) : ℂ) ^ (k / 2) * (m : ℂ) ^ (k / 2) := by
    rw [holoScale, Complex.ofReal_mul, Complex.ofReal_natCast, mul_pow]
  rw [bhmRho72, psiQ, Int.toNat_natCast, hs, he, ← mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ hp)]

/-- Exact comparison for the same rows, without an analytic estimate. -/
theorem bhmPoint72 (A : Maa) (B : HolData) (Y : ℝ) (m : ℕ) :
    bhmSum72 (fun k => B.dim k.val) (fun k => B.form k.val) Y m =
      4 * Real.pi * Audit236.point (hc17 (table A B) Y) (wh17 (table A B))
        (rh17 (table A B) 1) m := by
  rw [bhmSum72, Audit236.point, hc_sigma, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((k.val - 1).factorial : ℝ) / (4 * Real.pi) ^ (k.val - 1) *
      ((m : ℝ) * ‖bhmRho72 k.val m (B.form k.val i)‖ ^ 2) =
    4 * Real.pi * (((k.val - 1).factorial : ℝ) * ‖psiQ k.val (B.form k.val i) 1 m‖ ^ 2 * m)
  have hk := k.property.2.1
  obtain ⟨j, hj⟩ := k.property.1
  have he : k.val / 2 * 2 = k.val - 1 + 1 := by omega
  rw [bhmRho72_scale, norm_mul, mul_pow _ _ 2, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), ← pow_mul, he, pow_succ]
  field_simp <;> ring

/-- Use `Source62` only at the zero test to obtain the original-area frame.
The single constant for the book is the printed constant divided by 4π. -/
theorem hol72 (tr : Source62) (r : BHMRaw72) :
    ∀ d : ℝ, 0 < d → ∃ c : ℝ, ∀ z : ℕ, 0 < z → ∀ Y : ℝ, 1 ≤ Y → ∀ m : ℕ, 1 ≤ m →
      (∃ (A : Maa) (B : HolData), Petersson (areaAt z) z B ∧
        Audit236.point (hc17 (table A B) Y) (wh17 (table A B)) (rh17 (table A B) 1) m ≤
          c * ((z : ℝ) * m * Y) ^ d * Y ^ 2) := by
  intro d hd
  obtain ⟨C, _, estimate⟩ := r d hd
  refine ⟨C / (4 * Real.pi), ?_⟩
  intro z hz
  obtain ⟨A, B, _, _, _, pe, _⟩ :=
    tr z hz false 0 (contDiff_const (c := (0 : ℂ))) HasCompactSupport.zero
      (by rw [tsupport_zero]; exact Set.empty_subset _) 1 1 one_pos one_pos
  intro Y hY m hm
  refine ⟨A, B, pe, ?_⟩
  have h := estimate z hz (fun k => B.dim k.val) (fun k => B.form k.val) pe Y hY m hm
  rw [bhmPoint72 A B Y m, mul_right_comm (z : ℝ) Y (m : ℝ)] at h
  apply (mul_le_mul_iff_right₀ (show 0 < 4 * Real.pi by positivity)).mp
  exact h.trans_eq (by rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (by positivity)])

#print axioms bhmRho72_scale
#print axioms bhmPoint72
#print axioms hol72
end GoldbachBelowTwo.Hydra051.Cut59
