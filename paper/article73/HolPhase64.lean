import ScalarRoot63

/-! Holomorphic Fourier coefficients on the Fricke chart and the engineering chart. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
noncomputable section
open scoped UpperHalfPlane MatrixGroups ModularForm Classical
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu Audit236 Review208
open Review200.PrintedRaw (fricke unit_shift)
open Review207.Budget.Fold.Journal.Book (Weights)
open Z216.Fold.Print.T17 (charts)
namespace GoldbachBelowTwo.Hydra051.Fricke64

/-- The primitive column (0,1) has width q; its determinant-one scaling is W_q. -/
private theorem hol_scaling {q : ℕ} (hq : 0 < q) : IsScalingMatrix q (fricke q hq) := by
  let u : Review200.PrintedRaw.Lift := ⟨0, -1, 1, 0, by norm_num⟩
  have hw : (0 : ℤ) < q := by exact_mod_cast hq
  have hd : ∀ j : ℤ, (q : ℤ) ∣ u.c ^ 2 * j ↔ (q : ℤ) ∣ j := by simp [u]
  have he : u.mat * Projective59.diag q hw = fricke q hq := by
    ext i j
    fin_cases i <;> fin_cases j <;> change ent _ _ _ = ent _ _ _ <;>
      simp only [lsEnt_mul] <;>
      simp [u, Review200.PrintedRaw.Lift.mat, Projective59.diag, fricke, ent, div_eq_mul_inv]
  rw [← he]
  exact (Projective59.scale_diag u q hw hd (Bridge38.conj_iff q u)).1

/-- The left integral translation acts trivially; the right translation is positive. -/
private theorem hol_chart {q k : ℕ} (hq : 0 < q) {f : ℍ → ℂ} (hf : IsHoloCuspForm q k f) :
    slashH (sigmaCusp q 1) k f =
      fun w : ℍ => slashH (fricke q hq) k f (Review205.shift (1 / (q : ℝ)) • w) := by
  have ht : InGamma0 q (Review205.shift 1) := by
    simpa only [one_mul, inv_one, mul_one] using unit_shift (charts hq).1
  have hi : slashH (Review205.shift 1) k f = f := by
    rw [← slash_as_translate]
    obtain ⟨A, rfl⟩ := hf
    exact A.slash_action_eq' _ (gamma_mem ht)
  funext w
  rw [FrickePoint43.sigma_decomp hq, ← Action62.compose, ← Action62.compose, hi]
  simp [slashH, Review205.shift, ent]

/-- The actual positive q-expansion coefficient on J is e(n/q) times that on W_q. -/
theorem hshift {q n : ℕ} (hq : 0 < q) (hn : 0 < n) {K : HolData}
    (p : Petersson (areaAt q) q K) (F : Maa) (k : Weights false) (j : Fin (K.dim k.val)) :
    (table F K).psi k.val j (sigmaCusp q 1) n =
      eAdd ((n : ℝ) / q) * (table F K).psi k.val j (fricke q hq) n := by
  have hf := (p k).cusp j
  have hs := ChartSlash42.hsums_shift (q_series hf (hol_scaling hq)) (1 / (q : ℝ))
  rw [← hol_chart hq hf] at hs
  have hj : IsScalingMatrix q (sigmaCusp q 1) := (charts hq).2.1
  simpa only [table, Int.cast_natCast, ← mul_div_assoc, mul_one] using (q_unique hf hj hs hn).symm

#check @hshift
#print axioms hshift
end GoldbachBelowTwo.Hydra051.Fricke64
