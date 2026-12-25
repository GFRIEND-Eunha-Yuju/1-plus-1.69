import MaaShift42
import CoverS200

/-! The pointwise Maaß chart identity for the actual Fricke matrix.
Only the left row is used for automorphy. The right row is its Fricke pullback,
not assumed to have a prescribed translation or prescribed Fourier coefficients. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review200.PrintedRaw (fricke fricke_shift)

namespace GoldbachBelowTwo.Hydra051.FrickePoint43
open FoldPairs.RaySum Forum40

variable {q : ℕ} {F G : Maa} {K L : HolData}

/-- In SL₂ itself, the right translation in the chart has the positive sign. -/
theorem sigma_decomp (hq : 0 < q) :
    sigmaCusp q 1 = Review205.shift 1 * fricke q hq * Review205.shift (1 / (q : ℝ)) := by
  have h0 : Review205.shift 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Review205.shift]
  rw [← fricke_shift hq, mul_assoc, ← Review205.shift_sum, neg_div, add_neg_cancel, h0, mul_one]

/-- Moving the unit translation past W gives the inverse lower unipotent at level q. -/
theorem shift_fricke (hq : 0 < q) :
    Review205.shift 1 * fricke q hq = fricke q hq * (rayGamma q)⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  have hn : Real.sqrt (q : ℝ) ≠ 0 := by positivity
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  ext i j
  fin_cases i <;> fin_cases j <;> change ent _ _ _ = ent _ _ _ <;>
    simp only [lsEnt_mul] <;> simp [Review205.shift, fricke, rayGamma, ent]
  field_simp
  nlinarith

/-- The entire discrepancy on the left of the horizontal shift is in Γ₀(q). -/
theorem inv_mul_sigma (hq : 0 < q) :
    (fricke q hq)⁻¹ * sigmaCusp q 1 = (rayGamma q)⁻¹ * Review205.shift (1 / (q : ℝ)) := by
  rw [sigma_decomp hq, shift_fricke hq, mul_assoc (fricke q hq), inv_mul_cancel_left]

/-- The two Fricke conventions are different matrices but act identically in weight zero. -/
theorem inv_action (hq : 0 < q) (z : ℍ) :
    (fricke q hq)⁻¹ • z = fricke q hq • z := by
  have e : (fricke q hq)⁻¹ = -fricke q hq := by
    obtain ⟨a, b, c, d⟩ := lsEnt_inv (fricke q hq)
    ext i j
    change ent (fricke q hq)⁻¹ i j = -ent (fricke q hq) i j
    fin_cases i <;> fin_cases j
    · exact a.trans (show (0 : ℝ) = -0 by simp)
    · exact b
    · exact c
    · exact d.trans (show (0 : ℝ) = -0 by simp)
  rw [e]
  exact UpperHalfPlane.neg_smul (Matrix.SpecialLinearGroup.mapGL ℝ (fricke q hq)) z

/-- Already a single lower-unipotent invariance of the original function is enough. -/
theorem point (hq : 0 < q) {f : ℍ → ℂ} (hf : ∀ z : ℍ, f (rayGamma q • z) = f z) (w : ℍ) :
    f ((fricke q hq)⁻¹ • (sigmaCusp q 1 • w)) = f (Review205.shift (1 / (q : ℝ)) • w) := by
  rw [← mul_smul, inv_mul_sigma hq, mul_smul]
  exact (hf _).symm.trans (congrArg f (smul_inv_smul (rayGamma q) _))

/-- Use precisely the integral Γ₀-invariance field of the left Maaß forms. -/
theorem hs_of_invariant (hq : 0 < q)
    (hf : ∀ i, ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, F.form i (γ • z) = F.form i z)
    (hg : ∀ i (z : ℍ), G.form i z = F.form i ((fricke q hq)⁻¹ • z)) :
    ∀ i (w : ℍ), G.form i (sigmaCusp q 1 • w) = F.form i (Review205.shift (1 / (q : ℝ)) • w) := by
  intro i w
  rw [hg]
  refine point hq ?_ w
  intro z
  rw [rayGamma_eq_rayMatrix, hf i _ (Calibration.rayMatrix_mem q)]

/-- The `hs` argument of `MaaShift42.maa_of_basis` for the inverse pullback. -/
theorem hs_of_basis (hq : 0 < q) (hf : (table F K).BasisAt q)
    (hg : ∀ i (z : ℍ), G.form i z = F.form i ((fricke q hq)⁻¹ • z)) :
    ∀ i (w : ℍ), G.form i (sigmaCusp q 1 • w) = F.form i (Review205.shift (1 / (q : ℝ)) • w) :=
  hs_of_invariant hq (fun i ↦ (hf.cusp i).invariant) hg

/-- Same interface if the right basis was defined using W rather than its inverse. -/
theorem hs_of_fricke (hq : 0 < q) (hf : (table F K).BasisAt q)
    (hg : ∀ i (z : ℍ), G.form i z = F.form i (fricke q hq • z)) :
    ∀ i (w : ℍ), G.form i (sigmaCusp q 1 • w) = F.form i (Review205.shift (1 / (q : ℝ)) • w) := by
  refine hs_of_basis hq hf ?_
  intro i z
  rw [inv_action, hg]

/-- End-to-end last conjunct of `Joint41.Chart`, without a chart identity as input. -/
theorem maa_of_basis (hq : 0 < q) (hf : (table F K).BasisAt q) (hb : (table G L).BasisAt q)
    (ef : Expansion F 1) (eg : Expansion G (sigmaCusp q 1)) (hev : F.ev = G.ev)
    (hg : ∀ i (z : ℍ), G.form i z = F.form i ((fricke q hq)⁻¹ • z)) :
    ∀ i (n : ℕ), 0 < n → untwist q (sigmaCusp q 1) n * G.rhoW i (sigmaCusp q 1) n =
      F.rhoW i 1 n :=
  MaaShift42.maa_of_basis ef eg hev hb (hs_of_basis hq hf hg)

#print axioms sigma_decomp
#print axioms shift_fricke
#print axioms inv_mul_sigma
#print axioms inv_action
#print axioms point
#print axioms hs_of_invariant
#print axioms hs_of_basis
#print axioms hs_of_fricke
#print axioms maa_of_basis
end GoldbachBelowTwo.Hydra051.FrickePoint43
