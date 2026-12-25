import Law57

/-! Real Hecke representatives and the scalar matrix in the sheet involution. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups

namespace GoldbachBelowTwo.Hydra051.Hecke57

private theorem rep_real_det (p : ℕ) (i : Slot p) :
    ((rep p i).map (Int.castRingHom ℝ)).det = (p : ℝ) := by
  cases i <;> simp [rep, Matrix.det_fin_two]

def mat {p : ℕ} (hp : p.Prime) (i : Slot p) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((rep p i).map (Int.castRingHom ℝ))
    (by rw [rep_real_det]; exact_mod_cast hp.ne_zero)

def center {p : ℕ} (hp : p.Prime) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.scalar (Fin 2)
    (Units.mk0 (p : ℝ) (by exact_mod_cast hp.ne_zero))

theorem mat_val {p : ℕ} (hp : p.Prime) (i : Slot p) :
    (mat hp i).val = (rep p i).map (Int.castRingHom ℝ) := rfl

theorem center_val {p : ℕ} (hp : p.Prime) :
    (center hp).val = (p : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  change Matrix.scalar (Fin 2) (p : ℝ) = _
  rw [Matrix.scalar_apply]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split <;> simp

theorem center_smul {p : ℕ} (hp : p.Prime) (z : ℍ) : center hp • z = z :=
  UpperHalfPlane.glScalar_smul _ z

theorem center_denom {p : ℕ} (hp : p.Prime) (z : ℍ) :
    UpperHalfPlane.denom (center hp) z = (p : ℂ) := by
  simp [center]

theorem mat_det {p : ℕ} (hp : p.Prime) (i : Slot p) :
    (mat hp i).det.val = (p : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, mat_val, rep_real_det]

theorem center_det {p : ℕ} (hp : p.Prime) :
    (center hp).det.val = (p : ℝ) * p := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, center_val, Matrix.det_smul]
  simp [pow_two]

/-- Push the integral sheet identity to `GL₂(ℝ)` without reversing the factors. -/
theorem lift_mul {p q : ℕ} (hp : p.Prime) (t s : Slot p × GG q)
    (h : (s.2.val.val * rep p s.1) * (t.2.val.val * rep p t.1) = (p : ℤ) • (1 : Mat)) :
    ((s.2.val : GL (Fin 2) ℝ) * mat hp s.1) *
      ((t.2.val : GL (Fin 2) ℝ) * mat hp t.1) = center hp := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_mul, mat_val, mat_val, center_val]
  have h' := congrArg (fun A : Mat ↦ A.map (Int.castRingHom ℝ)) h
  simp only [Matrix.map_mul] at h'
  refine h'.trans ?_
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
  split <;> simp

#print axioms mat_val
#print axioms center_val
#print axioms center_smul
#print axioms center_denom
#print axioms mat_det
#print axioms center_det
#print axioms lift_mul

end GoldbachBelowTwo.Hydra051.Hecke57
