import GoldbachBelowTwo.External.V7Port.Spectral.Automorphic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open Matrix UpperHalfPlane OnePoint
open scoped MatrixGroups ModularForm Pointwise
open GoldbachBelowTwo.V7Port.Spectral
namespace HolCusp47
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ} {c : OnePoint ℝ}

theorem rational (F : CuspForm Γ k) (hc : IsCusp c Γ) (M : GL (Fin 2) ℚ) :
    c.IsZeroAt (⇑F ∣[k] M.map (Rat.castHom ℝ)) k := by
  let _ := Subgroup.IsArithmetic.conj Γ M
  rw [← OnePoint.IsZeroAt.smul_iff]
  exact F.zero_at_cusps' ((hc.smul (M.map (Rat.castHom ℝ))).of_isFiniteRelIndex)

lemma scale {f : ℍ → ℂ} (hf : c.IsZeroAt f k) (w : ℂ) :
    c.IsZeroAt (w • f) k := by
  intro g hg
  rw [ModularForm.smul_slash]
  exact (hf g hg).smul _

lemma total (s : Finset ℕ) (f : ℕ → ℍ → ℂ) (h : ∀ i, c.IsZeroAt (f i) k) :
    c.IsZeroAt (fun z => ∑ i ∈ s, f i z) k := by
  induction s using Finset.induction_on with
  | empty =>
    intro g _
    simp [IsZeroAtImInfty, Filter.ZeroAtFilter, ModularForm.slash_def]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem affine (F : CuspForm Γ k) (hc : IsCusp c Γ) (a b d : ℕ) :
    c.IsZeroAt (fun z => F (affineMap a b d z)) k := by
  by_cases h : 0 < a ∧ 0 < d
  · obtain ⟨ha, hd⟩ := h
    let M : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, d]
      (by simp [Matrix.det_fin_two, ha.ne', hd.ne'])
    let G := M.map (Rat.castHom ℝ)
    have ga : G 0 0 = (a : ℝ) := by
      rw [GeneralLinearGroup.map_apply]
      change (Rat.castHom ℝ) (a : ℚ) = _; simp
    have gb : G 0 1 = (b : ℝ) := by
      rw [GeneralLinearGroup.map_apply]
      change (Rat.castHom ℝ) (b : ℚ) = _; simp
    have gc : G 1 0 = 0 := by
      rw [GeneralLinearGroup.map_apply]
      exact map_zero (Rat.castHom ℝ)
    have gd : G 1 1 = (d : ℝ) := by
      rw [GeneralLinearGroup.map_apply]
      change (Rat.castHom ℝ) (d : ℚ) = _; simp
    have hg : 0 < G.det.val := by
      rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, ga, gb, gc, gd]
      simp only [mul_zero, sub_zero]
      positivity
    have act (z : ℍ) : G • z = affineMap a b d z := by
      apply UpperHalfPlane.ext
      rw [coe_smul_of_det_pos hg]
      simp [num, denom, ga, gb, gc, gd, affineMap, ha, hd]
    let w := (↑|G.det.val| : ℂ) ^ (k - 1) * (d : ℂ) ^ (-k)
    have hw : w ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hg.ne')))
        (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne'))
    have e : (⇑F ∣[k] G) = w • (fun z => F (affineMap a b d z)) := by
      funext z
      rw [ModularForm.slash_apply, act, σ, ite_eq_left hg]
      simp [denom, gc, gd, w, mul_comm, mul_left_comm]
    have hs : c.IsZeroAt (⇑F ∣[k] G) k := rational F hc M
    rw [e] at hs
    simpa only [inv_smul_smul₀ hw] using scale hs w⁻¹
  · simpa [affineMap, h] using (show c.IsZeroAt (⇑F) k from F.zero_at_cusps' hc)

theorem hecke_zero {q : ℕ} [NeZero q] {f : ℍ → ℂ} (hf : IsHoloCuspForm q k f)
    (n : ℕ) (hc : IsCusp c ((CongruenceSubgroup.Gamma0 q : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ))) : c.IsZeroAt (heckeOp k q n f) k := by
  obtain ⟨F, rfl⟩ := hf
  unfold heckeOp
  refine scale (total _ _ fun a => total _ _ fun b => ?_) _
  exact scale (affine F hc a b (n / a)) _

#print axioms rational
#print axioms hecke_zero
end HolCusp47
end
