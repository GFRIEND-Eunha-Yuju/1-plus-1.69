import ThetaBase60

/-! Joint continuity and the weight-one identity for the reciprocal theta kernel. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
open scoped UpperHalfPlane
namespace GoldbachBelowTwo.Hydra051.ThetaBase60
open SeedMeasure60
variable {q : ℕ}

/-- Reciprocal pullback stays in the positive half-line; no separate regularity of `z` is needed. -/
theorem dual_cont (r : Res q) {X : Type} [TopologicalSpace X] (z : X → ℍ)
    (hc : ContinuousOn (fun p : X × ℝ ↦ theta r (z p.1) p.2) (Set.univ ×ˢ Set.Ioi 0)) :
    ContinuousOn (fun p : X × ℝ ↦ dual r (z p.1) p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  let U : Set (X × ℝ) := Set.univ ×ˢ Set.Ioi 0
  have hpos : ∀ p ∈ U, 0 < p.2 := fun _ hp ↦ hp.2
  have hne : ∀ p ∈ U, p.2 ≠ 0 := fun p hp ↦ (hpos p hp).ne'
  have hi : ContinuousOn (fun p : X × ℝ ↦ (p.1, 1 / p.2)) U :=
    continuous_fst.continuousOn.prodMk (continuousOn_const.div continuous_snd.continuousOn hne)
  have hm : Set.MapsTo (fun p : X × ℝ ↦ (p.1, 1 / p.2)) U U :=
    fun p hp ↦ ⟨hp.1, one_div_pos.mpr (hpos p hp)⟩
  exact (hc.comp hi hm).div continuous_snd.continuousOn hne

/-- The functional equation in the nested scalar-action form of a weight-one Mellin pair. -/
theorem dual_eq (r : Res q) (z : ℍ) {t : ℝ} (ht : 0 < t) :
    (theta r z (1 / t) : ℂ) = (t ^ (1 : ℝ) : ℝ) • ((1 : ℂ) • (dual r z t : ℂ)) := by
  rw [Real.rpow_one, one_smul, Complex.real_smul, ← Complex.ofReal_mul, dual,
    mul_comm t, div_mul_cancel₀ _ ht.ne']

#check dual_cont
#check dual_eq
#print axioms dual_cont
#print axioms dual_eq

end GoldbachBelowTwo.Hydra051.ThetaBase60
