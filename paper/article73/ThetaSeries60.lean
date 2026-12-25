import ThetaPower60
import ThetaGrid60
import ThetaFill60
import ThetaSquare60
import ThetaDouble60
/-! The Mellin transform has just the nonzero modes. The dual limit at infinity,
by contrast, requires the full lattice including the possible zero vector. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2900000
noncomputable section
open scoped Classical UpperHalfPlane
open Real Filter Asymptotics Review208 GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.ThetaBase60
open SeedMeasure60 PairGcd60
variable {q : ℕ} [NeZero q]

theorem mellin_Z (r : Res q) (z : ℍ) (s : HalfPlane) :
    mellin (fun t ↦ (theta r z t : ℂ) - (const0 r : ℂ)) s.1 =
      (π : ℂ) ^ (-s.1) * Complex.Gamma s.1 * Z r z s := by
  have h := HeatMellin60.heat_mellin (lam_pos r z) s.2 (lam_sum r z s.1.re s.2)
  have e : (∑' v : Rows r, (lam r z v : ℂ) ^ (-s.1)) = Z r z s :=
    tsum_congr fun v ↦ lam_pow r z v s.1
  rw [e, div_eq_mul_inv, mul_comm (Complex.Gamma _), ← Complex.cpow_neg] at h
  simpa only [mellin, theta, Complex.ofReal_add, add_sub_cancel_right, modes,
    smul_eq_mul] using h

lemma coeff_pos (q : ℕ) [NeZero q] {y : ℝ} (hy : 0 < y) : 0 < AA q y ∧ 0 < BB q y := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  exact ⟨mul_pos (pow_pos hq 2) hy, div_pos (pow_pos hq 2) hy⟩

theorem lattice_sum (r : Res q) (z : ℍ) {t : ℝ} (ht : 0 < t) :
    theta r z (1/t) = ThetaSmall60.theta (AA q z.im) (BB q z.im) (aa r)
      (fun n ↦ (bb r z.re n : UnitAddCircle)) t := by
  have hp := one_div_pos.mpr ht
  have hs := HeatMellin60.summable_heat (lam_pos r z) (by norm_num : (0:ℝ) < 2)
    (lam_sum r z 2 (by norm_num)) hp
  have h := (gridEquiv r).hasSum_iff.mpr (fill r z hp hs)
  apply ThetaSmall60.double ht (coeff_pos q z.im_pos).2
  refine h.congr_fun fun v ↦ ?_
  change _ = Real.exp (-π*(1/t)*form z (grid r v))
  rw [grid, square]

theorem rapid_dual (r : Res q) {X : Type} (z : X → ℍ) (y : ℝ) (hy : 0 < y)
    (he : ∀ x, (z x).im = y) :
    JointHeat60.UniformRapid (fun x t ↦ (dual r (z x) t:ℂ) - (res q:ℂ)) := by
  obtain ⟨ha, hb⟩ := coeff_pos q hy
  obtain ⟨D, hD, h⟩ := ThetaSmall60.theta_rpow_uniform ha hb
  intro a
  refine ⟨D, hD, ?_⟩
  filter_upwards [h a, eventually_gt_atTop (0:ℝ)] with t ht hpos x
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, dual, lattice_sum r _ hpos,
    he x, ← rootAB q hy]
  exact ht _ _

#print axioms mellin_Z
#print axioms lattice_sum
#print axioms rapid_dual
end GoldbachBelowTwo.Hydra051.ThetaBase60
