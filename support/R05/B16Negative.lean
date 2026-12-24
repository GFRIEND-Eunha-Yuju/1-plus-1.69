import Page151

/-!
# T17, Theorem 2.3, p. 151, negative sign, weight zero

The Mellin exponent used for absolute convergence depends on the order. No restriction
on the spectral parameter and no uniform bound in that parameter are needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped ContDiff
open MeasureTheory Filter Set
open GoldbachBelowTwo.V7Port.Spectral Z216.Fold.Print.T17

namespace GoldbachBelowTwo.Hydra051.Independent.B16

/-- For every complex order, remove a positive integer Mellin weight on the compact
support. Only continuity of the test on its topological support is needed. -/
theorem integrableOn_besselK_test {f : ℝ → ℂ} (hc : ContinuousOn f (tsupport f))
    (hk : HasCompactSupport f) (hp : tsupport f ⊆ Ioi 0) (ν : ℂ) :
    IntegrableOn (fun x : ℝ ↦ besselK ν x * f x / (x : ℂ)) (Ioi 0) := by
  obtain ⟨n, hn⟩ := exists_nat_gt |ν.re|
  have hs : |ν.re| < ((n : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    exact hn.trans (lt_add_one _)
  have hm := (FoldPairs.RaySum.hasMellin_besselK hs).1
  unfold MellinConvergent at hm
  simp only [add_sub_cancel_right, Complex.cpow_natCast, smul_eq_mul] at hm
  let w : ℝ → ℂ := fun x ↦ f x / ((x : ℂ) ^ n * (x : ℂ))
  have hw : ContinuousOn w (tsupport f) := by
    apply hc.div ((Complex.continuous_ofReal.pow n).mul Complex.continuous_ofReal).continuousOn
    intro x hx
    have hx' := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < x from hp hx))
    exact mul_ne_zero (pow_ne_zero n hx') hx'
  have hK : IsCompact (tsupport f) := hk
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw
  have hmeas := hK.isClosed.measurableSet
  have hi : IntegrableOn (fun x : ℝ ↦ w x * ((x : ℂ) ^ n * besselK ν x)) (tsupport f) := by
    refine (hm.mono_set hp).integrable.bdd_mul (c := C) (hw.aestronglyMeasurable hmeas) ?_
    filter_upwards [ae_restrict_mem hmeas] with x hx using hC x hx
  have hsup : Function.support (fun x : ℝ ↦ besselK ν x * f x / (x : ℂ)) ⊆ tsupport f := by
    intro x hx
    apply subset_tsupport f
    intro he
    exact hx (by simp [he])
  apply Integrable.integrableOn
  apply (integrableOn_iff_integrable_of_support_subset hsup).mp
  refine hi.congr_fun ?_ hmeas
  intro x hx
  have hx' := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < x from hp hx))
  dsimp only [w]
  field_simp

/-- Absolute convergence of the actual negative T17 integrand, including at t = 0. -/
theorem transform_true_integrable {f : ℝ → ℂ} (hf : FoldPairs.test f) (t : ℂ) :
    IntegrableOn (fun x : ℝ ↦ besselK (2 * Complex.I * t) x * f x / (x : ℂ)) (Ioi 0) :=
  integrableOn_besselK_test hf.1.continuous.continuousOn hf.2.1 hf.2.2 _

/-- Additivity at a fixed arbitrary complex spectral parameter. -/
theorem transform_true_add {f g : ℝ → ℂ} (hf : FoldPairs.test f) (hg : FoldPairs.test g)
    (t : ℂ) :
    transform true (f + g) 0 t = transform true f 0 t + transform true g 0 t := by
  simp only [transform, ite_true, Pi.add_apply, mul_add, add_div]
  rw [integral_add (transform_true_integrable hf t) (transform_true_integrable hg t), mul_add]

/-- Pull a complex scalar through the integral. The identity even holds off the test space. -/
theorem transform_true_smul (c : ℂ) (f : ℝ → ℂ) (t : ℂ) :
    transform true (c • f) 0 t = c • transform true f 0 t := by
  simp only [transform, ite_true, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (besselK _ _) c, mul_div_assoc c]
  rw [integral_const_mul, mul_left_comm]

/-- The allowed tests are closed under addition. -/
theorem test_add {f g : ℝ → ℂ} (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    FoldPairs.test (f + g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩

/-- Includes the zero scalar. -/
theorem test_smul {f : ℝ → ℂ} (hf : FoldPairs.test f) (c : ℂ) : FoldPairs.test (c • f) :=
  ⟨hf.1.const_smul c, hf.2.1.mono' ((subset_tsupport _).trans
    (tsupport_smul_subset_right (fun _ ↦ c) f)),
    (tsupport_smul_subset_right (fun _ ↦ c) f).trans hf.2.2⟩

/-- Integrability and evaluation of any complex linear combination in the same test class. -/
theorem transform_true_linear {f g : ℝ → ℂ} (hf : FoldPairs.test f) (hg : FoldPairs.test g)
    (a b t : ℂ) :
    FoldPairs.test (a • f + b • g) ∧
    IntegrableOn (fun x : ℝ ↦ besselK (2 * Complex.I * t) x * (a • f + b • g) x / (x : ℂ))
      (Ioi 0) ∧
    transform true (a • f + b • g) 0 t =
      a • transform true f 0 t + b • transform true g 0 t := by
  have ha := test_smul hf a
  have hb := test_smul hg b
  have h := test_add ha hb
  refine ⟨h, transform_true_integrable h t, ?_⟩
  rw [transform_true_add ha hb, transform_true_smul, transform_true_smul]

#print axioms integrableOn_besselK_test
#print axioms test_add
#print axioms test_smul
#print axioms transform_true_integrable
#print axioms transform_true_add
#print axioms transform_true_smul
#print axioms transform_true_linear

end GoldbachBelowTwo.Hydra051.Independent.B16
