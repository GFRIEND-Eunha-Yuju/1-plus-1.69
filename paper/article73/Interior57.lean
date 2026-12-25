import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod

/-! The open and closed modular domains agree for the invariant area on ℍ. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
open MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane

namespace GoldbachBelowTwo.Hydra051.Interior57

/-- Hyperbolic area is absolutely continuous in real and imaginary coordinates. -/
private lemma ae_xy {P : ℝ × ℝ → Prop} (h : ∀ᵐ p : ℝ × ℝ, P p) :
    ∀ᵐ w : ℍ, P (w.re, w.im) := by
  have hz : ∀ᵐ z : ℂ, P (z.re, z.im) :=
    Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h
  have hc : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
  rw [UpperHalfPlane.volume_def]
  have hxy : ∀ᵐ w ∂volume.comap UpperHalfPlane.coe, P (w.re, w.im) :=
    hc.quasiMeasurePreserving.ae (ae_restrict_of_ae hz)
  exact hxy.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private lemma off_arc : ∀ᵐ p : ℝ × ℝ, p.2 ≠ Real.sqrt (1 - p.1 ^ 2) := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.2 ≠ Real.sqrt (1 - p.1 ^ 2))
    (isOpen_ne_fun continuous_snd (by fun_prop)).measurableSet).mpr
  exact Filter.Eventually.of_forall fun x => volume.ae_ne (Real.sqrt (1 - x ^ 2))

private lemma off_vertical (a : ℝ) : ∀ᵐ p : ℝ × ℝ, p.1 ≠ a := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ a)
    (isOpen_ne_fun continuous_fst continuous_const).measurableSet).mpr
  filter_upwards [volume.ae_ne a] with x hx
  exact Filter.Eventually.of_forall fun _ => hx

/-- Removing the circular arc and both vertical sides costs no hyperbolic area. -/
theorem fd_ae : ModularGroup.fd =ᵐ[(volume : Measure ℍ)] ModularGroup.fdo := by
  filter_upwards [ae_xy off_arc, ae_xy (off_vertical (-(1 / 2))), ae_xy (off_vertical (1 / 2))]
    with w harc hleft hright
  constructor
  · intro hw
    have he : 1 ≤ w.re * w.re + w.im * w.im := hw.1
    have hy : Real.sqrt (1 - w.re ^ 2) ≤ w.im :=
      (Real.sqrt_le_left w.im_pos.le).mpr (by nlinarith)
    have hs := (Real.sqrt_lt' w.im_pos).mp (lt_of_le_of_ne hy (Ne.symm harc))
    refine ⟨?_, abs_lt.mpr ⟨lt_of_le_of_ne (abs_le.mp hw.2).1 (Ne.symm hleft),
      lt_of_le_of_ne (abs_le.mp hw.2).2 hright⟩⟩
    change 1 < w.re * w.re + w.im * w.im
    nlinarith
  · exact fun hw => ModularGroup.fdo_subset_fd hw

#print axioms fd_ae

end GoldbachBelowTwo.Hydra051.Interior57
