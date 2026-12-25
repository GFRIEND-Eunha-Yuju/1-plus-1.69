import JournalTile207
import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod

/-! `Unit216.overTile` is exactly a pullback integral for the invariant
measure on the closed modular domain. No covolume or index normalization. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory UpperHalfPlane Weight216 GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal
open scoped UpperHalfPlane MatrixGroups ComplexConjugate NNReal
namespace GoldbachBelowTwo.Hydra051.TileVolume57

private def band : Set ℝ := Set.Icc (-(1/2 : ℝ)) (1/2)
private def strip : Set (ℝ × ℝ) := band ×ˢ Set.univ
private def above : Set (ℝ × ℝ) := {p | Real.sqrt (1-p.1^2) < p.2}
private def xy (w : ℍ) : ℝ × ℝ := (w.re,w.im)
private def weighted (F : ℍ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if h : 0 < p.2 then F (hpt p.1 p.2 h) / (p.2 : ℂ)^2 else 0

private lemma above_meas : MeasurableSet above :=
  measurableSet_lt (by fun_prop) measurable_snd

/-- The circular edge is null: every vertical section is a singleton. -/
private lemma off_arc : ∀ᵐ p : ℝ × ℝ, p.2 ≠ Real.sqrt (1-p.1^2) := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.2 ≠ Real.sqrt (1-p.1^2))
    (isOpen_ne_fun continuous_snd (by fun_prop)).measurableSet).mpr
  exact Filter.Eventually.of_forall fun x => volume.ae_ne (Real.sqrt (1-x^2))

private lemma region : (xy '' ModularGroup.fd) =ᵐ[volume] (above ∩ strip) := by
  filter_upwards [off_arc] with p hp
  constructor
  · rintro ⟨w,hw,rfl⟩
    have he : 1 ≤ w.re * w.re + w.im * w.im := hw.1
    have hy : Real.sqrt (1-w.re^2) ≤ w.im := (Real.sqrt_le_left w.im_pos.le).mpr (by nlinarith)
    exact ⟨lt_of_le_of_ne hy (Ne.symm hp),abs_le.mp hw.2,Set.mem_univ _⟩
  · rintro ⟨hy,hx,-⟩
    change Real.sqrt (1-p.1^2) < p.2 at hy
    have hp' := (Real.sqrt_nonneg _).trans_lt hy
    have hs := (Real.sqrt_lt' hp').mp hy
    have he : xy (hpt p.1 p.2 hp') = p := by simp [xy,hpt]
    refine ⟨hpt p.1 p.2 hp',?_,he⟩
    have hfd : 1 ≤ p.1*p.1 + p.2*p.2 ∧ |p.1| ≤ 1/2 := ⟨by nlinarith,abs_le.mpr hx⟩
    rw [← he] at hfd
    exact hfd

/-- First remove the density, then use the embedding in ℂ and the
Lebesgue-measure-preserving real and imaginary coordinates. -/
private lemma coordinates (F : ℍ → ℂ) :
    (∫ w in ModularGroup.fd, F w) = ∫ p in xy '' ModularGroup.fd, weighted F p := by
  have hm : Measurable (fun w : ℍ => (1 / NNReal.mk w.im w.im_pos.le : ℝ≥0)^2) := by
    apply Continuous.measurable
    refine .pow (.div₀ continuous_const ?_ ?_) _
    · exact continuous_im.subtype_mk _
    · exact fun w => NNReal.ne_iff.mp w.im_ne_zero
  have hc : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
  have hmap (G : ℂ → ℂ) : (∫ z in UpperHalfPlane.coe '' ModularGroup.fd, G z) =
      ∫ w in ModularGroup.fd, G w ∂volume.comap UpperHalfPlane.coe := by
    have h := hc.setIntegral_image_emb measurableEmbedding_coe G ModularGroup.fd
    rw [Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at h
    exact h
  have hi : xy '' ModularGroup.fd = Complex.measurableEquivRealProd ''
      (UpperHalfPlane.coe '' ModularGroup.fd) := by rw [Set.image_image]; rfl
  rw [UpperHalfPlane.volume_def, setIntegral_withDensity_eq_setIntegral_smul hm _
    ModularGroup.isClosed_fd.measurableSet, hi,
    Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
      Complex.measurableEquivRealProd.measurableEmbedding, hmap]
  apply integral_congr_ae
  filter_upwards with w
  have hw : hpt w.re w.im w.im_pos = w := UpperHalfPlane.ext (UpperHalfPlane.re_add_im w)
  simp [weighted, w.im_pos, hw, NNReal.smul_def, Complex.real_smul, div_eq_mul_inv, mul_comm]

private lemma cut_integrable (g : SL(2,ℤ)) {u v : ℍ → ℂ} (hu : Nice u) (hv : Nice v) :
    IntegrableOn (Function.uncurry (cut g u v)) strip volume := by
  obtain ⟨B,hB⟩ := hu.bounded
  obtain ⟨D,hD⟩ := hv.bounded
  have hx : IntegrableOn (fun _ : ℝ => (1 : ℝ)) band volume :=
    integrableOn_const (by simp [band])
  have hy : IntegrableOn (fun p : ℝ × ℝ => envelope (B*D) p.2) strip volume := by
    rw [IntegrableOn,strip,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
    simpa only [one_mul] using Integrable.mul_prod hx (envelope_int (B*D))
  refine hy.integrable.mono' (cut_meas g hu hv).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet strip from
    measurableSet_Icc.prod MeasurableSet.univ)] with p hp
  exact cut_bound g hB hD hp.1 p.2

/-- Both slots use the same translate. The equality also preserves complex phases. -/
theorem overTile_eq_fd (g : SL(2,ℤ)) {u v : ℍ → ℂ} (hu : Nice u) (hv : Nice v) :
    overTile g u v = ∫ w in ModularGroup.fd, u (g • w) * conj (v (g • w)) := by
  have hi := cut_integrable g hu hv
  have hc : above.indicator (weighted (fun w => u (g • w) * conj (v (g • w)))) =
      Function.uncurry (cut g u v) := by
    funext p
    by_cases h : Real.sqrt (1-p.1^2) < p.2
    · rw [Set.indicator_of_mem (show p ∈ above from h)]
      simp only [weighted,dite_eq_left ((Real.sqrt_nonneg _).trans_lt h), Function.uncurry,
        cut,dite_eq_left h]
    · rw [Set.indicator_of_notMem (show p ∉ above from h)]
      simp only [Function.uncurry,cut,dite_eq_right h]
  rw [coordinates, setIntegral_congr_set region, ← Measure.restrict_restrict above_meas,
    ← integral_indicator above_meas, hc]
  rw [strip, Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, tile_eq, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc]
  simp only [band, setIntegral_univ, Function.uncurry]

theorem overTile_re_fd (g : SL(2,ℤ)) {u : ℍ → ℂ} (hu : Nice u) :
    (overTile g u u).re = ∫ w in ModularGroup.fd, ‖u (g • w)‖^2 := by
  rw [overTile_eq_fd g hu hu]
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_re]

#print axioms overTile_eq_fd
#print axioms overTile_re_fd
end GoldbachBelowTwo.Hydra051.TileVolume57
