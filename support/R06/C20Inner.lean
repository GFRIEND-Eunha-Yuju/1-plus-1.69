import C20Finite
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
open scoped UpperHalfPlane MatrixGroups Classical Topology ComplexConjugate
open MeasureTheory Filter Set UpperHalfPlane
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace GoldbachBelowTwo.Hydra051.Independent.R6.C20

/-- Hyperbolic area is strictly positive on nonempty open sets. -/
theorem volumeOpen : (volume : Measure ℍ).IsOpenPosMeasure := by
  let μ := (volume : Measure ℂ).comap UpperHalfPlane.coe
  let : μ.IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap volume isOpenEmbedding_coe
  have ha : μ ≪ (volume : Measure ℍ) := by
    rw [UpperHalfPlane.volume_def]
    apply withDensity_absolutelyContinuous'
    · apply Measurable.aemeasurable
      fun_prop
    · filter_upwards with z
      simp
      exact NNReal.ne_iff.mp (inv_ne_zero z.im_ne_zero)
  exact ⟨fun s h hs hz ↦ h.measure_ne_zero μ hs (ha hz)⟩

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} {μ : Measure ℍ} [IsFiniteMeasure μ]

theorem mixedInt (μ : Measure ℍ) [IsFiniteMeasure μ] (f g : CuspForm Γ k) :
    Integrable (petersson k f g) μ := by
  obtain ⟨B,hB⟩ := CuspFormClass.petersson_bounded_left k Γ f g
  exact (integrable_const B).mono'
    (petersson_continuous _ (ModularFormClass.continuous f)
      (ModularFormClass.continuous g)).aestronglyMeasurable (Eventually.of_forall hB)

omit [Γ.IsArithmetic] in
private lemma diag (f : CuspForm Γ k) (z : ℍ) :
    (petersson k f f z).re = ‖f z‖ ^ 2 * z.im ^ k := by
  rw [petersson, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_zpow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

omit [Γ.IsArithmetic] in
private lemma diag_nn (f : CuspForm Γ k) :
    0 ≤ fun z : ℍ ↦ (petersson k f f z).re := by
  intro z
  change 0 ≤ (petersson k f f z).re
  rw [diag]
  exact mul_nonneg (sq_nonneg _) (zpow_nonneg z.im_pos.le _)

private theorem definite {s : Set ℍ} (ho : IsOpen s) (hn : s.Nonempty)
    (hμ : volume.restrict s ≤ μ) (f : CuspForm Γ k) (h : ∫ z, petersson k f f z ∂μ = 0) :
    f = 0 := by
  let : (volume : Measure ℍ).IsOpenPosMeasure := volumeOpen
  have hi := mixedInt μ f f
  have hr : ∫ z, (petersson k f f z).re ∂μ = 0 := by
    exact (integral_re hi).trans (by rw [h, map_zero])
  have he := (integral_eq_zero_iff_of_nonneg (diag_nn f) hi.re).mp hr
  have hf : (f : ℍ → ℂ) =ᵐ[volume.restrict s] 0 := by
    filter_upwards [ae_mono hμ he] with z hz
    change (petersson k f f z).re = 0 at hz
    rw [diag] at hz
    have hp := zpow_pos z.im_pos k
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (mul_eq_zero.mp hz |>.resolve_right hp.ne'))
  have heq := Measure.eqOn_of_ae_eq hf (ModularFormClass.continuous f).continuousOn
    continuous_zero.continuousOn (by rw [ho.interior_eq]; exact subset_closure)
  obtain ⟨z,hz⟩ := hn
  apply DFunLike.coe_injective
  apply UpperHalfPlane.eq_zero_of_frequently (CuspFormClass.holo f) (τ := z)
  exact (Eventually.mono (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz))
    (fun _ hx ↦ heq hx)).frequently

variable [Γ.HasDetOne]

/-- The actual, unscaled integral equips the bundled space with a positive inner product. -/
@[instance_reducible] def peterssonCore (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne]
    (k : ℤ) {s : Set ℍ} (ho : IsOpen s) (hn : s.Nonempty) (hμ : volume.restrict s ≤ μ) :
    InnerProductSpace.Core ℂ (CuspForm Γ k) where
  inner f g := ∫ z, petersson k f g z ∂μ
  conj_inner_symm f g := by
    change conj (∫ z, petersson k g f z ∂μ) = _
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ (petersson_symm k g f z).symm)
  re_inner_nonneg f := by
    rw [← integral_re (mixedInt μ f f)]
    exact integral_nonneg (diag_nn f)
  add_left f g h := by
    rw [← integral_add (mixedInt μ f h) (mixedInt μ g h)]
    apply integral_congr_ae
    filter_upwards with z
    simp [petersson, add_mul]
  smul_left f g a := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp [petersson, mul_assoc]
  definite := definite ho hn hμ

/-- Forget the bundle linearly, so that span is a span of functions, not a.e. classes. -/
def asFun (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k : ℤ) :
    CuspForm Γ k →ₗ[ℂ] (ℍ → ℂ) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem orthobasis (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne]
    (k : ℤ) {s : Set ℍ} (ho : IsOpen s) (hn : s.Nonempty) (hμ : volume.restrict s ≤ μ) :
    ∃ b : Fin (Module.finrank ℂ (CuspForm Γ k)) → CuspForm Γ k,
      (∀ u : CuspForm Γ k, (u : ℍ → ℂ) ∈ Submodule.span ℂ (range (asFun Γ k ∘ b))) ∧
      ∀ i j, (∫ z, petersson k (b i) (b j) z ∂μ) = if i = j then 1 else 0 := by
  let core := peterssonCore Γ k ho hn hμ
  let : InnerProductSpace.Core ℂ (CuspForm Γ k) := core
  let : NormedAddCommGroup (CuspForm Γ k) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ (CuspForm Γ k) := InnerProductSpace.ofCore inferInstance
  let : FiniteDimensional ℂ (CuspForm Γ k) := cuspFinite Γ k
  let B := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℂ)
    (Fintype.card_fin _).symm (Module.finBasis ℂ (CuspForm Γ k))
  refine ⟨B, ?_, fun i j ↦ B.inner_eq_ite i j⟩
  intro u
  rw [Set.range_comp, ← Submodule.map_span]
  refine ⟨u, ?_, rfl⟩
  rw [← B.coe_toBasis, B.toBasis.span_eq]
  exact Submodule.mem_top

#print axioms orthobasis
end GoldbachBelowTwo.Hydra051.Independent.R6.C20
