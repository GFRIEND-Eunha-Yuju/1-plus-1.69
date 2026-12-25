import StripMatrix57
import HighStrip57
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! R57. The actual right chart of the half-open high strip is a measurable
partial transversal for Γ₀(q). These are the `hS` and `hsep` inputs of
`StripCover57.strip_le_sum`; neither a fundamental domain nor an integral is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open MeasureTheory Set GoldbachBelowTwo.V7Port.Spectral
open scoped UpperHalfPlane MatrixGroups

namespace GoldbachBelowTwo.Hydra051.StripSep57

/-- Image in the original upper half-plane, not in the chart coordinates. -/
abbrev S (q : ℕ) (U : ℝ) : Set ℍ :=
  (fun w : ℍ ↦ sigmaCusp q 1 • w) ''
    {w : ℍ | w.re ∈ Ioc (0 : ℝ) 1 ∧ w.im ∈ Ioc (1 / (q : ℝ)) U}

/-- The image is measurable even when the height interval is empty. -/
theorem measurable_strip (q : ℕ) (U : ℝ) : MeasurableSet (S q U) := by
  have he : MeasurableEmbedding (fun w : ℍ ↦ sigmaCusp q 1 • w) :=
    measurableEmbedding_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ (sigmaCusp q 1))
  apply he.measurableSet_image'
  exact (measurableSet_Ioc.preimage UpperHalfPlane.continuous_re.measurable).inter
    (measurableSet_Ioc.preimage UpperHalfPlane.continuous_im.measurable)

/-- An orbit meets the image in at most one point. No claim of trivial stabilizer. -/
theorem strip_sep {q : ℕ} (hq : 0 < q) (U : ℝ) :
    ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ w ∈ S q U, γ • w ∈ S q U → γ • w = w := by
  rintro γ hγ _ ⟨w, hw, rfl⟩ ⟨v, hv, hvw⟩
  let J := sigmaCusp q 1
  let M := J⁻¹ * (γ : SL2R) * J
  change J • v = γ • (J • w) at hvw
  change γ • (J • w) = J • w
  have hm : M • w = v := by
    unfold M
    rw [mul_smul, mul_smul, StripMatrix57.cast_smul, ← hvw, inv_smul_smul]
  rcases StripMatrix57.strip_matrix_at hγ w with hc | ht
  · have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlow := HighStrip57.im_smul_lt (M := M) (w := w) hq' hc hw.2.1
    rw [hm] at hlow
    exact (not_lt_of_ge hv.2.1.le hlow).elim
  · have he : M • w = w := HighStrip57.smul_eq_of_translation (M := M) (w := w)
      ht hw.1 (by rw [hm]; exact hv.1)
    rw [← hvw, ← hm, he]

/-- Supply both arguments of `StripCover57.strip_le_sum` in binder order. -/
theorem strip_data {q : ℕ} (hq : 0 < q) (U : ℝ) :
    MeasurableSet (S q U) ∧
      ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ w ∈ S q U, γ • w ∈ S q U → γ • w = w :=
  ⟨measurable_strip q U, strip_sep hq U⟩

#check strip_data
#print axioms measurable_strip
#print axioms strip_sep
#print axioms strip_data

end GoldbachBelowTwo.Hydra051.StripSep57
