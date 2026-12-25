import EKLimit051

/-! # Euler integration by parts on the positive ray

The pairing is complex bilinear with measure written as `dx / x`. Only the test
has compact support. The other factor need not even be continuous at zero.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter Topology
namespace GoldbachBelowTwo.Hydra051.EKLimit
open FoldPairs

/-- The Euler derivative, with real differentiation and complex values. -/
def E (f : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * deriv f x

/-- The test-side differential operator. -/
def P (f : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ 2 * f x - E (E f) x

variable {f g : ℝ → ℂ}

theorem tsupport_E_subset (f : ℝ → ℂ) : tsupport (E f) ⊆ tsupport f :=
  (tsupport_mul_subset_right (f := Complex.ofReal) (g := deriv f)).trans tsupport_deriv_subset

theorem tsupport_P_subset (f : ℝ → ℂ) : tsupport (P f) ⊆ tsupport f :=
  (tsupport_sub (fun x : ℝ ↦ (x : ℂ) ^ 2 * f x) (E (E f))).trans
    (union_subset tsupport_mul_subset_right ((tsupport_E_subset _).trans (tsupport_E_subset f)))

private theorem test_deriv (hf : test f) : test (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp hf.1).2, hf.2.1.deriv, tsupport_deriv_subset.trans hf.2.2⟩

theorem test_E (hf : test f) : test (E f) := by
  have hx : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact ⟨hx.mul (test_deriv hf).1, (test_deriv hf).2.1.mul_left,
    (tsupport_E_subset f).trans hf.2.2⟩

theorem test_P (hf : test f) : test (P f) := by
  have hx : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact ⟨((hx.pow 2).mul hf.1).sub (test_E (test_E hf)).1,
    hf.2.1.mono' ((subset_tsupport _).trans (tsupport_P_subset f)),
    (tsupport_P_subset f).trans hf.2.2⟩

/-- No regularity of `g` off the open ray is needed: the product is locally zero there. -/
theorem integrableOn_test_mul (hf : test f) (hg : ContinuousOn g (Ioi 0)) :
    IntegrableOn (fun x ↦ f x * g x) (Ioi (0 : ℝ)) := by
  have hs : tsupport (fun x ↦ f x * g x) ⊆ Ioi 0 := tsupport_mul_subset_left.trans hf.2.2
  have hc := (hf.1.continuous.continuousOn.mul hg).continuous_of_tsupport_subset isOpen_Ioi hs
  exact (hc.integrable_of_hasCompactSupport hf.2.1.mul_right).integrableOn

theorem integrableOn_test_mul_div (hf : test f) (hg : ContinuousOn g (Ioi 0)) :
    IntegrableOn (fun x ↦ f x * g x / (x : ℂ)) (Ioi (0 : ℝ)) := by
  simp only [mul_div_assoc]
  exact integrableOn_test_mul hf (hg.div Complex.continuous_ofReal.continuousOn
    (fun _ hx ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt hx)))

theorem continuousOn_E (hg : ContDiffOn ℝ 1 g (Ioi 0)) : ContinuousOn (E g) (Ioi 0) :=
  Complex.continuous_ofReal.continuousOn.mul (hg.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)

theorem contDiffOn_E (hg : ContDiffOn ℝ 2 g (Ioi 0)) : ContDiffOn ℝ 1 (E g) (Ioi 0) := by
  have hx : ContDiff ℝ 1 (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact hx.contDiffOn.mul (hg.deriv_of_isOpen isOpen_Ioi (by norm_num))

theorem continuousOn_P (hg : ContDiffOn ℝ 2 g (Ioi 0)) : ContinuousOn (P g) (Ioi 0) :=
  ((Complex.continuous_ofReal.continuousOn.pow 2).mul hg.continuousOn).sub
    (continuousOn_E (contDiffOn_E hg))

/-- Both boundary terms vanish because it is the *product* that is locally zero. -/
private theorem integral_deriv_test_mul (hf : test f) (hg : ContDiffOn ℝ 1 g (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), deriv f x * g x) = - ∫ x in Ioi (0 : ℝ), f x * deriv g x := by
  have h0 : (0 : ℝ) ∉ tsupport (f * g) := fun h ↦
    (lt_irrefl (0 : ℝ)) (hf.2.2 (tsupport_mul_subset_left h))
  have hz : Tendsto (f * g) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    ((notMem_tsupport_iff_eventuallyEq.mp h0).filter_mono nhdsWithin_le_nhds).tendsto
  have hc : HasCompactSupport (f * g) := hf.2.1.mul_right
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hc
  have ht : Tendsto (f * g) atTop (𝓝 (0 : ℂ)) := (hc.filter_mono atTop_le_cocompact).tendsto
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (u := f) (v := g) (u' := deriv f) (v' := deriv g)
    (fun x _ ↦ ((contDiff_infty_iff_deriv.mp hf.1).1 x).hasDerivAt)
    (fun _ hx ↦ (hg.differentiableOn_one.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt)
    (integrableOn_test_mul hf (hg.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl))
    (integrableOn_test_mul (test_deriv hf) hg.continuousOn) hz ht
  rw [h, sub_zero, zero_sub, neg_neg]

/-- The Euler derivative is skew for the bilinear `dx/x` pairing. -/
theorem integral_E_mul (hf : test f) (hg : ContDiffOn ℝ 1 g (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), E f x * g x / (x : ℂ)) =
      - ∫ x in Ioi (0 : ℝ), f x * E g x / (x : ℂ) := by
  calc
    _ = ∫ x in Ioi (0 : ℝ), deriv f x * g x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
      unfold E
      field_simp
    _ = - ∫ x in Ioi (0 : ℝ), f x * deriv g x := integral_deriv_test_mul hf hg
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
      unfold E
      field_simp

/-- Two integrations by parts; no hypothesis on either endpoint of `g`. -/
theorem integral_E_E_mul (hf : test f) (hg : ContDiffOn ℝ 2 g (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), E (E f) x * g x / (x : ℂ)) =
      ∫ x in Ioi (0 : ℝ), f x * E (E g) x / (x : ℂ) := by
  rw [integral_E_mul (test_E hf) (hg.of_le (by norm_num)),
    integral_E_mul hf (contDiffOn_E hg), neg_neg]

/-- Formal symmetry on tests, with the second argument only C² on `(0,∞)`. -/
theorem integral_P_mul (hf : test f) (hg : ContDiffOn ℝ 2 g (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), P f x * g x / (x : ℂ)) =
      ∫ x in Ioi (0 : ℝ), f x * P g x / (x : ℂ) := by
  have ha : IntegrableOn (fun x : ℝ ↦ f x * ((x : ℂ) ^ 2 * g x) / (x : ℂ)) (Ioi 0) :=
    integrableOn_test_mul_div hf ((Complex.continuous_ofReal.continuousOn.pow 2).mul hg.continuousOn)
  have hb := integrableOn_test_mul_div (test_E (test_E hf)) hg.continuousOn
  have hc := integrableOn_test_mul_div hf (continuousOn_E (contDiffOn_E hg))
  have he (x : ℝ) : (x : ℂ) ^ 2 * f x * g x = f x * ((x : ℂ) ^ 2 * g x) := by ring
  simp only [P, sub_mul, mul_sub, sub_div, he]
  rw [integral_sub ha hb, integral_sub ha hc, integral_E_E_mul hf hg]

/-- Kernel-first orientation, as in `FoldPairs.negK`. -/
theorem integral_mul_P (hf : test f) (hg : ContDiffOn ℝ 2 g (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), g x * P f x / (x : ℂ)) =
      ∫ x in Ioi (0 : ℝ), P g x * f x / (x : ℂ) := by
  simpa only [mul_comm (g _) (P f _), mul_comm (P g _) (f _)] using
    (integral_P_mul hf hg)

/-- A pointwise eigen-equation on the open ray suffices; the kernel is arbitrary. -/
theorem integral_mul_P_of_eigen {c : ℂ} (hf : test f) (hg : ContDiffOn ℝ 2 g (Ioi 0))
    (he : ∀ x ∈ Ioi (0 : ℝ), P g x = c * g x) :
    (∫ x in Ioi (0 : ℝ), g x * P f x / (x : ℂ)) =
      c * ∫ x in Ioi (0 : ℝ), g x * f x / (x : ℂ) := by
  rw [integral_mul_P hf hg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [he x hx, mul_assoc, mul_div_assoc]

#print axioms test_P
#print axioms integrableOn_test_mul_div
#print axioms continuousOn_P
#print axioms integral_E_mul
#print axioms integral_P_mul
#print axioms integral_mul_P
#print axioms integral_mul_P_of_eigen

end GoldbachBelowTwo.Hydra051.EKLimit
