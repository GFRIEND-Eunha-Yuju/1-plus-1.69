import EKMixed051
import EKLaplace051
import EKMap051
/-! From the integrated EK sine identities to the folded continuous spectrum.
    The discrete parameters can have arbitrary multiplicity, either sign,
    and may be real, purely imaginary in the complementary strip, or zero. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKUnique
open MeasureTheory Filter Topology Set EKLaplace

/-- A point of the spectral cross; the imaginary endpoints can even be included
    once the given weighted mass is integrable. -/
def onCross (t : ℂ) : Prop := 2 * |t.im| ≤ 1 ∧ (t^2).im = 0

def coord (t : ℂ) : ℝ := 1 / (2 + 4 * (t^2).re)

theorem coord_measurable : Measurable coord := by unfold coord; fun_prop

theorem coord_real (t : ℝ) : coord t = EKMap.x t := by
  simp [coord, EKMap.x, ← Complex.ofReal_pow]

theorem real_cross (t : ℝ) : onCross t := by simp [onCross, ← Complex.ofReal_pow]

theorem coord_bounds {t : ℂ} (ht : onCross t) : coord t ∈ Ioc (0:ℝ) 1 := by
  have h : 1 ≤ 2 + 4 * (t^2).re := by
    rw [sq, Complex.mul_re]
    nlinarith [ht.1, sq_abs t.im, abs_nonneg t.im, sq_nonneg t.re]
  have hp := zero_lt_one.trans_le h
  exact ⟨one_div_pos.mpr hp,(div_le_iff₀ hp).mpr (by simpa using h)⟩

private theorem rescale {t : ℂ} {p u : ℝ} (ht : onCross t) (hp : p^2 = 2 + u) (a : ℂ) :
    (1 / (1 + u * coord t)) • (coord t • a) = ((p:ℂ)^2 + 4 * t^2)⁻¹ * a := by
  have ht2 : ((t^2).re : ℂ) = t^2 := by
    apply Complex.ext <;> simp [ht.2]
  have hn : 2 + 4 * (t^2).re ≠ 0 := by
    intro h
    have hh := (coord_bounds ht).1
    simp [coord,h] at hh
  have e : 1 / (1 + u * coord t) * coord t = 1 / (p^2 + 4 * (t^2).re) := by
    rw [hp, coord, one_div_mul_one_div, add_mul, mul_assoc, one_div_mul_cancel hn, mul_one, one_mul]
    ring
  rw [smul_smul,e,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_pow,ht2,Complex.ofReal_ofNat,Complex.ofReal_one,one_div]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} {τ : α → ℂ}

private theorem weighted (hf : Integrable f μ) (hτ : Measurable τ)
    (hE : ∀ᵐ y ∂μ, onCross (τ y)) : Integrable (fun y => coord (τ y) • f y) μ := by
  refine hf.norm.mono' ((coord_measurable.comp hτ).aestronglyMeasurable.smul
    hf.aestronglyMeasurable) ?_
  filter_upwards [hE] with y hy
  obtain ⟨h1,h2⟩ := coord_bounds hy
  rw [norm_smul,Real.norm_of_nonneg h1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) h2

/-- No analytic continuation in p. Only real p > √2 is used. -/
theorem compact_tests (hf : Integrable f μ) (hτ : Measurable τ)
    (hE : ∀ᵐ y ∂μ, onCross (τ y))
    (he : ∀ b : ℝ, 0 < b → (∫ y, S (τ y) b * f y ∂μ) = 0) {u : ℝ} (hu : 0 < u) :
    (∫ y, (1 / (1 + u * coord (τ y))) • (coord (τ y) • f y) ∂μ) = 0 := by
  let p := Real.sqrt (2 + u)
  have hp : p ^ 2 = 2 + u := Real.sq_sqrt (by linarith)
  have hp' : 1 < p := by nlinarith [Real.sqrt_nonneg (2+u)]
  refine Eq.trans ?_ (resolvent_zero hf hτ (hE.mono fun _ h => h.1) he hp')
  refine integral_congr_ae ?_
  filter_upwards [hE] with y hy using rescale hy hp _

/-- EK.3, with a countable set of potentially embedded spectral atoms and an
    arbitrary integrable density on the positive half-axis. This conclusion is
    not an identification of individual summands or of the two signs. -/
theorem sine_mixed (hf : Integrable f μ) (hτ : Measurable τ)
    (hc : (range τ).Countable) (hE : ∀ᵐ y ∂μ, onCross (τ y))
    {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi (0:ℝ)))
    (he : ∀ b : ℝ, 0 < b → (∫ y, S (τ y) b * f y ∂μ) +
        (∫ t : ℝ in Ioi 0, S t b * g t) = 0) : ∀ᵐ t : ℝ, 0 < t → g t = 0 := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let T : α ⊕ ℝ → ℂ := Sum.elim τ Complex.ofReal
  let F : α ⊕ ℝ → ℂ := Sum.elim f g
  have hF : Integrable F (mix μ ν) := mix_int hf hg
  have hm : Measurable T := hτ.sumElim Complex.continuous_ofReal.measurable
  have hr : ∀ᵐ t : ℝ ∂ν, onCross t := Eventually.of_forall real_cross
  have hT : ∀ᵐ y ∂mix μ ν, onCross (T y) := mix_ae.mpr ⟨hE,hr⟩
  have hh (b : ℝ) (hb : 0 < b) : (∫ y, S (T y) b * F y ∂mix μ ν) = 0 := by
    rw [mix_eq (F := fun y => S (T y) b * F y)
      (integrable_S_mul hf hτ (hE.mono fun _ h => h.1) hb.le)
      (integrable_S_mul (μ := ν) hg Complex.continuous_ofReal.measurable
        (hr.mono fun _ h => h.1) hb.le)]
    exact he b hb
  let z (j : ℕ) := (1:ℝ) / (j+1:ℝ)
  have hz (j : ℕ) : 0 < z j := by unfold z; positivity
  have hz0 : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : (range (coord ∘ τ)).Countable := by rw [range_comp]; exact hc.image _
  have hx : ∀ᵐ t : ℝ ∂ν, EKMap.r (coord t) = t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [coord_real,EKMap.r_x (le_of_lt ht)]
  have hc0 : ∀ᵐ t : ℝ ∂ν, coord t • g t = 0 := by
    apply mixed_seq (A := coord ∘ τ) (X := fun t : ℝ => coord t)
      (weighted hf hτ hE) (weighted (μ := ν) hg Complex.continuous_ofReal.measurable hr)
      (coord_measurable.comp hτ) (coord_measurable.comp Complex.continuous_ofReal.measurable)
      ha EKMap.measurable_r hx (hE.mono fun _ h => Ioc_subset_Icc_self (coord_bounds h))
      (hr.mono fun _ h => Ioc_subset_Icc_self (coord_bounds h)) hz hz0
    intro j
    refine Eq.trans ?_ (compact_tests hF hm hT hh (hz j))
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by cases y <;> rfl
  apply (ae_restrict_iff' (p := fun t => g t = 0) (measurableSet_Ioi (a := (0:ℝ)))).mp
  filter_upwards [hc0] with t ht
  exact (smul_eq_zero.mp ht).resolve_left (coord_bounds (real_cross t)).1.ne'
end GoldbachBelowTwo.Hydra051.EKUnique
