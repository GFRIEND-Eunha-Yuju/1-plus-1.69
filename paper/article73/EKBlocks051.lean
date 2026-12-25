import WindowRoot051
/-! Recover every discrete eigenspace of the two *given* tables, not the
atoms of an existential representation. No simplicity or spectral ordering. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
namespace GoldbachBelowTwo.Hydra051.EKUnique
open MeasureTheory Set Filter Topology EKLaplace

theorem wt_neg (t : ℂ) : wt (-t) = wt t := by
  by_cases h : t = 0
  · simp [h]
  simp [wt,h,Complex.sinh_neg]

theorem wt_nonzero {t : ℂ} (ht : strip t) : wt t ≠ 0 := by
  by_cases h : t = 0
  · simp [h,wt]
  rw [wt,ite_eq_right h]
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  refine div_ne_zero (mul_ne_zero hπ h) ?_
  have aux := ht.2
  rw [sq,Complex.mul_im] at aux
  rcases mul_eq_zero.mp (show t.im * t.re = 0 by linarith) with hi | hr
  · have e : (t.re : ℂ) = t := by apply Complex.ext <;> simp [hi]
    have ne : t.re ≠ 0 := fun hz => h (by rw [← e, hz,Complex.ofReal_zero])
    rw [← e,← Complex.ofReal_mul,← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (by simpa using mul_ne_zero Real.pi_pos.ne' ne)
  · have e : (t.im : ℂ) * Complex.I = t := by apply Complex.ext <;> simp [hr]
    have ne : t.im ≠ 0 := fun hz => h (by rw [← e,hz,Complex.ofReal_zero,zero_mul])
    rw [← e,← mul_assoc,← Complex.ofReal_mul,Complex.sinh_mul_I,← Complex.ofReal_sin]
    apply mul_ne_zero _ Complex.I_ne_zero
    apply Complex.ofReal_ne_zero.mpr
    have low : 0 < |t.im| := abs_pos.mpr ne
    have high : |t.im| < 1 := by linarith [ht.1]
    have pos := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos low)
      (mul_lt_of_lt_one_right Real.pi_pos high)
    rcases le_total 0 t.im with hp|hn
    · rw [abs_of_nonneg hp] at pos; exact pos.ne'
    · rw [abs_of_nonpos hn, mul_neg, Real.sin_neg] at pos; linarith

theorem wt_same {s t : ℂ} (hs : strip s) (ht : strip t) (h : coord s = coord t) : wt s = wt t := by
  simp only [coord,one_div,inv_inj] at h
  have e : s^2 = t^2 := Complex.ext (by linarith) (hs.2.trans ht.2.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with rfl|e'
  · rfl
  · rw [e',wt_neg]

/-- The difference restricted to ANY single eigenvalue is integrable, even
when the whole unweighted spectral coefficient sequence is not summable. -/
theorem atom_of_compact {δ : Type*} {ok : δ → Prop} {H : δ → ℂ → ℂ}
    (ap : approx ok H) {v d : ℕ → ℂ} (hv : ∀ i, strip (v i))
    (hd : Integrable (fun i => major (v i) * ‖d i‖) Measure.count)
    (he : ∀ u, ok u → (∫ i, H u (v i) * d i ∂Measure.count) = 0)
    {t : ℂ} (ht : strip t) :
    IntegrableOn d {i | (v i)^2 = t^2} Measure.count ∧
    (∫ i in {i | (v i)^2 = t^2}, d i ∂Measure.count) = 0 := by
  have mv : Measurable v := measurable_of_countable _
  have md : Measurable d := measurable_of_countable _
  have hw := wt_int mv md.aestronglyMeasurable hd
  have hv' (i) : onCross (v i) := ⟨(hv i).1.le,(hv i).2⟩
  have hE : ∀ᵐ i ∂Measure.count, onCross (v i) := Eventually.of_forall hv'
  have hs (b : ℝ) (hb : 0 < b) : (∫ i, S (v i) b * (wt (v i) * d i) ∂Measure.count) = 0 := by
    obtain ⟨u,C,hu,bd,lim⟩ := ap b hb
    have ld := cut_lim md.aestronglyMeasurable hd (Eventually.of_forall hv)
      (fun k => (measurable_of_countable _).aestronglyMeasurable) bd lim
    refine tendsto_nhds_unique ld ?_
    simp only [he _ (hu _)]
    exact tendsto_const_nhds
  let F (i : ℕ) := coord (v i) • (wt (v i) * d i)
  have hF : Integrable F Measure.count := by
    refine hw.norm.mono' (measurable_of_countable F).aestronglyMeasurable (Eventually.of_forall fun i => ?_)
    obtain ⟨lo,hi⟩ := coord_bounds (hv' i)
    dsimp only [F]; rw [norm_smul,Real.norm_of_nonneg lo.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hi
  let z (j : ℕ) := (1:ℝ) / (j+1:ℝ)
  have hz (j : ℕ) : 0 < z j := by unfold z; positivity
  have hz0 : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have zero := fibres hF (coord_measurable.comp mv)
    (hE.mono fun _ h => Ioc_subset_Icc_self (coord_bounds h)) hz hz0
    (fun j => compact_tests hw mv hE hs (hz j)) (measurableSet_singleton (coord t))
  let B := {i | (v i)^2 = t^2}
  have e : (coord ∘ v) ⁻¹' {coord t} = B := by
    ext i
    change coord (v i) = coord t ↔ (v i)^2 = t^2
    constructor
    · intro h
      simp only [coord,one_div,inv_inj] at h
      exact Complex.ext (by linarith) ((hv i).2.trans ht.2.symm)
    · intro h; simp [coord,h]
  rw [e] at zero
  let c := (coord t : ℂ) * wt t
  have nc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (coord_bounds (t:=t) ⟨ht.1.le,ht.2⟩).1.ne') (wt_nonzero ht)
  have eq : d =ᵐ[Measure.count.restrict B] fun i => c⁻¹ * F i := by
    filter_upwards [ae_restrict_mem (μ := (Measure.count : Measure ℕ)) (Set.to_countable B).measurableSet] with i hi
    have h : coord (v i) = coord t := (show i ∈ (coord ∘ v) ⁻¹' {coord t} by rwa [e])
    dsimp only [F]
    rw [wt_same (hv i) ht h,h,Complex.real_smul,← mul_assoc (coord t : ℂ),inv_mul_cancel_left₀ nc]
  refine ⟨((hF.integrableOn (s:=B)).const_mul c⁻¹).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, integral_const_mul,zero,mul_zero]
end GoldbachBelowTwo.Hydra051.EKUnique
