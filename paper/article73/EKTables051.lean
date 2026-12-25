import EKBlocks051
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
/-! Compare the specified mixed tables, retaining their actual multiplicities.
The common continuous part is recovered first; cancellation is on each finite
window, so no unsigned full trace is silently assumed integrable. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
namespace GoldbachBelowTwo.Hydra051.FoldPairs
open MeasureTheory Set Filter Topology EKUnique

def tableWindows (v a d : ℕ → ℂ) (A B : ℝ → ℂ) : Prop :=
  (∀ i, strip (v i)) ∧ colWindows Measure.count v a ∧ colWindows Measure.count v d ∧
  colWindows plusMeasure Complex.ofReal A ∧ colWindows plusMeasure Complex.ofReal B ∧
  ∀ u, test u → Tendsto (fun j => truncTrace v a A u j - truncTrace v d B u j) atTop (𝓝 0)

variable {v a d : ℕ → ℂ} {A B : ℝ → ℂ}

theorem tableWindows.continuous_eq (c : tableWindows v a d A B) (ap : approx test negK) :
    ∀ᵐ t ∂plusMeasure, A t = B t := by
  have w : windowsAgree A B := ⟨v,a,d,c⟩
  exact (ae_restrict_iff' measurableSet_Ioi).2 (w.eq ap)

theorem tableWindows.blocks (c : tableWindows v a d A B) (ap : approx test negK)
    {t : ℂ} (ht : strip t) :
    IntegrableOn (fun i => a i - d i) {i | (v i)^2 = t^2} Measure.count ∧
    (∫ i in {i | (v i)^2 = t^2}, a i - d i ∂Measure.count) = 0 := by
  have ec := c.continuous_eq ap
  obtain ⟨hv,ha,hd,_,_,e⟩ := c
  obtain ⟨D,hD,bd⟩ := major_bound
  have md := (ha.mass.sub hd.mass).integrable_major_of_bound (measurable_of_countable v) hv hD bd
  refine atom_of_compact (cutTest.approx ap) hv md ?_ ht
  intro u hu
  have im (r : ℕ → ℂ) (hr : colWindows Measure.count v r) :
      Integrable (fun i => negK u (v i) * r i) Measure.count :=
    hu.integrable hv (measurable_of_countable _).aestronglyMeasurable hr.1
      (hr.mass.integrable_major_of_bound (measurable_of_countable v) hv hD bd)
  have hi := im a ha
  have hj := im d hd
  have hlim := (lim_boxes (measurable_of_countable v) hi).sub (lim_boxes (measurable_of_countable v) hj)
  have eq (j : ℕ) :
      (∫ t in box Complex.ofReal j, negK u t * A t ∂plusMeasure) =
      (∫ t in box Complex.ofReal j, negK u t * B t ∂plusMeasure) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ec] with t he using congrArg (negK u t * ·) he
  have hz := e u hu.1
  simp only [truncTrace,eq,add_sub_add_right_eq_sub] at hz
  simp_rw [mul_sub]
  rw [integral_sub hi hj]
  exact tendsto_nhds_unique hlim hz

/-- The finite-block version is an equality of the *unweighted* sums,
not of a weighted push-forward or of individual basis coefficients. -/
theorem tableWindows.sum_eq (c : tableWindows v a d A B) (ap : approx test negK)
    {t : ℂ} (ht : strip t) {s : Finset ℕ} (hs : ∀ i, i ∈ s ↔ (v i)^2 = t^2) :
    ∑ i ∈ s, a i = ∑ i ∈ s, d i := by
  have e : {i | (v i)^2 = t^2} = (s : Set ℕ) := Set.ext fun i => (hs i).symm
  obtain ⟨hi,hz⟩ := c.blocks ap ht
  rw [e] at hi hz
  rw [setIntegral_finset s hi] at hz
  simpa [measureReal_def, Finset.sum_sub_distrib, sub_eq_zero] using hz
end GoldbachBelowTwo.Hydra051.FoldPairs
