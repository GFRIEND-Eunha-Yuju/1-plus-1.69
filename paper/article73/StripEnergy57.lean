import StripVolume57
import StripSep57
import StripCover57
import TileVolume57
import Window207
import JournalPair207
import GoldbachBelowTwo.External.V7Port.Spectral.Statements

/-! R57. Original-area energy of the right-cusp rectangle. No Gram hypothesis. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section

open MeasureTheory Set GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace GoldbachBelowTwo.Hydra051.StripEnergy57

variable {q : ℕ} {R : Finset SL(2,ℤ)} {u : ℍ → ℂ} {L U : ℝ}

/-- Right-cusp slice in the argument order used by `SliceSum57.slice_sum`. -/
def slice (q : ℕ) (u : ℍ → ℂ) (y x : ℝ) : ℂ :=
  if hy : 0 < y then u (sigmaCusp q 1 • hpt x y hy) else 0

theorem slice_pos (q : ℕ) (u : ℍ → ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    slice q u y x = u (sigmaCusp q 1 • hpt x y hy) := by
  simp only [slice, dite_eq_left hy]

theorem slice_row (q : ℕ) (hu : Continuous u) {y : ℝ} (hy : 0 < y) :
    Continuous (slice q u y) := by
  have hz : Continuous (fun x : ℝ ↦ hpt x y hy) := by unfold hpt; fun_prop
  exact (hu.comp (hz.const_smul (sigmaCusp q 1))).congr (fun x ↦ (slice_pos q u hy x).symm)

theorem slice_continuousOn (q : ℕ) (hu : Continuous u) (hL : 0 < L) :
    ContinuousOn (Function.uncurry (slice q u)) (Icc L U ×ˢ Icc 0 1) := by
  let z (p : ℝ × ℝ) := hpt p.2 (max L p.1) (hL.trans_le (le_max_left _ _))
  have hz : Continuous z := by unfold z hpt; fun_prop
  refine (hu.comp (hz.const_smul (sigmaCusp q 1))).continuousOn.congr ?_
  intro p hp
  change slice q u p.1 p.2 = u (sigmaCusp q 1 • z p)
  simp only [slice, dite_eq_left (hL.trans_le hp.1.1), z, max_eq_right hp.1.1]

/-- Actual integrability of each translated square, including the noncompact end of `fd`. -/
theorem fd_integrable (g : SL(2,ℤ)) (hu : Nice u) :
    IntegrableOn (fun w : ℍ ↦ ‖u (g • w)‖ ^ 2) ModularGroup.fd volume := by
  obtain ⟨B, hB⟩ := hu.bounded
  have hc : IntegrableOn (fun _ : ℍ ↦ B ^ 2) ModularGroup.fd volume :=
    integrableOn_const Review207.fd_finite.ne
  refine hc.integrable.mono' (((hu.cont.comp (act_cont g)).norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB _) 2

private def rect (L U : ℝ) : Set ℍ :=
  {w : ℍ | w.re ∈ Ioc (0 : ℝ) 1 ∧ w.im ∈ Ioc L U}

private def mass (u : ℍ → ℂ) (w : ℍ) : ℝ≥0∞ := ENNReal.ofReal (‖u w‖ ^ 2)

/-- Move to the original half-plane, using the invariant measure rather than Lebesgue area. -/
private theorem energy_eq (q : ℕ) (hu : Nice u) (hL : 0 < L) (hLU : L ≤ U) :
    (∫ y in L..U, (∫ x in (0 : ℝ)..1, ‖slice q u y x‖ ^ 2) / y ^ 2) =
      (∫⁻ w in (fun z : ℍ ↦ sigmaCusp q 1 • z) '' rect L U, mass u w).toReal := by
  let J := sigmaCusp q 1
  have hp : MeasurePreserving (fun w : ℍ ↦ J • w) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ J) (volume : Measure ℍ)
  have he : MeasurableEmbedding (fun w : ℍ ↦ J • w) :=
    measurableEmbedding_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ J)
  have hj : Continuous (fun w : ℍ ↦ u (J • w)) := hu.cont.comp (continuous_const_smul J)
  calc
    _ = ∫ w in rect L U, ‖u (J • w)‖ ^ 2 := by
      refine Eq.trans ?_ (StripVolume57.strip_volume hj hL hLU).symm
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hLU] at hy
      simp only [slice, dite_eq_left (hL.trans_le hy.1), J]
    _ = ∫ w in (fun z : ℍ ↦ J • z) '' rect L U, ‖u w‖ ^ 2 :=
      (hp.setIntegral_image_emb he (fun w ↦ ‖u w‖ ^ 2) (rect L U)).symm
    _ = _ := integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hu.cont.norm.pow 2).aestronglyMeasurable

/-- Every term is finite before applying `ENNReal.toReal_mono`. -/
private lemma fd_mass_ne_top (g : SL(2,ℤ)) (hu : Nice u) :
    (∫⁻ w in ModularGroup.fd, mass u (g • w)) ≠ ∞ := by
  unfold mass
  rw [← ofReal_integral_eq_lintegral_ofReal (fd_integrable g hu).integrable
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- For a finite family of translates the total nonnegative mass is the original pairing. -/
private lemma sum_mass_eq (R : Finset SL(2,ℤ)) (hu : Nice u) :
    (∑ g ∈ R, ∫⁻ w in ModularGroup.fd, mass u (g • w)).toReal = (pairing R u u).re := by
  rw [ENNReal.toReal_sum (fun g _ ↦ fd_mass_ne_top g hu), pairing, Complex.re_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [TileVolume57.overTile_re_fd g hu]
  exact (integral_eq_lintegral_of_nonneg_ae (f := fun w : ℍ ↦ ‖u (g • w)‖ ^ 2)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (fd_integrable g hu).integrable.aestronglyMeasurable).symm

/-- A half-open rectangle above `1/q` costs at most one copy of the original pairing.
The image of the smaller rectangle is compared to the full strip before taking real parts. -/
theorem strip_energy (hq : 0 < q) (hR : Reps q R) (hu : Nice u)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ w : ℍ, u (γ • w) = u w)
    (hL : 1 / (q : ℝ) ≤ L) (hLU : L ≤ U) :
    (∫ y in L..U, (∫ x in (0 : ℝ)..1, ‖slice q u y x‖ ^ 2) / y ^ 2) ≤
      (pairing R u u).re := by
  have hpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨hS, hsep⟩ := StripSep57.strip_data hq U
  have hm : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ w : ℍ, mass u (γ • w) = mass u w := by
    intro γ hγ w
    simp only [mass, hinv γ hγ w]
  have hsub : (fun w : ℍ ↦ sigmaCusp q 1 • w) '' rect L U ⊆ StripSep57.S q U := by
    apply Set.image_mono
    intro w hw
    exact ⟨hw.1, hL.trans_lt hw.2.1, hw.2.2⟩
  rw [energy_eq q hu hpos hLU, ← sum_mass_eq R hu]
  apply ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun g _ ↦ fd_mass_ne_top g hu)
  exact (lintegral_mono_set hsub).trans (StripCover57.strip_le_sum hR hS hsep hm)

#check strip_energy
#print axioms slice_row
#print axioms slice_continuousOn
#print axioms fd_integrable
#print axioms strip_energy

end GoldbachBelowTwo.Hydra051.StripEnergy57
