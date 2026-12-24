import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The full modular group tiles the upper half-plane twice

The index type is SL(2, ℤ), with no quotient by its scalar subgroup.
The argument uses the invariant upper half-plane measure throughout.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups ENNReal
open MeasureTheory Filter Set

namespace GoldbachBelowTwo.Hydra051.Independent.R6.C1

theorem countable_SL : Countable SL(2, ℤ) := by
  let f : SL(2, ℤ) → Fin 2 → Fin 2 → ℤ := fun g ↦ g.val
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext h
  exact hf.countable

theorem measurePreserving_SL (g : SL(2, ℤ)) :
    MeasurePreserving (fun z : ℍ ↦ g • z) volume volume :=
  measurePreserving_smul (g : GL (Fin 2) ℝ) volume

private theorem vertical_null (a : ℝ) :
    volume {z : ℂ | z.re = a} = 0 := by
  let K := LinearMap.ker Complex.reLm
  have hk : K ≠ ⊤ := by
    intro h
    have h1 : (1 : ℂ) ∈ K := h.symm ▸ Submodule.mem_top
    change (1 : ℂ).re = 0 at h1
    simp at h1
  have he : {z : ℂ | z.re = a} = (fun z : ℂ ↦ z + -(a : ℂ)) ⁻¹' (K : Set ℂ) := by
    ext z
    change z.re = a ↔ (z + -(a : ℂ)).re = 0
    simp [← sub_eq_add_neg, sub_eq_zero]
  rw [he, measure_preimage_add_right, Measure.addHaar_submodule volume K hk]

/-- The unit circle and the two vertical sides are null, also for dx dy / y². -/
theorem fd_boundary_null : volume (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  have h : volume (UpperHalfPlane.coe '' (ModularGroup.fd \ ModularGroup.fdo)) = 0 := by
    refine measure_mono_null ?_ (measure_union_null (Measure.addHaar_sphere volume (0 : ℂ) 1)
      (measure_union_null (vertical_null (1 / 2)) (vertical_null (-(1 / 2)))))
    rintro _ ⟨z, ⟨hz, hn⟩, rfl⟩
    rcases (Complex.one_le_normSq_iff.mp hz.1).eq_or_lt with he | ht
    · exact Or.inl (by rw [Metric.mem_sphere, dist_zero_right, he])
    · have he : |z.re| = 1 / 2 :=
        hz.2.eq_or_lt.resolve_right fun hr ↦ hn ⟨Complex.one_lt_normSq_iff.mpr ht, hr⟩
      exact Or.inr ((abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp he)
  rw [UpperHalfPlane.volume_eq_lintegral, Measure.restrict_zero_set h, lintegral_zero_measure]

theorem ae_fd_to_fdo : ∀ᵐ z : ℍ ∂volume, z ∈ ModularGroup.fd → z ∈ ModularGroup.fdo := by
  rw [ae_iff]
  exact measure_mono_null (fun z hz ↦ not_imp.mp hz) fd_boundary_null

private theorem ne_neg_SL (g : SL(2, ℤ)) : g ≠ -g := by
  intro hg
  have ho : (1 : SL(2, ℤ)) = -1 := by
    simpa only [neg_mul, mul_inv_cancel] using congrArg (fun h ↦ h * g⁻¹) hg
  have h00 := congrArg (fun h : SL(2, ℤ) ↦ h.val 0 0) ho
  change (1 : ℤ) = -1 at h00
  norm_num at h00

/-- The translate g · fd, expressed as a preimage under the inverse. -/
def tile (g : SL(2, ℤ)) : Set ℍ := (fun z : ℍ ↦ g⁻¹ • z) ⁻¹' ModularGroup.fd

theorem measurableSet_tile (g : SL(2, ℤ)) : MeasurableSet (tile g) :=
  (measurePreserving_SL g⁻¹).measurable ModularGroup.isClosed_fd.measurableSet

theorem map_restrict_fd (g : SL(2, ℤ)) :
    Measure.map (fun z : ℍ ↦ g • z) (volume.restrict ModularGroup.fd) =
      volume.restrict (tile g) := by
  have hp : (fun z : ℍ ↦ g • z) ⁻¹' tile g = ModularGroup.fd := by
    ext z
    change g⁻¹ • g • z ∈ ModularGroup.fd ↔ _
    rw [inv_smul_smul]
  have h := Measure.restrict_map (μ := volume) (measurePreserving_SL g).measurable
    (measurableSet_tile g)
  rw [(measurePreserving_SL g).map_eq, hp] at h
  exact h.symm

/-- Outside the union of the translated boundaries there are precisely two indices. -/
theorem ae_tile_pair :
    ∀ᵐ z : ℍ ∂volume, ∃ h : SL(2, ℤ), ∀ g : SL(2, ℤ), z ∈ tile g ↔ g = h ∨ g = -h := by
  let _ := countable_SL
  have hgood : ∀ᵐ z : ℍ ∂volume, ∀ k : SL(2, ℤ),
      k • z ∈ ModularGroup.fd → k • z ∈ ModularGroup.fdo :=
    ae_all_iff.mpr fun k ↦ (measurePreserving_SL k).quasiMeasurePreserving.ae ae_fd_to_fdo
  filter_upwards [hgood] with z hz
  obtain ⟨k, hk⟩ := ModularGroup.exists_smul_mem_fd z
  refine ⟨k⁻¹, fun g ↦ ?_⟩
  change g⁻¹ • z ∈ ModularGroup.fd ↔ _
  constructor
  · intro hg
    have hg' : (g⁻¹ * k⁻¹) • (k • z) ∈ ModularGroup.fd := by
      rwa [mul_smul, inv_smul_smul]
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd (hz k hk) hg' with h | h
    · left
      simpa only [mul_one] using (inv_mul_eq_iff_eq_mul.mp h).symm
    · right
      rw [inv_mul_eq_iff_eq_mul, mul_neg_one] at h
      rw [h, neg_neg]
  · rintro (rfl | rfl)
    · rwa [inv_inv]
    · rwa [inv_neg, inv_inv, ModularGroup.SL_neg_smul]

theorem ae_tile_sum :
    ∀ᵐ z : ℍ ∂volume, (∑' g : SL(2, ℤ), (tile g).indicator (1 : ℍ → ℝ≥0∞) z) = 1 + 1 := by
  filter_upwards [ae_tile_pair] with z hz
  obtain ⟨h, hh⟩ := hz
  rw [tsum_eq_sum (s := {h, -h})]
  · rw [Finset.sum_pair (ne_neg_SL h), indicator_of_mem ((hh h).mpr (.inl rfl)),
      indicator_of_mem ((hh (-h)).mpr (.inr rfl))]
    rfl
  · intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    exact indicator_of_notMem (mt (hh g).mp hg) _

/-- Full SL(2, ℤ) tiling with both central signs retained, as an identity of measures. -/
theorem sum_map_restrict_fd :
    Measure.sum (fun g : SL(2, ℤ) ↦
      Measure.map (fun z : ℍ ↦ g • z) (volume.restrict ModularGroup.fd)) =
      (volume : Measure ℍ) + volume := by
  let _ := countable_SL
  refine Measure.ext fun s hs ↦ ?_
  simp_rw [map_restrict_fd]
  rw [Measure.sum_apply _ hs, add_apply]
  let F : SL(2, ℤ) → ℍ → ℝ≥0∞ := fun g ↦ (tile g).indicator 1
  have hm (g : SL(2, ℤ)) : Measurable (F g) :=
    measurable_const.indicator (measurableSet_tile g)
  calc
    ∑' g : SL(2, ℤ), volume.restrict (tile g) s =
        ∑' g : SL(2, ℤ), ∫⁻ z in s, F g z := by
      refine tsum_congr fun g ↦ ?_
      rw [show F g = (tile g).indicator 1 from rfl, lintegral_indicator_one (measurableSet_tile g),
        Measure.restrict_apply hs, Measure.restrict_apply (measurableSet_tile g), inter_comm]
    _ = ∫⁻ z in s, ∑' g : SL(2, ℤ), F g z :=
      (lintegral_tsum fun g ↦ (hm g).aemeasurable).symm
    _ = ∫⁻ _z : ℍ in s, (1 + 1 : ℝ≥0∞) := lintegral_congr_ae (ae_restrict_of_ae ae_tile_sum)
    _ = volume s + volume s := by
      rw [lintegral_const, Measure.restrict_apply_univ, add_mul, one_mul]

end GoldbachBelowTwo.Hydra051.Independent.R6.C1
