import Balance6
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R6

namespace C11

variable {q : ℕ} {B : ℝ} {P : ℝ → ℂ} {u v : ℍ → ℂ}

/-- Changing the centre of a radial function does not change its integral.
The action on the distance is that of SL(2,ℝ) and its measure preservation
is inherited from GL(2,ℝ). No choice of matrices depending measurably on
the centre is needed. -/
theorem radial_integral_eq (F : ℝ → ℝ) (z z₀ : ℍ) :
    (∫ w : ℍ, F (Real.cosh (dist z w))) =
      ∫ w : ℍ, F (Real.cosh (dist z₀ w)) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2,ℝ) z₀ z
  have hpres : MeasurePreserving (fun w : ℍ => g • w) volume volume :=
    measurePreserving_smul (g : GL (Fin 2) ℝ) (volume : Measure ℍ)
  have hemb : MeasurableEmbedding (fun w : ℍ => g • w) :=
    measurableEmbedding_const_smul (g : GL (Fin 2) ℝ)
  rw [← hpres.integral_comp hemb (fun w : ℍ => F (Real.cosh (dist z w))), ← hg]
  simp only [dist_smul]

/-- The full-plane slice is genuinely integrable, including at the cutoff. -/
theorem integrable_slice (hP : Continuous P) (hB : 1 < B)
    (hzero : ∀ x, B ≤ x → P x = 0) (z : ℍ) :
    Integrable (fun w : ℍ => P (Real.cosh (dist z w))) := by
  have hc : Continuous (fun w : ℍ => P (Real.cosh (dist z w))) :=
    hP.comp (Real.continuous_cosh.comp (continuous_const.dist continuous_id))
  apply hc.integrable_of_hasCompactSupport
  apply rad_sup (Real.arcosh_pos hB)
  rwa [Real.cosh_arcosh hB.le]

private theorem norm_mass_constant (p : ℝ → ℂ) (z₀ : ℍ) :
    (fun z : ℍ => ∫ w : ℍ, ‖p (Real.cosh (dist z w))‖) =
      (fun _ : ℍ => ∫ w : ℍ, ‖p (Real.cosh (dist z₀ w))‖) :=
  funext fun z => radial_integral_eq (fun x => ‖p x‖) z z₀

/-- A single finite mass at i controls all fibres over any finite first measure. -/
theorem integrable_kernel (μ : Measure ℍ) [IsFiniteMeasure μ]
    (hP : Continuous P) (hB : 1 < B) (hzero : ∀ x, B ≤ x → P x = 0) :
    Integrable (fun a : ℍ × ℍ => P (Real.cosh (dist a.1 a.2))) (μ.prod volume) := by
  have hc : Continuous (fun a : ℍ × ℍ => P (Real.cosh (dist a.1 a.2))) :=
    hP.comp (Real.continuous_cosh.comp (continuous_fst.dist continuous_snd))
  refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (integrable_slice hP hB hzero), ?_⟩
  rw [norm_mass_constant P UpperHalfPlane.I]
  exact integrable_const _

/-- Absolute integrability of the weighted kernel on the actual tile measure
times full hyperbolic area. The cutoff only constrains the right tail of P. -/
theorem integrable_weighted_kernel (hq : 0 < q) (hP : Continuous P) (hB : 1 < B)
    (hzero : ∀ x, B ≤ x → P x = 0) (hu : Nice u) (hv : Nice v) :
    Integrable (Function.uncurry (fun z w : ℍ => u z * (P (Real.cosh (dist z w)) * v w)))
      ((areaAt q).prod volume) := by
  let _ : IsFiniteMeasure (areaAt q) := area_finite hq
  obtain ⟨U, hU⟩ := hu.bounded
  obtain ⟨V, hV⟩ := hv.bounded
  have hk := integrable_kernel (areaAt q) hP hB hzero
  have hkv := hk.mul_bdd (hv.cont.comp continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun a => hV a.2)
  exact hkv.bdd_mul (hu.cont.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun a => hU a.1)

/-- Exact L¹ mass of the bare kernel, for any reference centre. -/
theorem kernel_norm_integral (μ : Measure ℍ) [IsFiniteMeasure μ]
    (hP : Continuous P) (hB : 1 < B) (hzero : ∀ x, B ≤ x → P x = 0) (z₀ : ℍ) :
    (∫ a : ℍ × ℍ, ‖P (Real.cosh (dist a.1 a.2))‖ ∂μ.prod volume) =
      μ.real univ * ∫ w : ℍ, ‖P (Real.cosh (dist z₀ w))‖ := by
  rw [integral_prod _ (integrable_kernel μ hP hB hzero).norm]
  rw [norm_mass_constant P z₀, integral_const, smul_eq_mul]

/-- Quantitative form. U and V can be any witnesses of the two Nice bounds. -/
theorem weighted_norm_integral_le (hq : 0 < q) (hP : Continuous P) (hB : 1 < B)
    (hzero : ∀ x, B ≤ x → P x = 0) (hu : Nice u) (hv : Nice v)
    {U V : ℝ} (hU : ∀ z, ‖u z‖ ≤ U) (hV : ∀ w, ‖v w‖ ≤ V) (z₀ : ℍ) :
    (∫ a : ℍ × ℍ, ‖u a.1 * (P (Real.cosh (dist a.1 a.2)) * v a.2)‖
      ∂(areaAt q).prod volume) ≤
      U * (((areaAt q).real univ * ∫ w : ℍ, ‖P (Real.cosh (dist z₀ w))‖) * V) := by
  let _ : IsFiniteMeasure (areaAt q) := area_finite hq
  have hk := integrable_kernel (areaAt q) hP hB hzero
  have hw := integrable_weighted_kernel hq hP hB hzero hu hv
  refine (integral_mono hw.norm ((hk.norm.mul_const V).const_mul U) ?_).trans_eq ?_
  · intro a
    simp only [Function.uncurry, norm_mul]
    exact mul_le_mul (hU a.1) (mul_le_mul_of_nonneg_left (hV a.2) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hU a.1))
  · rw [integral_const_mul, integral_mul_const, kernel_norm_integral _ hP hB hzero z₀]

/-- Discharge the product hypothesis used by R6.dual and R6.dual_zero. -/
theorem prodBound (hq : 0 < q) : ProdBound q := by
  intro p f g hp hf hg
  obtain ⟨hs, r, hr, ht⟩ := hp
  exact integrable_weighted_kernel hq hs.continuous (Real.one_lt_cosh.mpr hr.ne') ht hf hg

end C11
end R6
end GoldbachBelowTwo.Hydra051.Independent
