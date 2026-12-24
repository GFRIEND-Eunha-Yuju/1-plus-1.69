import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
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
namespace R22
open R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace Piece11

open scoped NNReal

private def stripSet : Set ℍ := {z | z.re ∈ Ico (0 : ℝ) 1}
private def rect : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)
private def rho (z : ℂ) : ℝ≥0 := (1 / ‖z.im‖₊) ^ 2

private lemma measurable_rho : Measurable rho :=
  (measurable_const.div Complex.continuous_im.measurable.nnNorm).pow_const 2

/-- The image retains the strict height condition, including for sets meeting the real axis. -/
private lemma map_strip :
    (volume.restrict stripSet).map UpperHalfPlane.coe =
      (volume.restrict (Complex.measurableEquivRealProd ⁻¹' rect)).withDensity
        (fun z ↦ ↑(rho z)) := by
  ext t ht
  have himage : UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' t ∩ stripSet) =
      t ∩ (Complex.measurableEquivRealProd ⁻¹' rect) := by
    ext z
    constructor
    · rintro ⟨w, ⟨hwt, hw⟩, rfl⟩
      exact ⟨hwt, hw, w.im_pos⟩
    · rintro ⟨hz, hx, hy⟩
      exact ⟨⟨z, hy⟩, ⟨hz, hx⟩, rfl⟩
  rw [Measure.map_apply UpperHalfPlane.measurable_coe ht,
    Measure.restrict_apply (ht.preimage UpperHalfPlane.measurable_coe),
    UpperHalfPlane.volume_eq_lintegral, himage, withDensity_apply _ ht,
    Measure.restrict_restrict ht]
  rfl

private def kernel (f : ℍ → ℂ) (p : ℝ × ℝ) : ℂ :=
  f (UpperHalfPlane.ofComplex (p.1 + p.2 * Complex.I)) / (p.2 : ℂ) ^ 2

private lemma weighted (f : ℍ → ℂ) :
    (fun z : ℂ ↦ rho z • f (UpperHalfPlane.ofComplex z)) =
      kernel f ∘ Complex.measurableEquivRealProd := by
  funext z
  have hr : (rho z : ℝ) = 1 / z.im ^ 2 := by
    simp [rho, Real.norm_eq_abs]
  rw [NNReal.smul_def, hr, Complex.real_smul]
  rw [mul_comm]
  simp [kernel, div_eq_mul_inv]

/-- Coordinate transport before Fubini, valid even without a measurability assumption. -/
private lemma transport (f : ℍ → ℂ) :
    (IntegrableOn f stripSet ↔ IntegrableOn (kernel f) rect) ∧
    ((∫ z in stripSet, f z) = ∫ p in rect, kernel f p) := by
  let g : ℂ → ℂ := fun z ↦ f (UpperHalfPlane.ofComplex z)
  have hg : g ∘ UpperHalfPlane.coe = f := by
    funext w
    simp [g]
  have he := UpperHalfPlane.measurableEmbedding_coe
  have hp := Complex.volume_preserving_equiv_real_prod
  have hm := Complex.measurableEquivRealProd.measurableEmbedding
  constructor
  · have h : Integrable g ((volume.restrict stripSet).map UpperHalfPlane.coe) ↔
        IntegrableOn f stripSet := by
      rw [he.integrable_map_iff, hg]
      rfl
    rw [← h, map_strip, integrable_withDensity_iff_integrable_smul measurable_rho]
    unfold g
    rw [weighted]
    exact hp.integrableOn_comp_preimage hm
  · calc
      _ = ∫ z, g z ∂(volume.restrict stripSet).map UpperHalfPlane.coe := by
        rw [he.integral_map]
        simp [g]
      _ = _ := by
        rw [map_strip, integral_withDensity_eq_integral_smul measurable_rho]
        unfold g
        rw [weighted]
        exact hp.setIntegral_preimage_emb hm (kernel f) rect

/-- Integrability for the hyperbolic strip is equivalent to planar integrability
of the weighted kernel on the exact half-open product. -/
theorem strip_integrableOn_iff (f : ℍ → ℂ) :
    IntegrableOn f {z | z.re ∈ Ico (0 : ℝ) 1} ↔
    IntegrableOn (fun p : ℝ × ℝ ↦ f (UpperHalfPlane.ofComplex
      (p.1 + p.2 * Complex.I)) / (p.2 : ℂ) ^ 2) (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) :=
  (transport f).1

/-- Horizontal slices of an integrable complex function on the unit strip. -/
theorem strip_integral (f : ℍ → ℂ) (_hf : Measurable f)
    (hi : IntegrableOn f {z | z.re ∈ Ico (0 : ℝ) 1}) :
    (∫ z in {z : ℍ | z.re ∈ Ico (0 : ℝ) 1}, f z) =
      ∫ y in Ioi (0 : ℝ), (∫ x in Ico (0 : ℝ) 1,
        f (UpperHalfPlane.ofComplex (x + y * Complex.I))) / (y : ℂ) ^ 2 := by
  have hk := (transport f).1.mp hi
  refine (transport f).2.trans ?_
  rw [IntegrableOn, rect, Measure.volume_eq_prod, ← Measure.prod_restrict] at hk
  rw [rect, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hk]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_div]
  rfl

#print axioms strip_integrableOn_iff
#print axioms strip_integral

end Piece11
end R22
end GoldbachBelowTwo.Hydra051.Independent
