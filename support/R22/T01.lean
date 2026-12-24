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
namespace Piece01

open scoped ENNReal NNReal

private theorem strip_image (s : Set ℝ) :
    UpperHalfPlane.coe '' ((fun z : ℍ ↦ z.im) ⁻¹' s ∩ {z : ℍ | z.re ∈ Ico (0 : ℝ) 1}) =
      Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ (s ∩ Ioi 0)) := by
  ext z
  constructor
  · rintro ⟨w, ⟨hs, hx⟩, rfl⟩
    exact ⟨hx, hs, w.im_pos⟩
  · rintro ⟨hx, hs, hy⟩
    exact ⟨⟨z, hy⟩, ⟨hs, hx⟩, rfl⟩

private theorem strip_integral (t : Set ℝ) :
    (∫⁻ z : ℂ in Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ t),
      ↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0)) = ∫⁻ y in t, ENNReal.ofReal ((y ^ 2)⁻¹) := by
  have hf : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.2 ^ 2)⁻¹)) := by fun_prop
  have h := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.2 ^ 2)⁻¹)) (Ico (0 : ℝ) 1 ×ˢ t)
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr
    intro z
    change (↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((z.im ^ 2)⁻¹)
    rw [ENNReal.coe_nnreal_eq, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      coe_nnNorm, Real.norm_eq_abs, one_div, inv_pow, sq_abs]
  · rw [Measure.volume_eq_prod, setLIntegral_prod _ hf.aemeasurable]
    simp [Real.volume_Ico]

/-- The imaginary part on a single half-open unit strip has the unfolded height measure. -/
theorem map_im_strip :
    Measure.map (fun z : ℍ ↦ z.im)
      ((volume : Measure ℍ).restrict {z | z.re ∈ Ico (0 : ℝ) 1}) = Push21.heightVolume := by
  ext s hs
  have hm : Measurable (fun z : ℍ ↦ z.im) := UpperHalfPlane.continuous_im.measurable
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs),
    UpperHalfPlane.volume_eq_lintegral, strip_image, strip_integral,
    Push21.heightVolume, withDensity_apply _ hs, Measure.restrict_restrict hs]

#print axioms map_im_strip

end Piece01
end R22
end GoldbachBelowTwo.Hydra051.Independent
