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
namespace R21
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

namespace Cell07
open R20.Weight20 R20.Joint20

/-- The integrand in the joint transform, including the two Haar factors. -/
def rawFn (ν : ℂ) (b : ℝ → ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  Joint20.pair ν b z.1 z.2 / (z.1 : ℂ) / (z.2 : ℂ)

lemma continuousOn_rawFn (ν : ℂ) {b : ℝ → ℝ → ℂ}
    (hb : ContinuousOn (fun z : ℝ × ℝ ↦ b z.1 z.2) quad) :
    ContinuousOn (rawFn ν b) quad := by
  have hK : ContinuousOn (fun z : ℝ × ℝ ↦ besselK ν z.1 * besselK ν z.2) quad := by
    intro z hz
    have hu : 0 < z.1 := hz.1
    have hw : 0 < z.2 := hz.2
    exact (((R09.continuousAt_besselK ν hu).comp (f := Prod.fst) continuous_fst.continuousAt).mul
      ((R09.continuousAt_besselK ν hw).comp (f := Prod.snd)
        continuous_snd.continuousAt)).continuousWithinAt
  have h1 : ContinuousOn (fun z : ℝ × ℝ ↦ (z.1 : ℂ)) quad :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn
  have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ (z.2 : ℂ)) quad :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousOn
  exact (((hb.mul hK).div h1 (fun z hz ↦
    Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < z.1 from hz.1)))).div h2
    (fun z hz ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < z.2 from hz.2))))

/-- The common support gap absorbs both Bessel denominators and both Haar factors. -/
lemma norm_rawFn_le {ν : ℂ} (hν : |ν.re| ≤ 1) {b : ℝ → ℝ → ℂ}
    {a C u w : ℝ} (ha : 0 < a) (hu : 0 < u) (hw : 0 < w)
    (hb : ‖b u w‖ ≤ C) (hs : b u w ≠ 0 → a ≤ u * w) :
    ‖rawFn ν b (u, w)‖ ≤ C * (4 / a ^ 2 * (decay u * decay w)) := by
  have hC := (norm_nonneg _).trans hb
  have du : 0 < decay u := Real.exp_pos _
  have dw : 0 < decay w := Real.exp_pos _
  change ‖b u w * (besselK ν u * besselK ν w) / (u : ℂ) / (w : ℂ)‖ ≤ _
  by_cases e : b u w = 0
  · rw [e, zero_mul, zero_div, zero_div, norm_zero]
    positivity
  have hi : 4 / (u * w) ^ 2 ≤ 4 / a ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ ha.le (hs e) 2)
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, abs_of_pos hw]
  calc
    _ ≤ C * ((2 / u * decay u) * (2 / w * decay w)) / u / w := by
      have h1 : ‖besselK ν u‖ ≤ 2 / u * decay u := R20.R21.norm_besselK_le hν hu
      have h2 : ‖besselK ν w‖ ≤ 2 / w * decay w := R20.R21.norm_besselK_le hν hw
      gcongr
    _ = C * (4 / (u * w) ^ 2 * (decay u * decay w)) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hi (mul_pos du dw).le) hC

/-- A pointwise series on the positive quadrant with summable uniform bounds and
a common lower support bound on the product passes through the raw joint transform. -/
theorem hasSum_raw {ι : Type*} [Countable ι] {B : ℝ → ℝ → ℂ} {b : ι → ℝ → ℝ → ℂ}
    (hsum : ∀ u w : ℝ, 0 < u → 0 < w → HasSum (fun i ↦ b i u w) (B u w))
    (hcont : ∀ i, ContinuousOn (fun z : ℝ × ℝ ↦ b i z.1 z.2) Joint20.quad)
    (hbound : ∃ a : ℝ, 0 < a ∧ ∃ C : ι → ℝ, Summable C ∧
      ∀ i u w, 0 < u → 0 < w → ‖b i u w‖ ≤ C i ∧ (b i u w ≠ 0 → a ≤ u * w)) :
    ∀ t : ℂ, |(Complex.I * t).re| ≤ 1 →
      HasSum (fun i ↦ Joint20.raw (b i) t) (Joint20.raw B t) := by
  obtain ⟨a, ha, C, hC, hbc⟩ := hbound
  intro t ht
  let D : ℝ × ℝ → ℝ := fun z ↦ 4 / a ^ 2 * (decay z.1 * decay z.2)
  have hD : Integrable D (Weight20.pos.prod Weight20.pos) :=
    (integrable_decay.mul_prod integrable_decay).const_mul (4 / a ^ 2)
  have m : MeasurableSet Joint20.quad := measurableSet_Ioi.prod measurableSet_Ioi
  have hq : ∀ᵐ z ∂(Weight20.pos.prod Weight20.pos), z ∈ Joint20.quad := by
    rw [Weight20.pos, Measure.prod_restrict]
    exact ae_restrict_mem m
  refine hasSum_integral_of_dominated_convergence
    (μ := Weight20.pos.prod Weight20.pos)
    (F := fun i ↦ rawFn (Complex.I * t) (b i)) (f := rawFn (Complex.I * t) B)
    (fun i z ↦ C i * D z) ?_ ?_ ?_ ?_ ?_
  · intro i
    rw [Weight20.pos, Measure.prod_restrict]
    exact (continuousOn_rawFn _ (hcont i)).aestronglyMeasurable m
  · intro i
    filter_upwards [hq] with z hz
    obtain ⟨hb, hs⟩ := hbc i z.1 z.2 hz.1 hz.2
    exact norm_rawFn_le (b := b i) ht ha hz.1 hz.2 hb hs
  · exact Eventually.of_forall fun z ↦ hC.mul_right (D z)
  · exact (hD.const_mul (∑' i, C i)).congr (Eventually.of_forall fun z ↦
      (hC.hasSum.mul_right (D z)).tsum_eq.symm)
  · filter_upwards [hq] with z hz
    exact (((hsum z.1 z.2 hz.1 hz.2).mul_right
      (besselK (Complex.I * t) z.1 * besselK (Complex.I * t) z.2)).div_const
      (z.1 : ℂ)).div_const (z.2 : ℂ)

#print axioms continuousOn_rawFn
#print axioms norm_rawFn_le
#print axioms hasSum_raw
end Cell07
end R21
end GoldbachBelowTwo.Hydra051.Independent
