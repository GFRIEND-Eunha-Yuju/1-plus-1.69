import Page151
import EKSquare051
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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
namespace B1
open BesselPort214.Ord.T17Paper Audit235 T24Projection
open Real EKLimit
variable {X Y : ℝ} {f : ℝ → ℂ}
/- Adapted from T24Aux57, lines 17–72. That module depends on CutPage235,
   unavailable in the R5 path. The zeroth-order estimate is proved here. -/

/-- This estimate does not need either derivative bound or even t > 0. -/
theorem k_square (hx : 0 < X) (hs : Function.support f ⊆ Icc X (8*X))
    (hf : ∀ x : ℝ, ‖f x‖ ≤ 1) (t : ℝ) :
    √X * ‖checkK f t‖ ≤ 4 * (π^2/4 + 7) := by
  let g : ℝ → ℂ := fun x => ((√X : ℝ) : ℂ) * (f x / (x : ℂ))
  let m : ℝ → ℝ := (Icc X (8*X)).indicator (fun _ => (1:ℝ)/X)
  have hg (x : ℝ) : ‖g x‖^2 ≤ m x := by
    by_cases h : x ∈ Icc X (8*X)
    · have hx' := hx.trans_le h.1
      simp only [m, indicator_of_mem h, g, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg hx'.le, mul_pow, sq_sqrt hx.le]
      calc _ ≤ X * (1 / X) ^ 2 := by
             exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
               (div_le_div₀ zero_le_one (hf x) hx h.1) 2) hx.le
           _ = _ := by field_simp
    · have hz : f x = 0 := by by_contra hn; exact h (hs hn)
      simp [m, g, hz, indicator_of_notMem h]
  have mi : Integrable m := by
    unfold m
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const isCompact_Icc.measure_ne_top
  have me : (∫ x in Ioi (0:ℝ), m x) ≤ 7 := by
    refine (setIntegral_le_integral mi (Eventually.of_forall fun x => ?_)).trans_eq ?_
    · exact (sq_nonneg _).trans (hg x)
    unfold m
    rw [integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by linarith : X ≤ 8*X), smul_eq_mul]
    field_simp; ring
  obtain ⟨hi,he⟩ := kernel_l2 t
  have b : ‖∫ x in Ioi (0:ℝ), tailKernel t x * g x‖ ≤
      ((∫ x in Ioi (0:ℝ), ‖tailKernel t x‖^2) + (∫ x in Ioi (0:ℝ), m x)) / 2 := by
    rw [← integral_add hi mi.integrableOn, ← integral_div]
    refine norm_integral_le_of_norm_le ((Integrable.add hi mi.integrableOn).div_const 2)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    nlinarith only [hg x, sq_nonneg (‖tailKernel t x‖ - ‖g x‖)]
  have id : ((√X : ℝ) : ℂ) * checkK f t = 8 * ∫ x in Ioi (0:ℝ), tailKernel t x * g x := by
    unfold checkK
    rw [← mul_assoc, ← integral_const_mul, ← integral_const_mul (8:ℂ)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [g, tailKernel_complex]; ring
  have hi' := congrArg (fun z : ℂ => ‖z‖) id
  rw [norm_mul,Complex.norm_of_nonneg (sqrt_nonneg _),norm_mul,show ‖(8:ℂ)‖ = (8:ℝ) by simp] at hi'
  linarith only [hi',b,he,me]

/-- A whole unbounded-frequency region. In fact we only need the displayed
comparison between the two scales, not X ≥ 1 or Y ≤ X. -/
theorem k_paid_factor {R : ℝ} (hx : 0 < X) (hy : 0 < Y) (hf : Test24 X Y f)
    (hr : 0 < R) (h : 1+Y ≤ R * √X * (1+|log Y|)) (t : ℝ) :
    ‖checkK f t‖ ≤ (R * (4 * (π^2/4+7))) * ((1+|log Y|)/(1+Y)) := by
  have hz (x : ℝ) : ‖f x‖ ≤ 1 := by
    by_cases he : f x = 0
    · simp [he]
    have hx1 := hx.trans_le (hf.2.2.1 (subset_tsupport f he)).1
    simpa using hf.2.2.2 0 (by omega) x hx1
  have sq := k_square hx ((subset_tsupport f).trans hf.2.2.1) hz t
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1+Y)]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right sq (by positivity : 0 ≤ R * (1+|log Y|))]
end B1
end GoldbachBelowTwo.Hydra051.Independent
