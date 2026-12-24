import FrontR25
import Front23
import Finish22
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
namespace R26
open R25
open R24
open R23
open R22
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
namespace WideR26
namespace Lemma13

/-- The two square-integrable factors may share their last coordinate. -/
theorem triple {α : Type} [MeasurableSpace α] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ν : Measure α) [SFinite ν] (U V : ℝ → α → ℂ)
    (hu : MemLp (Function.uncurry U) 2 (μ.prod ν))
    (hv : MemLp (Function.uncurry V) 2 (μ.prod ν)) :
    Integrable (fun p : (ℝ × ℝ) × α ↦ U p.1.1 p.2 * conj (V p.1.2 p.2))
      ((μ.prod μ).prod ν) := by
  have ha := measurePreserving_prodAssoc μ μ ν
  have hs : MeasurePreserving (Prod.map Prod.swap (id : α → α))
      ((μ.prod μ).prod ν) ((μ.prod μ).prod ν) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)
  have hU : MemLp (fun p : (ℝ × ℝ) × α ↦ U p.1.1 p.2) 2 ((μ.prod μ).prod ν) :=
    (hu.comp_snd μ).comp_measurePreserving (ha.comp hs)
  have hV : MemLp (fun p : (ℝ × ℝ) × α ↦ V p.1.2 p.2) 2 ((μ.prod μ).prod ν) :=
    (hv.comp_snd μ).comp_measurePreserving ha
  exact hU.integrable_mul hV.star

#print axioms triple

end Lemma13
namespace Lemma14

/-- Cauchy–Schwarz against the constant function one on a finite measure space. -/
private theorem synth_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℂ)
    (hf : MemLp f 2 μ) :
    ‖∫ t, f t ∂μ‖ ^ 2 ≤ (∫ t, ‖f t‖ ^ 2 ∂μ) * (∫ _ : ℝ, (1 : ℝ) ∂μ) := by
  have hp : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  have h := integral_mul_norm_le_Lp_mul_Lq hp hf' (memLp_const (1 : ℂ))
  simp only [norm_one, mul_one, Real.rpow_two, one_pow, ← Real.sqrt_eq_rpow] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm f).trans h) 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun t ↦ sq_nonneg ‖f t‖),
    Real.sq_sqrt (integral_nonneg fun _ ↦ zero_le_one)] at hsq
  exact hsq

/-- Integration in the first coordinate preserves square integrability for finite measures. -/
theorem synth_l2 {α : Type} [MeasurableSpace α] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ν : Measure α) [SFinite ν] (U : ℝ → α → ℂ)
    (hu : MemLp (Function.uncurry U) 2 (μ.prod ν)) :
    MemLp (fun z ↦ ∫ t, U t z ∂μ) 2 ν := by
  have h₂ := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hm : AEStronglyMeasurable (fun z ↦ ∫ t, U t z ∂μ) ν :=
    hu.aestronglyMeasurable.prod_swap.integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine (h₂.integral_prod_right.mul_const (∫ _ : ℝ, (1 : ℝ) ∂μ)).mono_nonneg
    (hm.norm.pow 2) (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
  filter_upwards [hu.aestronglyMeasurable.prodMk_right, h₂.prod_left_ae] with z hz hz₂
  exact synth_bound μ (fun t ↦ U t z)
    ((memLp_two_iff_integrable_sq_norm hz).mpr hz₂)

#print axioms synth_l2

end Lemma14
namespace Lemma15

theorem weight_l2 {α : Type} [MeasurableSpace α]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : Measure α) [SFinite ν]
    (U : ℝ → α → ℂ)
    (h : AEStronglyMeasurable (Function.uncurry U) (μ.prod ν))
    (h2 : ∀ᵐ t ∂μ, MemLp (U t) 2 ν)
    (B : ℝ) (hb : ∀ᵐ t ∂μ, (∫ z, ‖U t z‖ ^ 2 ∂ν) ≤ B)
    (f : ℝ → ℂ) (hf : MemLp f 2 μ) :
    MemLp (fun p : ℝ × α => f p.1 * U p.1 p.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × α => f p.1 * U p.1 p.2) (μ.prod ν) :=
    hf.aestronglyMeasurable.comp_fst.mul h
  have hs : AEStronglyMeasurable (fun p : ℝ × α => ‖f p.1 * U p.1 p.2‖ ^ 2)
      (μ.prod ν) := by
    simp only [sq]
    exact hm.norm.mul hm.norm
  refine (memLp_two_iff_integrable_sq_norm hm).2 ((integrable_prod_iff hs).2 ⟨?_, ?_⟩)
  · filter_upwards [h2] with t ht
    simp only [norm_mul, mul_pow]
    exact ht.norm.integrable_sq.const_mul (‖f t‖ ^ 2)
  · refine (hf.norm.integrable_sq.mul_const B).mono' hs.norm.integral_prod_right' ?_
    filter_upwards [hb] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Real.norm_eq_abs, abs_pow, abs_norm, norm_mul, mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

#print axioms weight_l2

end Lemma15
namespace Lemma16

theorem row_orth {α : Type} [MeasurableSpace α]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : Measure α) [SFinite ν]
    (U : ℝ → α → ℂ) (hu : MemLp (Function.uncurry U) 2 (μ.prod ν))
    (Y : α → ℂ) (hy : MemLp Y 2 ν)
    (ho : ∀ᵐ t ∂μ, (∫ z, U t z * conj (Y z) ∂ν) = 0) :
    (∫ z, Y z * conj (∫ t, U t z ∂μ) ∂ν) = 0 := by
  have hi : Integrable (Function.uncurry (fun t z => U t z * conj (Y z))) (μ.prod ν) :=
    hu.integrable_mul (hy.comp_snd μ).star
  have hz : (∫ t, ∫ z, U t z * conj (Y z) ∂ν ∂μ) = 0 := by
    calc
      _ = ∫ _t, (0 : ℂ) ∂μ := integral_congr_ae ho
      _ = 0 := by simp
  calc
    _ = conj (∫ z, ∫ t, U t z * conj (Y z) ∂μ ∂ν) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [integral_mul_const, map_mul]
      simp [mul_comm]
    _ = 0 := by rw [← integral_integral_swap hi, hz, map_zero]

#print axioms row_orth

end Lemma16
namespace Lemma17

theorem gram {α : Type} [MeasurableSpace α]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : Measure α) [SFinite ν]
    (U V : ℝ → α → ℂ)
    (h : Integrable (fun p : (ℝ × ℝ) × α => U p.1.1 p.2 * conj (V p.1.2 p.2))
      ((μ.prod μ).prod ν)) :
    (∫ z, (∫ t, U t z ∂μ) * conj (∫ s, V s z ∂μ) ∂ν) =
      (∫ p : ℝ × ℝ, (∫ z, U p.1 z * conj (V p.2 z) ∂ν) ∂μ.prod μ) := by
  refine Eq.trans ?_ (integral_integral_swap (μ := μ.prod μ) (ν := ν)
    (f := fun (p : ℝ × ℝ) (z : α) => U p.1 z * conj (V p.2 z)) h).symm
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_conj (f := fun s => V s z)]
  exact (integral_prod_mul (μ := μ) (ν := μ)
    (fun t => U t z) (fun s => conj (V s z))).symm

#print axioms gram

end Lemma17
namespace Lemma23

/-- Agreement on an almost everywhere cover gives eventual equality of the weighted integrals. -/
theorem area_agree {α : Type} [MeasurableSpace α] (μ : Measure α) (ν : Measure ℝ)
    [SFinite μ] [IsFiniteMeasure ν] (E : ℝ → α → ℂ) (U : ℕ → ℝ → α → ℂ)
    (D : ℕ → Set α) (hc : AECover μ atTop D)
    (h : ∀ N, ∀ᵐ p ∂ν.prod μ, p.2 ∈ D N → U N p.1 p.2 = E p.1 p.2) (f : ℝ → ℂ) :
    ∀ᵐ z ∂μ, ∀ᶠ N in atTop, (∫ t, f t * U N t z ∂ν) = (∫ t, f t * E t z ∂ν) := by
  have hs : ∀ᵐ z ∂μ, ∀ N, ∀ᵐ t ∂ν, z ∈ D N → U N t z = E t z := by
    refine ae_all_iff.mpr fun N ↦ ?_
    have hswap : ∀ᵐ p ∂μ.prod ν, p.1 ∈ D N → U N p.2 p.1 = E p.2 p.1 :=
      (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae (h N)
    exact Measure.ae_ae_of_ae_prod hswap
  filter_upwards [hc.ae_eventually_mem, hs] with z hz heq
  filter_upwards [hz] with N hN
  apply integral_congr_ae
  filter_upwards [heq N] with t ht
  exact congrArg (fun w : ℂ ↦ f t * w) (ht hN)

#print axioms area_agree

end Lemma23
end WideR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
