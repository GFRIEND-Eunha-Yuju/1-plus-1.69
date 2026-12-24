import Kernel20
import R01
import R02
import R03
import R04
import R06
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
namespace R20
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
namespace Macdonald20
open Kernel20
open GoldbachBelowTwo.V7Port.Spectral
/-- Contour shift reduces the oscillatory integral to a real hyperbolic kernel. -/
theorem shifted {p : ℝ} (hp : 0 < p) (d : ℝ) :
    (∫ v : ℝ, Complex.exp (-(p:ℂ)*Real.cosh v + Complex.I*d*Real.sinh v)) =
    ∫ v : ℝ, Complex.exp (-((Real.sqrt (p^2+d^2)*Real.cosh v : ℝ):ℂ)) := by
  obtain ⟨θ,ht,a⟩ := R03.exists_exp_phase hp d
  have pos : 0 < Real.sqrt (p^2 + d^2) := by positivity
  simp_rw [← a]
  rw [R01.integral_exp_neg_mul_cosh_shift pos ht]
  simp only [Complex.ofReal_mul, Complex.ofReal_cosh, neg_mul]

theorem fibre (ν : ℂ) {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (h : ℝ) :
    (∫ v : ℝ, oscillatory ν (2 * Real.sqrt (u*w)) (w-u) (h,v)) =
      ∫ v : ℝ, products ν u w (h,v) := by
  have p : 0 < 2 * Real.sqrt (u*w) * Real.cosh h :=
    mul_pos (by positivity) (Real.cosh_pos h)
  simp_rw [Kernel20.phase,Kernel20.separated]
  rw [integral_const_mul,integral_const_mul,shifted p,
      R02.integral_cexp_neg_cosh_translate hu hw h]

theorem full (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ v : ℝ, Kernel20.E ν x v) = 2 * besselK ν x := R06.integral_besselK_kernel ν x hx

theorem plane (ν : ℂ) {r : ℝ} (hr : 0 < r) (d : ℝ) :
    Integrable (oscillatory ν r d)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  Kernel20.integrable ν hr d R06.integrable_besselK_kernel

theorem fixed_v (ν : ℂ) {r : ℝ} (hr : 0 < r) (d v : ℝ) :
    (∫ h : ℝ, oscillatory ν r d (h,v)) =
      2 * (Kernel20.wave d v * besselK (2*ν) (r*Real.cosh v)) := by
  simp only [oscillatory,integral_const_mul]
  rw [full _ (mul_pos hr (Real.cosh_pos v))]
  ring

theorem radial_integrable (ν : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun v : ℝ => besselK (2*ν) (r*Real.cosh v)) := by
  have hl := ((plane ν hr 0).integral_prod_right).const_mul (1/2:ℂ)
  refine hl.congr (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [fixed_v ν hr]
  simp only [Kernel20.wave,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul]
  ring

theorem rhs (ν : ℂ) {u w : ℝ} (hu : 0 < u) (hw : 0 < w) :
    Integrable (products ν u w) ∧
    2 * (∫ z : ℝ × ℝ, products ν u w z) =
      (2 * besselK ν u) * (2 * besselK ν w) := by
  let F : ℝ × ℝ → ℂ := fun z => Kernel20.E ν u z.1 * Kernel20.E ν w z.2
  have i : Integrable F := (R06.integrable_besselK_kernel ν u hu).mul_prod
    (R06.integrable_besselK_kernel ν w hw)
  refine ⟨(R04.integrable_sumSub_iff F).mp i, (R04.integral_sumSub F).symm.trans ?_⟩
  rw [← full ν hu,← full ν hw]
  exact integral_prod_mul (μ := volume) (ν := volume) (Kernel20.E ν u) (Kernel20.E ν w)

/-- Local opposite-sign identity for all complex orders. No spectral or trace input. -/
theorem product (ν : ℂ) {u w : ℝ} (hu : 0 < u) (hw : 0 < w) :
    (∫ v : ℝ, Kernel20.wave (w-u) v *
      besselK (2*ν) (2*Real.sqrt (u*w)*Real.cosh v)) = besselK ν u * besselK ν w := by
  have hr : 0 < 2*Real.sqrt (u*w) := by positivity
  obtain ⟨ip,e⟩ := rhs ν hu hw
  have h : (∫ z : ℝ × ℝ, products ν u w z) =
      ∫ z : ℝ × ℝ, oscillatory ν (2*Real.sqrt (u*w)) (w-u) z ∂(volume.prod volume) := by
    refine (integral_prod _ (μ := volume) (ν := volume) ip).trans ?_
    rw [integral_prod _ (plane ν hr (w-u))]
    exact integral_congr_ae (Eventually.of_forall fun t => (fibre ν hu hw t).symm)
  rw [h,integral_prod_symm _ (plane ν hr (w-u))] at e
  simp_rw [fixed_v ν hr,integral_const_mul] at e
  linear_combination (norm := ring) e / 4

#print axioms product
#print axioms radial_integrable
end Macdonald20
end R20
end GoldbachBelowTwo.Hydra051.Independent
