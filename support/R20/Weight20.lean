import R21
import R22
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
namespace Weight20
def pos := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
def decay (u : ℝ) := Real.exp (-u / 2)
def weight (z : ℝ × ℝ) := (z.2 + z.1) * decay z.1 * decay z.2

theorem integrable_decay : Integrable decay pos := by
  have e := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=0) (p:=1) (b:=(1:ℝ)/2)
    (by norm_num) one_pos (by norm_num)
  have eq (x : ℝ) : -(1:ℝ)/2*x = -x/2 := by ring
  simp only [Real.rpow_zero,Real.rpow_one,one_mul,← neg_div,eq] at e
  exact e

theorem integrable_scale : Integrable (fun x => x * decay x) pos := by
  have e := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (b:=(1:ℝ)/2)
    (by norm_num) one_pos (by norm_num)
  have eq (x : ℝ) : -(1:ℝ)/2*x = -x/2 := by ring
  simp only [Real.rpow_one,← neg_div,eq] at e
  exact e

theorem integrable_weight : Integrable weight (pos.prod pos) := by
  refine ((integrable_decay.mul_prod integrable_scale).add
     (integrable_scale.mul_prod integrable_decay)).congr (Eventually.of_forall fun z => ?_)
  simp only [weight,Pi.add_apply]
  ring

/-- In the open quadrant the Fourier support excludes small uw. This
absorbs both reciprocal Haar weights and the small-height Bessel bounds. -/
def factor (a C : ℝ) := C / (2 * Real.pi) * 4 * (4 / a^2)^2

def integrand (ν : ℂ) (g : ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  Heights19.packet g z.1 z.2 * (besselK ν z.1 * besselK ν z.2) / (z.1:ℂ) / (z.2:ℂ)

theorem bound {ν : ℂ} (hv : |ν.re| ≤ 1) {g : ℝ → ℂ}
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (small : ∀ r ξ : ℝ, Orbital19.four g r ξ ≠ 0 → a ≤ r)
    (big : ∀ r ξ : ℝ, ‖Orbital19.four g r ξ‖ ≤ C)
    {u w : ℝ} (hu : 0 < u) (hw : 0 < w) :
    ‖integrand ν g (u,w)‖ ≤ factor a C * weight (u,w) := by
  let r := 2 * Real.sqrt (u*w)
  let ξ := (w-u)/(2*Real.pi)
  change ‖(((w+u)/(2*Real.pi):ℝ):ℂ) * Orbital19.four g r ξ *
    (besselK ν u * besselK ν w) / (u:ℂ) / (w:ℂ)‖ ≤ _
  have wt : 0 ≤ weight (u,w) := by unfold weight decay; dsimp; positivity
  by_cases e : Orbital19.four g r ξ = 0
  · rw [e,mul_zero,zero_mul,zero_div,zero_div,norm_zero]
    exact mul_nonneg (by unfold factor;positivity) wt
  have low := small r ξ e
  have hr : r ^ 2 = 4*(u*w) := by unfold r; rw [mul_pow,Real.sq_sqrt (by positivity)];ring
  have hi : (u*w)⁻¹ ≤ 4 / a^2 := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [one_mul,← hr]
    exact pow_le_pow_left₀ ha.le low 2
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,abs_of_pos hw,
    abs_of_pos (add_pos hw hu),abs_of_pos Real.pi_pos,abs_of_pos (two_pos : (0:ℝ)<2)]
  calc
    _ ≤ (w+u)/(2*Real.pi) * C * ((2/u * decay u) * (2/w * decay w)) / u / w := by
      have h1 : ‖besselK ν u‖ ≤ 2/u * decay u := R21.norm_besselK_le hv hu
      have h2 : ‖besselK ν w‖ ≤ 2/w * decay w := R21.norm_besselK_le hv hw
      have h3 := big r ξ
      have d1 : 0 < decay u := Real.exp_pos _
      have d2 : 0 < decay w := Real.exp_pos _
      gcongr
    _ = (C/(2*Real.pi)*4*((u*w)⁻¹)^2) * weight (u,w) := by
      simp only [weight,div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
       (pow_le_pow_left₀ (by positivity) hi 2) (by positivity)) wt

#print axioms bound
#print axioms integrable_weight
end Weight20
end R20
end GoldbachBelowTwo.Hydra051.Independent
