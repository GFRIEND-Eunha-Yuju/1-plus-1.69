import Macdonald20
import W10
import W11
import W12
import Polar20
import R05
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
namespace Spectral20
open Orbital19 Jacobian19 Heights19

def paired (ν : ℂ) (g : ℝ → ℂ) (r ξ : ℝ) :=
  four g r ξ * (besselK ν (W11.u r ξ) * besselK ν (W11.w r ξ))

def height (ν : ℂ) (g : ℝ → ℂ) (r w : ℝ) :=
  Heights19.packet g (lower r w) w * (besselK ν (lower r w) * besselK ν w) / (w:ℂ)

theorem represent (ν : ℂ) (g : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    paired ν g r = fun ξ : ℝ => four g r ξ *
       ∫ v : ℝ, Complex.exp (Complex.I * (2 * Real.pi * ξ : ℝ) * Real.sinh v) *
         besselK (2*ν) (r*Real.cosh v) := by
  funext ξ
  have e := Macdonald20.product ν (W11.u_pos hr ξ) (W11.w_pos hr ξ)
  rw [W11.two_sqrt_u_mul_w hr,W11.w_sub_u] at e
  exact congrArg (fun z => four g r ξ * z) e.symm

theorem frequency (ν : ℂ) {g : ℝ → ℂ} (hg : FoldPairs.test g) {r : ℝ} (hr : 0 < r) :
    Integrable (paired ν g r) := by
  rw [represent ν g hr]
  exact W10.fourierPair_integrable_left (W12.integrable_four g hg.1 r)
    (Macdonald20.radial_integrable ν hr) Real.continuous_sinh

theorem fourier (ν : ℂ) {g : ℝ → ℂ} (hg : FoldPairs.test g) {r : ℝ} (hr : 0 < r) :
    (∫ ξ : ℝ, paired ν g r ξ) = ∫ v : ℝ,
       lifted g r (Real.sinh v) * besselK (2*ν) (r*Real.cosh v) := by
  rw [represent ν g hr]
  refine (W10.fourierPair (W12.integrable_four g hg.1 r)
    (Macdonald20.radial_integrable ν hr) Real.continuous_sinh).trans ?_
  change (∫ v : ℝ, recover g r (Real.sinh v) * besselK (2 * ν) (r * Real.cosh v)) = _
  simp_rw [Orbital19.inversion g hg.1]

theorem at_height (ν : ℂ) (g : ℝ → ℂ) {r w : ℝ} (hr : 0 < r) (hw : 0 < w) :
    height ν g r w = (jac r w:ℂ) * paired ν g r (freq r w) := by
  rw [height,paired,W11.u_freq hr hw,W11.w_freq hr hw,Heights19.packet,Heights19.root hr hw,
    Jacobian19.jac,Jacobian19.freq]
  simp only [Complex.ofReal_div,Complex.ofReal_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem integrable_height (ν : ℂ) {g : ℝ → ℂ} (hg : FoldPairs.test g)
    {r : ℝ} (hr : 0 < r) : IntegrableOn (height ν g r) (Ioi 0) := by
  apply ((W12.integrableOn_change_var_iff hr _).mpr (frequency ν hg hr)).congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with w hw
  exact (at_height ν g hr hw).symm

theorem slice (ν : ℂ) {g : ℝ → ℂ} (hg : FoldPairs.test g) {r : ℝ} (hr : 0 < r) :
    (∫ w in Ioi (0:ℝ), height ν g r w) / (r:ℂ) =
      ∫ s : ℝ, Polar20.density ν g (r,s) := by
  have e : (∫ w in Ioi (0:ℝ), height ν g r w) = ∫ ξ : ℝ, paired ν g r ξ := by
    refine Eq.trans ?_ (Jacobian19.change_var hr (paired ν g r))
    exact setIntegral_congr_fun measurableSet_Ioi fun w hw => at_height ν g hr hw
  rw [e,fourier ν hg hr]
  let f (s : ℝ) := lifted g r s * besselK (2*ν) (r*Polar20.root s)
  have eq (v : ℝ) : lifted g r (Real.sinh v) * besselK (2*ν) (r*Real.cosh v) =
      f (Real.sinh v) := by
    rw [R05.cosh_eq_sqrt_one_add_sinh_sq]
    rfl
  simp_rw [eq]
  rw [R05.integral_comp_sinh f,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [f,Polar20.density,Polar20.root,div_eq_mul_inv]
  ring

/-- The double-height spectral integral in radius and second-height coordinates. -/
def dual (ν : ℂ) (B : ℝ → ℝ → ℂ) : ℂ :=
  2 * ∫ r in Ioi (0:ℝ), (∫ w in Ioi (0:ℝ), B (lower r w) w *
    (besselK ν (lower r w) * besselK ν w) / (w:ℂ)) / (r:ℂ)

theorem transform (ν : ℂ) {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    dual ν (Heights19.packet g) = 2 * ∫ x in Ioi (0:ℝ), besselK (2*ν) x * g x / (x:ℂ) := by
  unfold dual
  rw [← Polar20.marginal ν hg]
  exact congrArg (fun y : ℂ => 2 * y)
      (setIntegral_congr_fun measurableSet_Ioi fun r hr => slice ν hg hr)

theorem outer (ν : ℂ) {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    IntegrableOn (fun r : ℝ => (∫ w in Ioi (0:ℝ), height ν g r w) / (r:ℂ)) (Ioi 0) := by
  apply (Polar20.integrable_density ν hg).integral_prod_left.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  exact (slice ν hg hr).symm

#print axioms transform
#print axioms integrable_height
#print axioms outer
end Spectral20
end R20
end GoldbachBelowTwo.Hydra051.Independent
