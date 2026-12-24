import R07
import R08
import R09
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
namespace Polar20
open Orbital19
def root (s : ℝ) := Real.sqrt (1+s^2)
def test (ν : ℂ) (g : ℝ → ℂ) (x : ℝ) := besselK (2*ν) x * g x
def density (ν : ℂ) (g : ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  lifted g z.1 z.2 * (besselK (2*ν) (z.1 * root z.2) /
     (root z.2:ℂ) / (z.1:ℂ))

theorem pos (s : ℝ) : 0 < root s := by unfold root; positivity
theorem cont : Continuous root := by unfold root; fun_prop

theorem formula (ν : ℂ) (g : ℝ → ℂ) (r s : ℝ) :
    density ν g (r,s) = R17.N12.η s * (test ν g (r * root s) / (r:ℂ)) := by
  have e : (root s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos s).ne'
  change R17.N12.η s * (g (r * root s) * (root s:ℂ)) *
    (besselK (2*ν) (r * root s) / (root s:ℂ) / (r:ℂ)) = _
  unfold test
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  field_simp

theorem cont_density (ν : ℂ) {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    Continuous (density ν g) := by
  let L (z : ℝ × ℝ) := lifted g z.1 z.2
  have hc : Continuous L := (R08.contDiff_lifted g hg).continuous
  obtain ⟨a,ha,t⟩ := R08.exists_pos_le_fst_tsupport_lifted g hg
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z ∈ tsupport L
  · have hz := lt_of_lt_of_le ha (t z h)
    have he : 0 < z.1 * root z.2 := mul_pos hz (pos z.2)
    have k := (R09.continuousAt_besselK (2*ν) he).comp
      (f := fun z : ℝ × ℝ => z.1 * root z.2) (x := z)
      (continuous_fst.mul (cont.comp continuous_snd)).continuousAt
    exact hc.continuousAt.mul ((k.div
       (Complex.continuous_ofReal.comp (cont.comp continuous_snd)).continuousAt
       (Complex.ofReal_ne_zero.mpr (pos z.2).ne')).div
       (Complex.continuous_ofReal.comp continuous_fst).continuousAt
       (Complex.ofReal_ne_zero.mpr hz.ne'))
  · have z0 : density ν g =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [(isClosed_tsupport L).isOpen_compl.mem_nhds h] with y hy
      have ey : lifted g y.1 y.2 = 0 := by change L y = 0; exact image_eq_zero_of_notMem_tsupport hy
      simp only [density,ey,zero_mul]
    exact continuousAt_const.congr z0.symm

theorem integrable_density (ν : ℂ) {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    Integrable (density ν g)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ)) :=
  (cont_density ν hg).integrable_of_hasCompactSupport
    (R08.hasCompactSupport_lifted g hg).mul_right

theorem marginal (ν : ℂ) {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    (∫ r in Ioi (0:ℝ), ∫ s : ℝ, density ν g (r,s)) =
      ∫ x in Ioi (0:ℝ), besselK (2*ν) x * g x / (x:ℂ) := by
  rw [← integral_prod _ (integrable_density ν hg),integral_prod_symm _ (integrable_density ν hg)]
  simp_rw [formula,integral_const_mul,R07.integral_Ioi_mul_right_div (test ν g) (pos _)]
  rw [integral_mul_const,R17.Bruhat.mass,one_mul]
  rfl
#print axioms marginal
#print axioms integrable_density
end Polar20
end R20
end GoldbachBelowTwo.Hydra051.Independent
