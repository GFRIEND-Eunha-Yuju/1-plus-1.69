import K01
import K02
import K03
import K06
import K07
import K08
import Shift14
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Vertical
open BesselPort214.Ord.T17Paper (formula formula_zero extend_K)
variable {t X Y x : ℝ} {f : ℝ → ℂ}

def piece (f : ℝ → ℂ) (t u : ℝ) := phase t u * K02.L f (rate t u)

theorem contour (hx : 0 < x) (ht : 1 < t) :
    (∫ u : ℝ, K04.F x t (shift t u)) = 2 * besselK (2 * Complex.I * t) x := by
  have a := (K04.a_pos ht).le
  have wall := K07.tendsto_wall_of_cosh_bound (K04.F x t) (entire x t).continuous
    a (mul_pos hx (cos_pos ht)) (fun r _ v => decay ht hx v le_rfl r)
  obtain ⟨u,e⟩ := K05.unshifted_full_line x t hx
  exact (K03.integral_eq_integral_add_mul_I (K04.F x t) (entire x t) a u
    (shifted ht hx) wall).symm.trans e

theorem bundle (hx : 0 < X) (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 1 < t) :
    Integrable (piece f t) ∧
    (∫ x in Ioi (0 : ℝ), (2 * besselK (2 * Complex.I * t) x) * (f x / (x:ℂ))) =
      ∫ u : ℝ, piece f t u := by
  let F (x u : ℝ) := K04.F x t (shift t u)
  have hc : Continuous (Function.uncurry F) := by
    change Continuous (fun z : ℝ × ℝ => K04.F z.1 t (shift t z.2))
    unfold K04.F shift
    fun_prop
  have ha := mul_pos hx (cos_pos ht)
  have hd : ∀ x u, X ≤ x → ‖F x u‖ ≤ Real.exp (-(X * Real.cos (K04.a t)) * Real.cosh u) :=
    fun _ u h => decay ht hx ⟨(K04.a_pos ht).le,le_rfl⟩ h u
  have e : piece f t = fun u => ∫ x in Ioi (0 : ℝ), F x u * (f x / (x:ℂ)) := by
    funext u
    unfold piece K02.L
    rw [← integral_const_mul]
    simp only [F,factor,mul_assoc]
  rw [e]
  refine ⟨K06.integrable_integral_x hx hf ha hc hd (K05.decays ha), ?_⟩
  rw [← K06.integral_swap_mul hx hf ha hc hd (K05.decays ha)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  change 2 * besselK (2 * Complex.I * t) x * _ =
    (∫ u : ℝ, K04.F x t (shift t u)) * _
  rw [contour hx ht]

theorem weight (ht : 1 < t) (f : ℝ → ℂ) (hf : Integrable (piece f t))
    (hy : 0 < Y) (hxy : Y ≤ X) (hg : BesselPort214.Ord.T17Paper.Test X Y f) :
    ‖∫ u : ℝ, piece f t u‖ ≤ 2 * (10 * (scale t * 32) * ((1+|Real.log Y|)/(1+Y))) := by
  have h : 0 < scale t := Real.exp_pos _
  have p : 0 ≤ scale t * 32 := by positivity
  have b (u : ℝ) := K02.bounds (hy.trans_le hxy) hy hxy hg (show 0 ≤ (rate t u).re from by
    rw [rate,shift,K04.cosh_re]
    exact mul_nonneg (Real.cosh_pos u).le (cos_pos ht).le)
  refine K08.norm_integral_le_two_mul_of_Ioi (piece f t) hf hy p ?_ ?_
    (fun _ hi a d => K01.integral_Ioi_sinh_bound hy p hi a d)
  · intro u
    rw [piece,norm_mul,phase_norm]
    exact mul_le_mul_of_nonneg_left ((b u).1.trans (by norm_num)) h.le
  intro u hu
  have hs := Real.sinh_pos_iff.mpr hu
  have low : Real.sinh |u| ≤ ‖rate t u‖ := by
    refine le_trans ?_ (K04.abs_sinh_le_norm_cosh u (K04.a t))
    rcases le_total 0 u with m|m
    · rw [abs_of_nonneg m]; exact le_abs_self _
    · rw [abs_of_nonpos m, Real.sinh_neg]; exact neg_le_abs _
  have s := (mul_le_mul_of_nonneg_right low (norm_nonneg _)).trans (b u).2
  have d := (le_div_iff₀ hy).mp s
  rw [piece,norm_mul,phase_norm,le_div_iff₀ (mul_pos hy hs)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left d h.le)

#print axioms contour
#print axioms bundle
#print axioms weight
end Vertical
end R14
end GoldbachBelowTwo.Hydra051.Independent
