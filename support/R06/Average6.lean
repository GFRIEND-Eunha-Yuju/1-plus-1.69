import Radial6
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
namespace R6

def mass (r : ℝ) (z : ℍ) : ℝ := ∫ w, weight r (Real.cosh (dist z w))

def av (r : ℝ) (v : ℍ → ℂ) (z : ℍ) : ℂ := act (bump r) v z / (mass r z : ℂ)

def radius (n : ℕ) := 1 / ((n:ℝ)+1)
theorem rpos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem int_weight {r : ℝ} (hr : 0 < r) (z : ℍ) :
    Integrable (fun w => weight r (Real.cosh (dist z w))) :=
  ((weight_smooth r).continuous.comp (by fun_prop :
    Continuous fun w : ℍ => Real.cosh (dist z w))).integrable_of_hasCompactSupport
      (rad_sup hr (fun _ => weight_zero hr) z)

theorem const_act {r : ℝ} (z : ℍ) (c : ℂ) :
    act (bump r) (fun _ => c) z = (mass r z : ℂ) * c := by
  unfold act K bump mass
  rw [integral_mul_const, integral_complex_ofReal]

theorem measure_act {p : ℝ → ℂ} (hp : Profile p) {v : ℍ → ℂ} (hv : Continuous v) :
    StronglyMeasurable (act p v) := by
  have h : Continuous (Function.uncurry fun z w => K p z w * v w) :=
    (hp.1.continuous.comp (by fun_prop : Continuous
      (fun a : ℍ × ℍ => Real.cosh (dist a.1 a.2)))).mul (hv.comp continuous_snd)
  exact h.stronglyMeasurable.integral_prod_right

section
variable [Measure.IsOpenPosMeasure (volume : Measure ℍ)]

theorem av_norm {r : ℝ} (hr : 0 < r) (z : ℍ) {v : ℍ → ℂ} {B : ℝ}
    (bound : ∀ w, dist z w < r → ‖v w‖ ≤ B) : ‖av r v z‖ ≤ B := by
  have hm : 0 < mass r z := mass_pos hr z
  rw [av, norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,div_le_iff₀ hm,
    mul_comm B]
  unfold act mass
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((int_weight hr z).mul_const B)
    (Eventually.of_forall fun w => ?_)
  rw [norm_mul,K,bump,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ weight r (Real.cosh (dist z w)) from Real.smoothTransition.nonneg _)]
  by_cases lt : dist z w < r
  · exact mul_le_mul_of_nonneg_left (bound w lt) (Real.smoothTransition.nonneg _)
  · rw [weight_zero hr (cosh_order hr.le (le_of_not_gt lt)),zero_mul,zero_mul]

theorem av_sub {r : ℝ} (hr : 0 < r) (z : ℍ) {v : ℍ → ℂ} (hv : Continuous v) (c : ℂ) :
    av r v z - c = av r (fun w => v w - c) z := by
  have h := int_K (bump_profile hr) z hv
  have i := int_K (bump_profile hr) z (continuous_const (y:=c))
  have hm : (mass r z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos hr z).ne'
  have e : act (bump r) (fun w => v w - c) z =
      act (bump r) v z - act (bump r) (fun _ => c) z := by
    unfold act
    simp only [mul_sub,integral_sub h i]
  rw [av,av,e,const_act]
  field_simp <;> ring

theorem av_tendsto (z : ℍ) {v : ℍ → ℂ} (hv : Continuous v) :
    Tendsto (fun n : ℕ => av (radius n) v z) atTop (𝓝 (v z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := (Metric.continuousAt_iff.mp (hv.continuousAt (x:=z))) (ε/2)
    (by positivity)
  have t : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [t.eventually (gt_mem_nhds hδ)] with n hn
  rw [dist_eq_norm,av_sub (rpos n) z hv]
  refine lt_of_le_of_lt (av_norm (rpos n) z (B:=ε/2) ?_) (half_lt_self hε)
  intro w hw
  rw [← dist_eq_norm]
  rw [dist_comm] at hw
  exact (h (hw.trans hn)).le
end

#print axioms av_tendsto
end R6
end GoldbachBelowTwo.Hydra051.Independent
