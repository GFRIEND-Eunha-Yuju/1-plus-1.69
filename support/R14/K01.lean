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

namespace K01

private theorem head_bound {B a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h0 : ∀ u, 0 < u → g u ≤ B) :
    (∫ u in (0 : ℝ)..a, g u) ≤ a * B := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2
    (hg.mono_set Ioc_subset_Ioi_self)
  calc
    _ ≤ ∫ _ in (0 : ℝ)..a, B :=
      intervalIntegral.integral_mono_on_of_le_Ioo ha hi intervalIntegrable_const
        (fun u hu => h0 u hu.1)
    _ = a * B := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private theorem tail_bound {Y B a : ℝ} (hy : 0 < Y) (hb : 0 ≤ B) (ha : 1 ≤ a)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (h1 : ∀ u, 0 < u → g u ≤ B / (Y * Real.sinh u)) :
    (∫ u in Ioi a, g u) ≤ 4 * B / Y * Real.exp (-a) := by
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hi : IntegrableOn (fun u : ℝ => 4 * B / Y * Real.exp (-u)) (Ioi a) :=
    (integrableOn_exp_neg_Ioi a).integrable.const_mul _
  calc
    _ ≤ ∫ u in Ioi a, 4 * B / Y * Real.exp (-u) := by
      refine setIntegral_mono_on (hg.mono_set (Ioi_subset_Ioi ha0)) hi measurableSet_Ioi ?_
      intro u hu
      have hu0 : 0 < u := lt_of_le_of_lt ha0 hu
      have hu1 : 1 ≤ u := ha.trans (le_of_lt hu)
      have hs : Real.exp u / 4 ≤ Real.sinh u := by
        rw [Real.sinh_eq]
        have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith [Real.add_one_le_exp u]
      refine (h1 u hu0).trans ?_
      calc
        _ ≤ B / (Y * (Real.exp u / 4)) :=
          div_le_div_of_nonneg_left hb (by positivity) (mul_le_mul_of_nonneg_left hs hy.le)
        _ = _ := by rw [Real.exp_neg]; field_simp
    _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi]

private theorem middle_bound {Y B : ℝ} (hy : 0 < Y) (hb : 0 ≤ B) (hY : 1 ≤ Y)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (h1 : ∀ u, 0 < u → g u ≤ B / (Y * Real.sinh u)) :
    (∫ u in Y⁻¹..(1 : ℝ), g u) ≤ B / Y * Real.log Y := by
  have hp : 0 < Y⁻¹ := inv_pos.mpr hy
  have hl : Y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hY
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).2
    ((hg.mono_set (Ioi_subset_Ioi hp.le)).mono_set Ioc_subset_Ioi_self)
  have hj : IntervalIntegrable (fun u : ℝ => u⁻¹) volume Y⁻¹ 1 :=
    intervalIntegrable_inv_iff.mpr (Or.inr (notMem_uIcc_of_lt hp zero_lt_one))
  calc
    _ ≤ ∫ u in Y⁻¹..(1 : ℝ), B / Y * u⁻¹ := by
      refine intervalIntegral.integral_mono_on hl hi (hj.const_mul (B / Y)) ?_
      intro u hu
      have hu0 : 0 < u := hp.trans_le hu.1
      refine (h1 u hu0).trans ?_
      rw [← div_eq_mul_inv, ← div_mul_eq_div_div]
      exact div_le_div_of_nonneg_left hb (by positivity)
        (mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr hu0.le) hy.le)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp zero_lt_one,
        one_div, inv_inv]

private theorem rescale {Y B d : ℝ} (hy : 0 < Y) (hb : 0 ≤ B)
    (hd : 0 < d) (h : 1 + Y ≤ 2 * d) :
    B / d * (5 + |Real.log Y|) ≤ 10 * B * ((1 + |Real.log Y|) / (1 + Y)) := by
  calc
    _ = B * (5 + |Real.log Y|) / d := by ring
    _ ≤ 10 * B * (1 + |Real.log Y|) / (1 + Y) := by
      apply (div_le_div_iff₀ hd (by positivity : 0 < 1 + Y)).mpr
      calc
        _ ≤ B * (5 + |Real.log Y|) * (2 * d) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = B * d * (10 + 2 * |Real.log Y|) := by ring
        _ ≤ B * d * (10 + 10 * |Real.log Y|) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (Real.log Y)]) (by positivity)
        _ = _ := by ring
    _ = _ := by ring

/-- An integrated scalar bound for the minimum of a constant and a reciprocal
hyperbolic sine. No sign restriction on the integrand is needed. -/
theorem integral_Ioi_sinh_bound {Y : ℝ} (hy : 0 < Y) {B : ℝ} (hb : 0 ≤ B)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (h0 : ∀ u, 0 < u → g u ≤ B)
    (h1 : ∀ u, 0 < u → g u ≤ B / (Y * Real.sinh u)) :
    (∫ u in Ioi (0 : ℝ), g u) ≤ 10 * B * ((1 + |Real.log Y|) / (1 + Y)) := by
  rcases le_total 1 Y with hY | hY
  · have hi : IntegrableOn g (Ioi Y⁻¹) := hg.mono_set (Ioi_subset_Ioi (by positivity))
    have hj : IntegrableOn g (Ioi 1) := hg.mono_set (Ioi_subset_Ioi zero_le_one)
    rw [← intervalIntegral.integral_interval_add_Ioi hg hi,
      ← intervalIntegral.integral_interval_add_Ioi hi hj]
    have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    calc
      _ ≤ Y⁻¹ * B + (B / Y * Real.log Y + 4 * B / Y * Real.exp (-1)) :=
        add_le_add (head_bound (by positivity) hg h0)
          (add_le_add (middle_bound hy hb hY hg h1) (tail_bound hy hb le_rfl hg h1))
      _ ≤ Y⁻¹ * B + (B / Y * Real.log Y + 4 * B / Y * 1) :=
        add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity)))
      _ = B / Y * (5 + |Real.log Y|) := by rw [abs_of_nonneg (Real.log_nonneg hY)]; ring
      _ ≤ _ := rescale hy hb hy (by linarith)
  · let a := 1 + |Real.log Y|
    have ha : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
    have hp : 0 ≤ a := zero_le_one.trans ha
    have hi : IntegrableOn g (Ioi a) := hg.mono_set (Ioi_subset_Ioi hp)
    have he : Real.exp (-a) ≤ Y := by
      calc
        _ ≤ Real.exp (Real.log Y) := Real.exp_le_exp.mpr (by
          dsimp [a]
          linarith [neg_le_abs (Real.log Y)])
        _ = Y := Real.exp_log hy
    rw [← intervalIntegral.integral_interval_add_Ioi hg hi]
    calc
      _ ≤ a * B + 4 * B / Y * Real.exp (-a) :=
        add_le_add (head_bound hp hg h0) (tail_bound hy hb ha hg h1)
      _ ≤ a * B + 4 * B / Y * Y :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))
      _ = B / 1 * (5 + |Real.log Y|) := by
        rw [div_mul_cancel₀ _ hy.ne']
        dsimp [a]
        ring
      _ ≤ _ := rescale hy hb zero_lt_one (by linarith)

/-- Version with the requested constant for direct use in the transform estimate. -/
theorem integral_Ioi_sinh_bound_32 {Y : ℝ} (hy : 0 < Y) {B : ℝ} (hb : 0 ≤ B)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (h0 : ∀ u, 0 < u → g u ≤ B)
    (h1 : ∀ u, 0 < u → g u ≤ B / (Y * Real.sinh u)) :
    (∫ u in Ioi (0 : ℝ), g u) ≤ 32 * B * ((1 + |Real.log Y|) / (1 + Y)) := by
  refine (integral_Ioi_sinh_bound hy hb hg h0 h1).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hb) (by positivity)

#print axioms integral_Ioi_sinh_bound
#print axioms integral_Ioi_sinh_bound_32

end K01
end R14
end GoldbachBelowTwo.Hydra051.Independent
