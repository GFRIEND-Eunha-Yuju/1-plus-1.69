import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J18

/-- Split off a positive scale a from the exponent and majorize its integral by 1/a. -/
theorem norm_besselK_real_scaled (t : ℝ) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    ‖besselK (2 * Complex.I * t) x‖ ≤ Real.exp (a - x) * a⁻¹ := by
  refine (EKLimit.norm_besselK_real t (ha.trans_le hx)).trans ?_
  have he : besselK 0 x = ((∫ u in Ioi (0 : ℝ), Real.exp (-x * Real.cosh u) : ℝ) : ℂ) := by
    simp only [besselK, zero_mul, Complex.cosh_zero, mul_one, integral_complex_ofReal]
  rw [he, Complex.norm_of_nonneg (integral_nonneg fun u ↦ (Real.exp_pos _).le)]
  have hi := (integrableOn_exp_neg_Ioi 0).integrable.const_mul (Real.exp (a - x) * a⁻¹)
  refine (integral_mono (EKLimit.inner_integrable (ha.trans_le hx)).integrable
    hi (fun u ↦ ?_)).trans_eq ?_
  · have h := I13.cosh_exp_tail ha u
    rw [← Real.exp_add, Real.exp_le_exp] at h
    have hi : a⁻¹ = Real.exp (-Real.log a) := by rw [Real.exp_neg, Real.exp_log ha]
    rw [hi, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    linarith only [h, mul_le_mul_of_nonneg_left (Real.one_le_cosh u) (sub_nonneg.mpr hx)]
  · rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-- In particular, the unit scale gives an exponential envelope with constant e. -/
theorem norm_besselK_real_exp (t : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ‖besselK (2 * Complex.I * t) x‖ ≤ Real.exp (1 - x) := by
  simpa only [inv_one, mul_one] using norm_besselK_real_scaled t zero_lt_one hx

private theorem cosh_pi_le {t : ℝ} (ht : 0 ≤ t) :
    Real.cosh (Real.pi * t) ≤ Real.exp (Real.pi * t) := by
  rw [Real.cosh_eq]
  linarith only [Real.exp_le_exp.mpr (neg_le_self (mul_nonneg Real.pi_pos.le ht))]

/-- The quarter-exponent bound also covers x below the unit scale. -/
theorem cosh_mul_norm_besselK_quarter {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x)
    (hr : 4 * Real.pi * t ≤ x) :
    Real.cosh (Real.pi * t) * ‖besselK (2 * Complex.I * t) x‖ ≤
      Real.exp (-x / 4) * (x / 2)⁻¹ := by
  have h := norm_besselK_real_scaled t (half_pos hx) (half_le_self hx.le)
  refine (mul_le_mul (cosh_pi_le ht) h (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hr])) (by positivity)

#print axioms norm_besselK_real_scaled
#print axioms cosh_mul_norm_besselK_quarter

/-- Normalized K decays exponentially beyond the line x = πt. -/
theorem cosh_mul_norm_besselK {t x : ℝ} (ht : 0 ≤ t) (hx : 1 ≤ x) :
    Real.cosh (Real.pi * t) * ‖besselK (2 * Complex.I * t) x‖ ≤
      Real.exp (1 + Real.pi * t - x) := by
  have hc := cosh_pi_le ht
  refine (mul_le_mul hc (norm_besselK_real_exp t hx) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

#print axioms norm_besselK_real_exp
#print axioms cosh_mul_norm_besselK

/-- Integrate the exponential on the support before bounding its length. -/
theorem norm_checkK_exp {X Y t : ℝ} {g : ℝ → ℂ} (hX : 1 ≤ X)
    (hg : Test24 X Y g) (ht : 0 ≤ t) :
    ‖checkK g t‖ ≤ 8 * Real.exp (1 + Real.pi * t - X) * X⁻¹ := by
  have hx := zero_lt_one.trans_le hX
  have hc := cosh_pi_le ht
  have hs : Icc X (8 * X) ⊆ Ioi (0 : ℝ) := fun _ h ↦ hx.trans_le h.1
  have hi : IntegrableOn (fun x : ℝ ↦ Real.exp 1 * X⁻¹ * Real.exp (-x)) (Ioi X) :=
    (integrableOn_exp_neg_Ioi X).integrable.const_mul _
  have hsub : Ioc X (8 * X) ⊆ Ioi X := fun _ h ↦ h.1
  rw [checkK, norm_mul, norm_mul, Complex.norm_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_cosh, Complex.norm_of_nonneg (Real.cosh_pos _).le]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs (by
    intro x hx'
    have hz : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx'.2 (hg.2.2.1 h))
    simp [hz]), integral_Icc_eq_integral_Ioc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 8))
    (norm_integral_le_of_norm_le (hi.mono_set hsub) ?_) (norm_nonneg _) (by positivity)).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x h
    have hx0 := hx.trans h.1
    have hg1 : ‖g x‖ ≤ 1 := by simpa using hg.2.2.2 0 (by decide) x hx0
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hx0.le, div_eq_mul_inv]
    have hb := norm_besselK_real_exp t (hX.trans h.1.le)
    have hv : x⁻¹ ≤ X⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hx h.1.le
    refine (mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hg1).trans hb)
      hv (by positivity) (by positivity)).trans_eq ?_
    rw [Real.exp_sub, Real.exp_neg]
    ring
  · have hm := setIntegral_mono_set hi
      (Eventually.of_forall fun x ↦ show 0 ≤ Real.exp 1 * X⁻¹ * Real.exp (-x) by positivity)
      (Eventually.of_forall fun _ h ↦ hsub h)
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8 * Real.exp (Real.pi * t))).trans_eq ?_
    rw [integral_const_mul, integral_exp_neg_Ioi, sub_eq_add_neg, Real.exp_add, Real.exp_add]
    ring

#print axioms norm_checkK_exp

open BesselPort214.Ord.T17Paper

private theorem exp_weight {X t w : ℝ} (hx0 : 0 < X) (hw : 0 < w)
    (hr : Real.pi * t ≤ X + Real.log (2 * X * w)) :
    8 * Real.exp (1 + Real.pi * t - X) * X⁻¹ ≤ 16 * Real.exp 1 * w := by
  have hle : Real.exp (1 + Real.pi * t - X) ≤ Real.exp 1 * (2 * X * w) := by
    calc
      _ ≤ Real.exp (1 + Real.log (2 * X * w)) := Real.exp_le_exp.mpr (by
        linarith only [hr])
      _ = _ := by rw [Real.exp_add, Real.exp_log (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
    (by norm_num : (0 : ℝ) ≤ 8)) (inv_nonneg.mpr hx0.le)).trans_eq ?_
  field_simp
  ring

/-- Explicit T17 estimate, including the logarithmic extension below X = πt. -/
theorem k_log {X Y t : ℝ} {f : ℝ → ℂ} (hy : 0 < Y) (hx : 1 ≤ X)
    (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 0 ≤ t)
    (hr : Real.pi * t ≤ X + Real.log (2 * X * ((1 + |Real.log Y|) / (1 + Y)))) :
    ‖BesselPort214.Ord.T17Paper.formula 0 true f t‖ ≤
      16 * Real.exp 1 * ((1 + |Real.log Y|) / (1 + Y)) := by
  have hx0 := zero_lt_one.trans_le hx
  rw [formula_zero]
  change ‖checkK f t‖ ≤ _
  rw [← extend_K f]
  refine (norm_checkK_exp hx (hf.extend24 hx0) ht).trans ?_
  exact exp_weight hx0 (by positivity) hr

/-- Throughout the large-X part of the middle range, no upper bound on t is needed. -/
theorem k_large {X Y t : ℝ} {f : ℝ → ℂ} (hy : 0 < Y) (hxy : Y ≤ X)
    (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 1 ≤ t) (hr : Real.pi * t ≤ X) :
    ‖BesselPort214.Ord.T17Paper.formula 0 true f t‖ ≤
      16 * Real.exp 1 * ((1 + |Real.log Y|) / (1 + Y)) := by
  have hx : 1 ≤ X := le_trans (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi)
    ((le_mul_of_one_le_right Real.pi_pos.le ht).trans hr)
  apply k_log hy hx hf (zero_le_one.trans ht)
  refine hr.trans (le_add_of_nonneg_right (Real.log_nonneg ?_))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith only [hx, hxy, mul_nonneg (hy.trans_le hxy).le (abs_nonneg (Real.log Y))]

#print axioms k_log
#print axioms k_large

/-- With small t included, the same large-X region has a single absolute constant. -/
theorem k_large_all {X Y t : ℝ} {f : ℝ → ℂ} (hy : 0 < Y) (hxy : Y ≤ X)
    (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 0 < t) (hr : Real.pi * t ≤ X) :
    ‖BesselPort214.Ord.T17Paper.formula 0 true f t‖ ≤
      max (16 * Real.exp 1) (16 * Real.cosh (Real.pi * 1) * Real.log 8) *
        ((1 + |Real.log Y|) / (1 + Y)) := by
  rcases le_total 1 t with h | h
  · exact (k_large hy hxy hf h hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (Bounds.k_local hy hxy hf ht h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms k_large_all

/-- Uniform on the union of the large-X and logarithmically enlarged regions. -/
theorem k_middle {X Y t : ℝ} {f : ℝ → ℂ} (hy : 0 < Y) (hxy : Y ≤ X)
    (hf : BesselPort214.Ord.T17Paper.Test X Y f) (ht : 1 ≤ t)
    (hr : Real.pi * t ≤ max X (X + Real.log (2 * X * ((1 + |Real.log Y|) / (1 + Y))))) :
    ‖BesselPort214.Ord.T17Paper.formula 0 true f t‖ ≤
      max (16 * Real.exp 1) (16 * Real.exp 1 * Real.log 8) *
        ((1 + |Real.log Y|) / (1 + Y)) := by
  rcases le_max_iff.mp hr with h | h
  · exact (k_large hy hxy hf ht h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rcases le_total 1 X with hx | hx
  · exact (k_log hy hx hf (zero_le_one.trans ht) h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hx0 := hy.trans_le hxy
  have hl : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hc := (cosh_pi_le (zero_le_one.trans ht)).trans
    (Real.exp_le_exp.mpr (show Real.pi * t ≤ 1 + Real.pi * t - X by linarith only [hx]))
  have he := exp_weight hx0 (by positivity) h
  rw [formula_zero]
  change ‖checkK f t‖ ≤ _
  rw [← extend_K f]
  refine (Bounds.inv_checkK hx0 (hf.extend24 hx0) t).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 8))
    (mul_nonneg (inv_nonneg.mpr hx0.le) hl)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right he hl).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The K branch of Middle may be restricted to the strict complement of k_middle. -/
theorem middle_iff : Bounds.Middle ↔
    ∃ C L : ℝ, ∀ (b : Bool) (X Y : ℝ), 0 < X → 0 < Y → C * Y < X →
      ∀ f : ℝ → ℂ, BesselPort214.Ord.T17Paper.Test X Y f →
        ∀ t : ℝ, 0 < t → (b = true → 1 < t) → t ≤ 16 * max X (X / Y) →
          (b = true → max X (X + Real.log (2 * X * ((1 + |Real.log Y|) / (1 + Y)))) <
            Real.pi * t) →
          ‖BesselPort214.Ord.T17Paper.formula 0 b f t‖ ≤ L * ((1 + |Real.log Y|) / (1 + Y)) := by
  constructor
  · rintro ⟨C, L, h⟩
    exact ⟨C, L, fun b X Y hx hy e f hf t ht hs hu _ ↦ h b X Y hx hy e f hf t ht hs hu⟩
  rintro ⟨C, L, h⟩
  let D := max (16 * Real.exp 1) (16 * Real.exp 1 * Real.log 8)
  refine ⟨max C 1, max L D, ?_⟩
  intro b X Y hx hy e f hf t ht hs hu
  have hC := (mul_le_mul_of_nonneg_right (le_max_left C 1) hy.le).trans_lt e
  by_cases r : b = true → max X (X + Real.log (2 * X * ((1 + |Real.log Y|) / (1 + Y)))) <
      Real.pi * t
  · exact (h b X Y hx hy hC f hf t ht hs hu r).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  push Not at r
  obtain ⟨rfl, hr⟩ := r
  have hxy := ((mul_le_mul_of_nonneg_right (le_max_right C 1) hy.le).trans_lt e).le
  rw [one_mul] at hxy
  exact (k_middle hy hxy hf (hs rfl).le hr).trans
    (mul_le_mul_of_nonneg_right (le_max_right L D) (by positivity))

#print axioms k_middle
#print axioms middle_iff

/-- Isolate the remaining K range for the K input of R12.Review. -/
theorem printed2_true_iff : Audit235.Printed2 true ↔
    ∃ C L : ℝ, ∀ X Y : ℝ, 0 < X → 0 < Y → C * Y < X →
      ∀ f : ℝ → ℂ, BesselPort214.Ord.T17Paper.Test X Y f →
        ∀ t : ℝ, 1 < t → t ≤ 16 * max X (X / Y) →
          max X (X + Real.log (2 * X * ((1 + |Real.log Y|) / (1 + Y)))) < Real.pi * t →
          ‖BesselPort214.Ord.T17Paper.formula 0 true f t‖ ≤
            L * ((1 + |Real.log Y|) / (1 + Y)) := by
  constructor
  · rintro ⟨C, L, h⟩
    exact ⟨C, L, fun X Y hx hy e f hf t ht _ _ ↦
      h X Y hx hy e f hf t (zero_lt_one.trans ht)⟩
  rintro ⟨C, L, h⟩
  let D := max (16 * Real.exp 1) (16 * Real.exp 1 * Real.log 8)
  refine Bounds.k_iff.mpr ⟨max C 1, max (max L D) 52000, 1, ?_⟩
  intro X Y hx hy e f hf t _ ht
  have hxy := ((mul_le_mul_of_nonneg_right (le_max_right C 1) hy.le).trans_lt e).le
  rw [one_mul] at hxy
  rcases lt_or_ge (16 * max X (X / Y)) t with hu | hu
  · have htail : 16 * max X 1 < t :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (max_le_max le_rfl ((one_le_div hy).mpr hxy)) (by norm_num)) hu
    exact ((I26.kernels_tail_true hy hxy hf htail).trans (Bounds.decay hy hxy hu)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left (max L D) 52000) (by positivity))
  rcases lt_or_ge (max X (X + Real.log (2 * X * ((1 + |Real.log Y|) / (1 + Y)))))
      (Real.pi * t) with hr | hr
  · have hC := (mul_le_mul_of_nonneg_right (le_max_left C 1) hy.le).trans_lt e
    exact (h X Y hx hy hC f hf t ht hu hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (k_middle hy hxy hf ht.le hr).trans
      (mul_le_mul_of_nonneg_right (le_max_right L D) (by positivity))

#print axioms printed2_true_iff
end J18
end R13
end GoldbachBelowTwo.Hydra051.Independent
