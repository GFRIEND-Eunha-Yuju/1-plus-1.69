import Route58.Base58
import Route57.G03
import Route56.E04
import Route56.E11

/-! The benefit of crediting each anchor at its own logarithmic size.
The lower test is weighted before summing its absolute discrepancies. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 5000000
open scoped Classical

namespace Article169.BN10
open Finset Real Sift Tables Kernel53 Ideal53 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BE11.band_error Article169.BE11.parameter from Route56.E11
open private Article169.BE04.upper_integrand from Route56.E04
attribute [local irreducible] Mertens52.eps
variable {N : ℕ}

open MeasureTheory intervalIntegral in
/-- Integrate the first polynomial correction up to any point on the anchor panel. -/
theorem corrected {s : ℝ} (hs : 4 ≤ s) (hu : s ≤ 14/3) :
    cBuchstab * (log (s-1) + (60 * (s-4)^3 - 27 * (s-4)^4) / 2401) ≤
      s * buchstabf cBuchstab s := by
  let f := fun t : ℝ => (t-1)⁻¹ + (180 * (t-4)^2 - 108 * (t-4)^3) / 2401
  let F := fun t : ℝ => log (t-1) + (60 * (t-4)^3 - 27 * (t-4)^4) / 2401
  have hi : IntervalIntegrable f volume 4 s := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hs]
    unfold f
    have hp : Continuous (fun t : ℝ => (180 * (t-4)^2 - 108 * (t-4)^3) / 2401) := by
      fun_prop
    refine ContinuousOn.add ((continuousOn_id.sub continuousOn_const).inv₀ ?_) hp.continuousOn
    intro t ht
    show t-1 ≠ 0
    linarith only [ht.1]
  have hd : ∀ t ∈ Set.uIcc (4:ℝ) s, HasDerivAt F (f t) t := by
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have h := (hasDerivAt_id' t).sub_const 4
    have hl := ((hasDerivAt_id' t).sub_const 1).log (by
      show t-1 ≠ 0
      linarith only [ht.1])
    unfold F f
    convert hl.add ((((h.pow 3).const_mul 60).sub ((h.pow 4).const_mul 27)).div_const 2401) using 1
    ring
  have h := integral_mono_on hs (hi.const_mul cBuchstab)
    (buchstab_intervalIntegrable_shift (buchstabF_continuousOn _) (by norm_num) (by linarith))
    (fun t ht => Article169.BE04.upper_integrand ht.1 (ht.2.trans hu))
  rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt hd hi,
    ← buchstabf_integral_eq _ (by norm_num) hs,
    buchstabf_eq_on_2_4 _ (by norm_num : (2:ℝ) ≤ 4) le_rfl] at h
  unfold F at h
  linarith only [h]

/-- At the right endpoint of band zero the integral correction is still positive. -/
theorem factor_lower (hn : threshold ≤ N) :
    0.99415057 ≤ Kernel53.factor false N ordinary ((N:ℝ)^BD15.power 0) := by
  have hc : 3.5621447 ≤ cBuchstab := by
    have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57721564) 10).trans
      (exp_le_exp.mpr BD10.gamma_lower)
    unfold cBuchstab
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    norm_num [sum_range_succ, Nat.factorial]
  have hl : 1.26338902 ≤ log (4.53738951 - 1) := by
    let x : ℝ := 0.53738951 / 6.53738951
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 5
    rw [show (1+x)/(1-x) = (4.53738951-1)/3 by norm_num [x],
      log_div (by norm_num) (by norm_num)] at h
    norm_num [sum_range_succ, x] at h
    linarith only [h, log_three_gt_d9]
  have h := mul_le_mul hc
    (add_le_add_left hl ((60 * (4.53738951-4)^3 - 27 * (4.53738951-4)^4) / 2401))
    (by norm_num) cBuchstab_pos.le
  have he : 25000 * Mertens52.eps ≤ 1 / 10^10 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995))
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false, Article169.BE11.parameter hn]
  linarith only [h, he, corrected (s := 4.53738951) (by norm_num) (by norm_num)]

/-- Reciprocal mass of the gain after excluding the prime divisors of the target. -/
theorem moment (hn : threshold ≤ N) :
    0.00163944981729 ≤ ∑ r ∈ J12a.band N 0, (V04.size N r - 0.087) / ((r:ℝ)-1) := by
  have h := BG03.lower_strong hn (i := 0) (by decide)
  have hw := BL09.band_numeric hn (i := 0) (by decide)
  have he : 7 / log N ≤ 1/10^16 := by
    rw [div_le_iff₀ (by linarith only [K15.huge hn] : 0 < log N)]
    linarith only [K15.huge hn]
  rw [show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge, edges, List.getD],
    show Range52.edge 0 = 100/1149 by norm_num [Range52.edge, edges, List.getD]] at h
  rw [show (BL09.width 0 : ℝ) = 0.187682164 by norm_num [BL09.width, List.getD]] at hw
  simp_rw [V04.size, sub_div, show ∀ t : ℝ, 0.087 / t = 0.087 * (1 / t) by intro t; ring]
  rw [sum_sub_distrib, ← mul_sum]
  linarith only [h, hw, he]

/-- Lower sieve transfer for any nonnegative weight on the first band.
The maximum weight multiplies a single absolute progression error. -/
theorem weighted_lower (hn : threshold ≤ N) (he : Even N) (w : ℕ → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ r ∈ J12a.band N 0, 0 ≤ w r ∧ w r ≤ c) :
    BE11.base N * 0.99415057 * (∑ r ∈ J12a.band N 0, w r / ((r:ℝ)-1)) -
      c * (3 * totalErr N) ≤ ∑ r ∈ J12a.band N 0, w r * S14.count N r := by
  let D := fun d => if d ∈ J12a.band N 0 then (N:ℝ)^BD15.power 0 else (N:ℝ)^(0.20539:ℝ)
  have ha : Prime55.admissible N D := by
    intro d hd
    unfold D
    split
    · exact BD15.support hn (by decide) (by assumption)
    · exact Prime55.admissible_fixed hn d hd
  let err := fun d => |test false N d ordinary (D d) (realAP N) -
      price false N d ordinary (D d) (T09.X N)|
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr : (∑ r ∈ J12a.band N 0, w r * err r) ≤ c * (3 * totalErr N) := by
    have h := (sum_le_sum_of_subset_of_nonneg (f := err) hs
      (fun _ _ _ => abs_nonneg _)).trans (Article169.BE11.band_error hn he D ha)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hc)
    rw [mul_sum]
    exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (hw r hr).2 (abs_nonneg _)
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine (sub_le_sub le_rfl herr).trans ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun r hr => ?_
  have pr := (Prime55.facts hn (hs hr)).1
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (factor_lower hn) hp)
    (div_nonneg (hw r hr).1 (sub_nonneg.mpr (by exact_mod_cast pr.one_le) : 0 ≤ (r:ℝ)-1))
  refine (sub_le_sub hv le_rfl).trans ?_
  have heq : BE11.base N * Kernel53.factor false N ordinary ((N:ℝ)^BD15.power 0) *
      (w r / ((r:ℝ)-1)) = w r * price false N r ordinary (D r) (T09.X N) := by
    rw [price, Nat.totient_prime pr, Nat.cast_sub pr.one_le, Nat.cast_one, BE11.base,
      show D r = (N:ℝ)^BD15.power 0 from ite_eq_left hr]
    ring
  rw [heq, ← mul_sub, Prime55.count_eq]
  apply mul_le_mul_of_nonneg_left _ (hw r hr).1
  refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) r (D r)).1
  unfold err
  rw [sub_le_comm, abs_sub_comm]
  exact le_abs_self _

/-- The logarithmic improvement is at most 0.018 per marked prime. -/
theorem gain_explicit (hn : threshold ≤ N) (he : Even N) :
    Anchor57.mass N + BE11.base N * 0.99415057 * 0.00163944981729 -
      0.054 * totalErr N ≤ Base58.bonus N := by
  have hw (r : ℕ) (hr : r ∈ J12a.band N 0) :
      0 ≤ V04.size N r - 0.087 ∧ V04.size N r - 0.087 ≤ 0.018 := by
    obtain ⟨hl,hu⟩ := BM19.band_size hr
    unfold ordinary at hl
    constructor <;> linarith only [hl,hu]
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := weighted_lower hn he (fun r => V04.size N r - 0.087) (by norm_num : (0:ℝ) ≤ 0.018) hw
  rw [Base58.bonus, BM19.boosted_mass]
  linarith only [h, mul_le_mul_of_nonneg_left (moment hn)
    (by positivity : 0 ≤ BE11.base N * 0.99415057)]

theorem gain_sharp (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Anchor57.mass N + 0.02102900553 * H N < Base58.bonus N := by
  linarith only [gain_explicit hn he, AnchorPrice57.scale hn he, Band55.small_error hn hb,
    P13.hpos (above hn)]

theorem gain (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Anchor57.mass N + 0.02 * H N < Base58.bonus N := by
  linarith only [gain_sharp hn he hb, P13.hpos (above hn)]

/-- The same corrected factor also strengthens the unweighted anchor count. -/
theorem band0_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    2.40737421939 * H N < J12a.bandCount N 0 := by
  have hw := weighted_lower hn he (fun _ => 1) (by norm_num : (0:ℝ) ≤ 1)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩)
  simp only [one_mul] at hw
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  linarith only [hw, mul_le_mul_of_nonneg_left (BD11.band0 hn)
    (by positivity : 0 ≤ BE11.base N * 0.99415057), AnchorPrice57.scale hn he,
    Band55.small_error hn hb, P13.hpos (above hn)]

/-- Combine the improved singleton count and gain with the ordered pair debit. -/
theorem bonus_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.18445952166 * H N < Base58.bonus N := by
  have h := gain_sharp hn he hb
  rw [BM01.mass hn] at h
  linarith only [h, band0_lower hn he hb, BM15.explicit_error hn he,
    Band55.small_error hn hb, P13.hpos (above hn)]

end Article169.BN10
