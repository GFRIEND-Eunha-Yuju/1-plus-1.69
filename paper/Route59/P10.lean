import Route59.Base59

/-! Use the full singleton level on the first band. Interpolate the product of the
logarithmic credit and the lower sieve function on the three intervals of BN05.
The absolute progression error is summed once, before any subdivision. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 5000000
open scoped Classical

namespace Article169.BP10
open Finset Real Sift Kernel53 Ideal53 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BE04.inner from Route56.E04
open private Article169.BE11.band_error Article169.BE11.parameter from Route56.E11
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.BN05.tile Article169.BN05.tile_lower Article169.BN05.tile_band
  Article169.BN05.edge Article169.BN05.width Article169.BN05.endpoints
  Article169.BN05.gap Article169.BN05.spanQ Article169.BN05.gap_bounds from Route58.N05
attribute [local irreducible] Mertens52.eps
variable {N r i : ℕ}

private def arg (x : ℝ) := (0.499899 - x) * 11.49
private def lower (x : ℝ) := buchstabf cBuchstab (arg x) - 25000 * Mertens52.eps

/-- Continue the integral past 14/3 using the lower bound for the delayed integrand. -/
private theorem advance {s t : ℝ} (hs : 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 5) :
    s * buchstabf cBuchstab s + (t-s) *
      (3.562144 * (1 + (81 * (t-4)^2 - 36 * (t-4)^3) / 343) / (t-1)) ≤
      t * buchstabf cBuchstab t := by
  have h : 3.562144 * (1 + (81 * (t-4)^2 - 36 * (t-4)^3) / 343) / (t-1) ≤
      buchstabF cBuchstab (t-1) := by
    rw [buchstabF_eq_on_3_5 _ (by linarith) (by linarith), div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have hi := Article169.BE04.inner (show 2 ≤ t-1-1 by linarith)
    rw [show t-1-1-2 = t-4 by ring] at hi
    have hp : 0 ≤ 81 * (t-4)^2 - 36 * (t-4)^3 := by
      linarith only [mul_nonneg (sq_nonneg (t-4)) (show 0 ≤ 81-36*(t-4) by linarith)]
    exact mul_le_mul Article169.BG08.constant_lower (add_le_add le_rfl hi)
      (by positivity) cBuchstab_pos.le
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hst))).trans
    (buchstabf_sandwich cBuchstab_pos (by linarith) hst).1

private theorem left_nodes : 0.996367 ≤ lower (100/1149) ∧ 0.995805 ≤ lower 0.093 := by
  have h₁ := advance (s := 14/3) (t := 4.67526951) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := advance (s := 4.67526951) (t := 4.74383951) (by norm_num) (by norm_num) (by norm_num)
  unfold lower
  rw [show arg (100/1149) = 4.74383951 by norm_num [arg],
    show arg 0.093 = 4.67526951 by norm_num [arg]]
  constructor <;> linarith only [BE04.buchstab_lower,h₁,h₂,Positive54.eps_small]

private theorem third_node : 0.995055 ≤ lower 0.099 := by
  have hl : 1.28269049 ≤ log (4.60632951-1) := by
    let x : ℝ := 0.60632951 / 6.60632951
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x]) (by norm_num [x]) 5
    rw [show (1+x)/(1-x) = (4.60632951-1)/3 by norm_num [x],
      log_div (by norm_num) (by norm_num)] at h
    norm_num [sum_range_succ,x] at h
    linarith only [h,log_three_gt_d9]
  have h := mul_le_mul Article169.BG08.constant_lower
    (add_le_add_left hl ((60 * (4.60632951-4)^3 - 27 * (4.60632951-4)^4) / 2401))
    (by norm_num) cBuchstab_pos.le
  rw [lower,show arg 0.099 = 4.60632951 by norm_num [arg]]
  linarith only [h,BN10.corrected (s := 4.60632951) (by norm_num) (by norm_num),
    Positive54.eps_small]

private theorem last_node (hn : threshold ≤ N) : 0.99415057 ≤ lower 0.105 := by
  have h := BN10.factor_lower hn
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,Article169.BE11.parameter hn] at h
  rwa [lower,show arg 0.105 = 4.53738951 by norm_num [arg]]

/-- The numerator s f(s) is concave. Both removing the positive denominator and
multiplying by the increasing anchor credit preserve this lower chord. -/
private theorem chord {l u x L U v m : ℝ} (hl : 0 ≤ l) (hu : u ≤ 0.105)
    (hlu : l < u) (hx : l ≤ x) (hx' : x ≤ u) (hLU : U ≤ L)
    (hL : L ≤ lower l) (hU : U ≤ lower u)
    (hv : v + m*l ≤ (0.178+l)*L) (hw : v + m*u ≤ (0.178+u)*U) :
    v + m*x ≤ (0.178+x) * lower x := by
  have ha : 2 ≤ arg u := by unfold arg; linarith
  have hb : arg u ≤ arg x := by unfold arg; linarith
  have hc : arg x ≤ arg l := by unfold arg; linarith
  have h₁ := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos ha hb).1
    (sub_nonneg.mpr hx)
  have h₂ := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos (ha.trans hb) hc).2
    (sub_nonneg.mpr hx')
  have hz := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')) (sub_nonneg.mpr hLU)
  have hf : (u-x)*L + (x-l)*U ≤ (u-l)*lower x := by
    apply le_of_mul_le_mul_left _ (show 0 < arg x by linarith)
    have h₃ := mul_le_mul_of_nonneg_left hL
      (mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ arg l by linarith))
    have h₄ := mul_le_mul_of_nonneg_left hU
      (mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ arg u by linarith))
    unfold lower at h₃ h₄ ⊢
    unfold arg at h₁ h₂ h₃ h₄ ⊢
    linarith only [h₁,h₂,h₃,h₄,hz]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlu)
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ 0.178+x by linarith),hz,
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hx'),
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hx)]

/-- The radius is N^0.499899/r, with no rounding to a band endpoint. -/
theorem full_factor (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0) :
    buchstabf cBuchstab ((0.499899 - V04.size N r) * 11.49) - 25000 * Mertens52.eps ≤
      Kernel53.factor false N ordinary (BL18.radius N r) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hr' : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hl := log_pos hN
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  have hp : 0 < arg (V04.size N r) := by unfold arg; linarith only [(BM19.band_size hr).2]
  have hs : arg (V04.size N r) ≤
      log (Kernel53.level N ordinary (BL18.radius N r)) / log (Core53.z N ordinary) := by
    rw [le_div_iff₀ (log_pos hz)]
    refine le_trans ?_ (log_le_log (show 0 < BL18.radius N r by unfold BL18.radius; positivity)
      (le_max_right _ _))
    rw [BL18.radius,log_div (by positivity) hr'.ne',Core53.z,log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    unfold arg V04.size ordinary
    exact le_of_eq (by field_simp; ring)
  exact sub_le_sub (buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr (hp.trans_le hs)) hs) le_rfl

private def term (N r : ℕ) :=
  (0.178 + V04.size N r) * Kernel53.factor false N ordinary (BL18.radius N r) / ((r:ℝ)-1)

/-- Integrate a lower line against the reciprocal and logarithmic prime moments. -/
private theorem interval (hn : threshold ≤ N) (hi : i < 3) {l u v m : ℝ}
    (hl : (Article169.BN05.edge i : ℝ) = l) (hu : (Article169.BN05.edge (i+1) : ℝ) = u)
    (hv : 0 ≤ v) (hm : 0 ≤ m)
    (hline : ∀ x : ℝ, l ≤ x → x ≤ u → v + m*x ≤ (0.178+x)*lower x) :
    v * ((Article169.BN05.width i:ℝ) - 2/10^9) + m * (u-l-1/10^10) ≤
      ∑ r ∈ Article169.BN05.tile N i, term N r := by
  have hi' : i < 9 := by omega
  obtain ⟨ha,hb,_⟩ := Article169.BN05.endpoints hi'
  have hlog : u-l-1/10^10 ≤
      ∑ r ∈ Article169.BN05.tile N i, V04.size N r / ((r:ℝ)-1) := by
    have h := BG03.interval_lower hn ha hb
    have hN : 0 < log N := by linarith only [K15.huge hn]
    simp_rw [V04.size,div_right_comm (log _) (log N) _]
    rw [← sum_div,le_div_iff₀ hN,← hl,← hu]
    unfold Article169.BN05.tile
    linarith only [h,K15.huge hn]
  refine (add_le_add (mul_le_mul_of_nonneg_left (Article169.BN05.tile_lower hn hi') hv)
    (mul_le_mul_of_nonneg_left hlog hm)).trans ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  have hr' := Article169.BN05.tile_band hn hi' hr
  rw [Nat.div_eq_of_lt hi] at hr'
  have hpr := (Prime55.facts hn (mem_filter.mp hr').1).1
  obtain ⟨h₁,h₂⟩ := Article169.BN05.gap_bounds hn hi' hr
  unfold Article169.BN05.gap at h₁ h₂
  unfold Article169.BN05.spanQ at h₂
  rw [Rat.cast_sub,hl,hu] at h₂
  rw [hl] at h₁
  have hx : l ≤ V04.size N r := sub_nonneg.mp h₁
  have hy : V04.size N r ≤ u := (sub_le_sub_iff_right l).mp h₂
  have hp : 0 ≤ 0.178 + V04.size N r := by
    have hh := (BM19.band_size hr').1
    unfold ordinary at hh
    linarith only [hh]
  rw [mul_one_div,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right ((hline _ hx hy).trans
    (mul_le_mul_of_nonneg_left (full_factor hn hr') hp))
    (sub_nonneg.mpr (by exact_mod_cast hpr.one_le))

private theorem partition (hn : threshold ≤ N) (f : ℕ → ℝ) :
    ∑ r ∈ J12a.band N 0, f r = (∑ r ∈ Article169.BN05.tile N 0, f r) +
      (∑ r ∈ Article169.BN05.tile N 1, f r) + ∑ r ∈ Article169.BN05.tile N 2, f r := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have mono : Monotone (fun x : ℝ => primes (Cut.z N x)) := by
    intro x y h p hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hp).1).trans_le
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h))),(mem_filter.mp hp).2⟩
  have h (i : ℕ) (hi : i < 9) := mono (Article169.BN05.endpoints hi).2.1
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  rw [BD11.band_eq hn (by decide : 0 < 16),
    show Range52.edge 0 = (Article169.BN05.edge 0:ℝ) by rfl,
    show Range52.edge (0+1) = (Article169.BN05.edge (2+1):ℝ) by
      norm_num [Range52.edge,Tables.edges,Article169.BN05.edge,List.getD]]
  simp only [Article169.BN05.tile,sum_filter]
  rw [sum_sdiff_eq_sub ((h₀.trans h₁).trans h₂),sum_sdiff_eq_sub h₀,
    sum_sdiff_eq_sub h₁,sum_sdiff_eq_sub h₂]
  ring

private theorem integrated (hn : threshold ≤ N) :
    0.05113845832 ≤ ∑ r ∈ J12a.band N 0, term N r := by
  have h₀ := interval hn (i := 0) (l := 100/1149) (u := 0.093)
    (v := 0.17957444) (m := 0.97084636) (by decide)
    (by norm_num [Article169.BN05.edge,List.getD]) (by norm_num [Article169.BN05.edge,List.getD])
    (by norm_num) (by norm_num) (fun _ hx hy => chord (by norm_num) (by norm_num)
      (by norm_num) hx hy (by norm_num) left_nodes.1 left_nodes.2 (by norm_num) (by norm_num))
  have h₁ := interval hn (i := 1) (l := 0.093) (u := 0.099)
    (v := 0.180473415) (m := 0.96118) (by decide)
    (by norm_num [Article169.BN05.edge,List.getD]) (by norm_num [Article169.BN05.edge,List.getD])
    (by norm_num) (by norm_num) (fun _ hx hy => chord (by norm_num) (by norm_num)
      (by norm_num) hx hy (by norm_num) left_nodes.2 third_node (by norm_num) (by norm_num))
  have h₂ := interval hn (i := 2) (l := 0.099) (u := 0.105)
    (v := 0.181343025) (m := 0.95239605) (by decide)
    (by norm_num [Article169.BN05.edge,List.getD]) (by norm_num [Article169.BN05.edge,List.getD])
    (by norm_num) (by norm_num) (fun _ hx hy => chord (by norm_num) (by norm_num)
      (by norm_num) hx hy (by norm_num) third_node (last_node hn) (by norm_num) (by norm_num))
  rw [partition hn]
  refine le_trans ?_ (add_le_add (add_le_add h₀ h₁) h₂)
  norm_num [Article169.BN05.width,List.getD]

/-- All three intervals use the same admissible distribution estimate. -/
theorem credit_lower (hn : threshold ≤ N) (he : Even N) :
    BE11.base N * 0.05113845832 - 0.849 * totalErr N ≤
      ∑ r ∈ J12a.band N 0, (0.178 + V04.size N r) * S14.count N r := by
  let err := fun r => |test false N r ordinary (BL18.radius N r) (realAP N) -
      price false N r ordinary (BL18.radius N r) (T09.X N)|
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f := err) hs
    (fun _ _ _ => abs_nonneg _)).trans
      (Article169.BE11.band_error hn he _ (BD19.admissible hn))
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h : 0.283 * (∑ r ∈ J12a.band N 0, err r) ≤ 0.849 * totalErr N := by
    linarith only [herr]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (integrated hn) hp) h).trans ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun r hr => ?_
  have pr := (Prime55.facts hn (hs hr)).1
  have hv : BE11.base N * term N r = (0.178 + V04.size N r) *
      price false N r ordinary (BL18.radius N r) (T09.X N) := by
    rw [term,price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,BE11.base]
    ring
  have he' : price false N r ordinary (BL18.radius N r) (T09.X N) - err r ≤
      S14.count N r := by
    rw [Prime55.count_eq]
    refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      r (BL18.radius N r)).1
    unfold err
    rw [sub_le_comm,abs_sub_comm]
    exact le_abs_self _
  obtain ⟨hl,hu⟩ := BM19.band_size hr
  unfold ordinary at hl
  rw [hv]
  have h₁ := mul_le_mul_of_nonneg_left he' (show 0 ≤ 0.178 + V04.size N r by linarith only [hl])
  have h₂ := mul_le_mul_of_nonneg_right (show 0.178 + V04.size N r ≤ 0.283 by linarith only [hu])
    (show 0 ≤ err r from abs_nonneg _)
  linarith only [h₁,h₂]

/-- The untruncated first-band bonus, including the full ordered pair debit. -/
theorem bonus_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.19771071 * H N < Base58.bonus N := by
  have h := credit_lower hn he
  have hsum : (∑ r ∈ J12a.band N 0, (0.178 + V04.size N r) * S14.count N r) =
      0.265 * J12a.bandCount N 0 +
        ∑ r ∈ J12a.band N 0, (V04.size N r - 0.087) * S14.count N r := by
    rw [Band55.count_band,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsum] at h
  rw [Base58.bonus,BM19.boosted_mass,BM01.mass hn]
  linarith only [h,AnchorPrice57.scale hn he,BN15.explicit_error hn he,
    Band55.small_error hn hb,P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → 0.19771071 * H N < Base58.bonus N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact bonus_lower hn he hb

end Article169.BP10
