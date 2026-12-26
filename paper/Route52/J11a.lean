import Wider51
import Route52.L11

/-! The unmarked part of the pooled sieve.

The early quadratic test minorizes the ordinary rough indicator. The logarithms
of missing extensions recover part of the loss from truncating the Euler
product. Only early coefficients enter the distribution estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.J11a
open Finset Real Filter Sift Separated G19 Y05 Z13

variable {N D : ℕ}

private theorem rate (he : Even N) {q : ℕ} (hq : q ∈ early N) :
    0 < a q ∧ a q < 1 := by
  obtain ⟨hp,hnd⟩ := mem_filter.mp hq
  have h : (2 : ℝ) < q := by
    exact_mod_cast (mem_filter.mp hp).2.two_le.lt_of_ne
      (fun e => hnd (e ▸ even_iff_two_dvd.mp he))
  unfold a
  exact ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- The full support cancels the ordinary Euler product exactly. -/
theorem full_mass (hn : threshold ≤ N) (he : Even N) :
    G (early N).powerset * Q11.density (small N ordinary) = 1 := by
  have eq : small N ordinary = early N := R55.small_eq hn
  rw [eq, G, mass, Q11.density]
  unfold g
  rw [← prod_one_add, ← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  change (1 + a p / (1 - a p)) * (1 - a p) = 1
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.mpr (rate he hp).2).ne']
  ring

/-- Truncation gives a one-sided comparison, without a tail hypothesis. -/
theorem mass_density_le (hn : threshold ≤ N) (he : Even N) (D : ℕ) :
    G (support N D) * Q11.density (small N ordinary) ≤ 1 := by
  refine le_trans ?_ (full_mass hn he).le
  refine mul_le_mul_of_nonneg_right ?_ (positive_density he ordinary).le
  have hs : support N D ⊆ (early N).powerset :=
    fun _ h => mem_powerset.mpr (mem_filter.mp h).2
  exact sum_le_sum_of_subset_of_nonneg hs fun _ h _ =>
    (g_pos fun _ hp => rate he (mem_powerset.mp h hp)).le

theorem unit_mass_lower (hn : threshold ≤ N) (he : Even N) (hD : 1 ≤ D) :
    Weighted.x N * Q11.density (small N ordinary) ≤ Reserve51.unitMass N D := by
  rw [Reserve51.unitMass, le_div_iff₀ (I11.mass_positive he hD), mul_assoc,
    mul_comm (Q11.density _)]
  exact (mul_le_mul_of_nonneg_left (mass_density_le hn he D)
    (show 0 ≤ Weighted.x N from Nat.cast_nonneg _)).trans_eq (mul_one _)

/-- A normalized early test alone suffices. A hit gives nonpositive charge
and a surviving complement receives exactly eighteen units. -/
theorem early_minorant (hn : threshold ≤ N) (hD : 1 ≤ D)
    {w : Weights} (hw : w ∅ = 1) :
    earlyForm N D w (Weighted.logAP N) ≤
      18 * ∑ p ∈ V20.survivors N, log p := by
  rw [← I02.early_eq, R55.survivors_eq hn, K05.base, sum_filter, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hl := log_nonneg
    (by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_le : (1 : ℝ) ≤ p)
  split
  next h =>
    have hb : p ∈ K05.base N (Cut.low N) := mem_filter.mpr ⟨hp,h⟩
    have hit : earlyCharge N p = 18 := by
      rw [earlyCharge, sum_eq_zero fun q hq =>
        show Band.indicator q (N-p) = 0 from ite_eq_right (h q hq)]
      ring
    rw [hit, G02.test_of_base hb hD hw]
    exact le_of_eq (by ring)
  next h =>
    push Not at h
    obtain ⟨q,hq,hit⟩ := h
    have hh := single_le_sum (f := fun r => Band.indicator r (N-p))
      (fun r _ => by unfold Band.indicator; split <;> norm_num) hq
    rw [show Band.indicator q (N-p) = 1 from ite_eq_left hit] at hh
    rw [mul_zero]
    have hc : earlyCharge N p ≤ 0 := by unfold earlyCharge; linarith only [hh]
    exact mul_nonpos_of_nonneg_of_nonpos hl (mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _))

theorem rough_eq (hn : threshold ≤ N) :
    sumAP N (small N ordinary) (fun _ => 1) = ((V20.survivors N).card : ℝ) := by
  rw [R55.small_eq hn, R55.survivors_eq hn, K05.sumAP_eq_base]

theorem log_sum_le (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, log p) ≤ log N * sumAP N (small N ordinary) (fun _ => 1) := by
  rw [rough_eq hn, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hlt,hpr⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
  exact log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (mem_range.mp hlt).le)

/-- Only the discrepancy for the early coefficients is needed. -/
def discrepancy (N : ℕ) :=
  ∑ q ∈ Icc 1 (limit N), earlyC N (radius N) (Diagonal51.w N) q *
    (Weighted.logAP N q - Separated.density N q)

theorem finite_lower (hn : threshold ≤ N) (he : Even N) :
    14.50782 * Reserve51.unitMass N (radius N) + discrepancy N ≤
      18 * ∑ p ∈ V20.survivors N, log p := by
  have h := early_minorant hn (I05.radius_pos hn)
    (w := Diagonal51.w N) (G19.weights_empty he (I05.radius_pos hn))
  unfold discrepancy
  simp only [mul_sub, sum_sub_distrib, I06.coeff_sum (I05.radius_level hn)]
  linarith only [h, Reserve51.early hn he]

theorem discrepancy_bound (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    |discrepancy N| ≤ (1/10^140 + 1/10^150) * H N := by
  have hc : ∀ q ∈ Icc 1 (limit N),
      |earlyC N (radius N) (Diagonal51.w N) q| ≤ 54 * Weighted.tau q ^ 3 := by
    intro q hq
    refine (I03.earlyC_le (mem_Icc.mp hq).1 (fun _ _ => G19.weights_le he _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (by unfold Weighted.tau; positivity)
  have h₁ := abs_le.mp (I19.of_bv hn hc hb)
  have h₂ := abs_le.mp (I18.signed_transfer hn hc)
  unfold discrepancy
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2], by linarith only [h₁.2,h₂.1]⟩

/-- Restrict the unconditional larger distribution range to the early level. -/
theorem bv_eventually : ∀ᶠ N : ℕ in atTop, I19.BVSlice N := by
  filter_upwards [Wider51.eventual, eventually_ge_atTop (1 : ℕ)] with N hb hn
  have hl : limit N ≤ Wider51.capN N :=
    Nat.floor_mono (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  exact le_trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Icc_subset_Icc le_rfl hl)) (fun _ _ _ => abs_nonneg _)) hb

private theorem prime {q : ℕ} (hq : q ∈ early N) : q.Prime :=
  (mem_filter.mp (mem_filter.mp hq).1).2

private theorem gp (he : Even N) {s : Finset ℕ} (hs : s ⊆ early N) : 0 < g a s :=
  g_pos fun _ h => rate he (hs h)

private theorem low_log (hn : threshold ≤ N) : 10^30 ≤ log (Cut.low N) := by
  have h : ordinary * log N ≤ log (Cut.low N) :=
    (R51.log_z hn (show 0.01 ≤ ordinary by norm_num [ordinary])).1
  unfold ordinary at h
  linarith only [h, K15.huge hn]

private theorem log_le_low {q : ℕ} (hq : q ∈ early N) : log q ≤ log (Cut.low N) :=
  log_le_log (by exact_mod_cast (prime hq).pos)
    (by exact_mod_cast (mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1).le)

private def boundary (N D : ℕ) (q : ℕ) :=
  ∑ s ∈ F19.edge (support N D) q, g a s

/-- Inserting an excluded prime gives an omitted divisor. Summing the
logarithms of the possible inserted primes costs at most the log of that
divisor, even when several insertions give the same divisor. -/
theorem omitted_bound (he : Even N) (hD : 1 ≤ D) (hz : 1 ≤ Cut.low N) :
    (∑ q ∈ early N, log q * a q * (∑ s ∈ F19.edge (support N D) q, g a s)) ≤
      (log D + log (Cut.low N)) * (G (early N).powerset - G (support N D)) := by
  let U := ((early N).powerset \ support N D).filter fun t => modulus t ≤ Cut.low N * D
  have sub : support N D ⊆ (early N).powerset :=
    fun _ h => mem_powerset.mpr (mem_filter.mp h).2
  have us (t : Finset ℕ) (ht : t ∈ U) : t ⊆ early N :=
    mem_powerset.mp (mem_sdiff.mp (mem_filter.mp ht).1).1
  have one (q : ℕ) (hq : q ∈ early N) :
      log q * a q * (∑ s ∈ F19.edge (support N D) q, g a s) ≤
        ∑ t ∈ U with q ∈ t, log q * g a t := by
    have hl := log_nonneg (by exact_mod_cast (prime hq).one_le : (1:ℝ) ≤ q)
    rw [mul_sum]
    apply sum_le_sum_of_injOn (fun s => insert q s)
    · intro s hs t ht e
      simpa only [erase_insert ((edge_iff hq).mp hs).2.1,
        erase_insert ((edge_iff hq).mp ht).2.1] using congrArg (fun u : Finset ℕ => u.erase q) e
    · intro t ht
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      obtain ⟨hm,ho,_⟩ := (edge_iff hq).mp hs
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hq,(mem_filter.mp hm).2⟩),
        (mem_filter.mp hs).2⟩,?_⟩, mem_insert_self _ _⟩
      rw [show modulus (insert q s) = q * modulus s from prod_insert ho]
      exact Nat.mul_le_mul (mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1).le
        (Y15.mem_family.mp (mem_filter.mp hm).1).2
    · intro s hs
      obtain ⟨hm,ho,_⟩ := (edge_iff hq).mp hs
      have hq' := rate he hq
      have h : a q ≤ a q / (1-a q) := by
        rw [le_div_iff₀ (sub_pos.mpr hq'.2)]
        linarith only [sq_nonneg (a q)]
      rw [mul_assoc, g, g, prod_insert ho]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h (gp he (mem_filter.mp hm).2).le) hl
    · exact fun t ht _ => mul_nonneg hl (gp he (us t (mem_filter.mp ht).1)).le
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hz' : (1:ℝ) ≤ Cut.low N := by exact_mod_cast hz
  have hu : 0 ≤ log D + log (Cut.low N) := add_nonneg (log_nonneg hD') (log_nonneg hz')
  refine (sum_le_sum one).trans ?_
  simp only [sum_filter]
  rw [sum_comm]
  refine le_trans (b := (log D + log (Cut.low N)) * ∑ t ∈ U, g a t) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    have eq : (early N).filter (· ∈ t) = t := by
      ext p
      exact mem_filter.trans (and_iff_right_of_imp (fun h => us t ht h))
    rw [← sum_filter, eq, ← sum_mul, ← K13.log_modulus
      (mem_powerset.mpr ((us t ht).trans (filter_subset _ _)))]
    apply mul_le_mul_of_nonneg_right _ (gp he (us t ht)).le
    have hm : 0 < modulus t := prod_pos fun _ h => (prime (us t ht h)).pos
    have h := log_le_log (by exact_mod_cast hm : (0 : ℝ) < modulus t)
      (Nat.cast_le.mpr (mem_filter.mp ht).2)
    rw [Nat.cast_mul, log_mul (zero_lt_one.trans_le hz').ne' (zero_lt_one.trans_le hD').ne',
      add_comm] at h
    exact h
  · apply mul_le_mul_of_nonneg_left _ hu
    rw [G,G,mass,mass,← sum_sdiff_eq_sub sub]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ h _ =>
      (gp he (mem_powerset.mp (mem_sdiff.mp h).1)).le

private theorem reciprocal_le (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ early N, a q) ≤ 0.00000012 * log (Cut.low N) := by
  have hl := K15.huge hn
  have hp : 0 < log N := by linarith
  have hd : 1 / log N ≤ Q11.density (early N) := by
    rw [show early N = small N ordinary from (R55.small_eq hn).symm]
    refine le_trans ?_ (Dilate.density hn he)
    exact div_le_div_of_nonneg_right (by linarith only [Sector.cn N]) hp.le
  have h : (∑ q ∈ early N, a q) ≤ log (log N) := by
    rw [← neg_le_neg_iff, ← log_inv, ← one_div, log_le_iff_le_exp (by positivity),
      ← sum_neg_distrib, exp_sum]
    refine hd.trans (prod_le_prod₀ (fun p hq => sub_nonneg.mpr (rate he hq).2.le) ?_)
    intro p _
    change 1 - a p ≤ exp (-a p)
    rw [sub_eq_add_neg, add_comm]
    exact add_one_le_exp _
  have hx := log_le_sub_one_of_pos (show (0 : ℝ) < log N / 10^9 by positivity)
  rw [log_div hp.ne' (by positivity), log_pow] at hx
  norm_num only [Nat.cast_ofNat] at hx
  have hu : ordinary * log N ≤ log (Cut.low N) :=
    (R51.log_z hn (show 0.01 ≤ ordinary by norm_num [ordinary])).1
  unfold ordinary at hu
  linarith only [h,hx,hu,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

/-- Discount a boundary crossing by a fraction of its logarithmic width.
The quadratic remaining after factoring the square is bounded at its vertex. -/
private theorem discounted_edge (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hr : 2.35 * log (Cut.low N) ≤ log D) {q : ℕ} (hq : q ∈ early N) :
    let L := log (Cut.low N)
    let y := log q / L
    (1 - 0.24*y) * boundary N D q ≤
      (0.1025*y + 0.080117*y^2 + 15/L) * G (support N D) := by
  intro L y
  have hl : 10^8 ≤ log (Cut.low N) := by linarith only [low_log hn]
  have hL : 0 < L := by unfold L; linarith
  have hy : 0 ≤ y :=
    div_nonneg (log_nonneg (by exact_mod_cast (prime hq).one_le)) hL.le
  have hy' : y ≤ 1 := (div_le_one hL).mpr (log_le_low hq)
  have hu : boundary N D q ≤
      (0.1025*y + 0.0988*y^2 + 0.0385*y^3 + 15/L) * G (support N D) := by
    have ht := L11.tail_bound he hd hl hr hy (show y ≤ 1.35 by linarith)
    rw [L11.profile, ite_eq_left hy'] at ht
    refine le_trans ?_ ht
    rw [show y * log (Cut.low N) = log q from div_mul_cancel₀ _ hL.ne']
    apply sum_le_sum_of_subset_of_nonneg
    · intro s hs
      obtain ⟨hm,_,hc⟩ := (edge_iff hq).mp hs
      have h₁ : (0:ℝ) < D := by exact_mod_cast (show 0 < D from hd)
      have h₂ : 0 < modulus s := prod_pos fun _ h => (prime ((mem_filter.mp hm).2 h)).pos
      have h₃ := log_lt_log h₁ (Nat.cast_lt.mpr hc)
      rw [Nat.cast_mul, log_mul (by exact_mod_cast (prime hq).ne_zero)
        (by exact_mod_cast h₂.ne')] at h₃
      exact mem_filter.mpr ⟨hm, sub_lt_iff_lt_add.mpr h₃⟩
    · exact fun _ h _ => (gp he (mem_filter.mp (mem_filter.mp h).1).2).le
  refine (mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-0.24*y by linarith)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (I11.mass_positive he hd).le
  linarith only [mul_nonneg (sq_nonneg y) (sq_nonneg (y-3697/4620)),
    sq_nonneg y, mul_nonneg hy
    (show (0:ℝ) ≤ 15/L by positivity)]

private theorem discounted_sum (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hr : 2.35 * log (Cut.low N) ≤ log D) :
    let L := log (Cut.low N)
    deficit N D * G (support N D) -
      0.24 * (∑ q ∈ early N, log q * a q * boundary N D q) / L ≤
        0.142565 * G (support N D) := by
  intro L
  have hL : 10^30 ≤ L := low_log hn
  have hpos : 0 < L := by linarith
  have hz : 3 ≤ Cut.low N := R51.three_le_z hn (by norm_num [ordinary])
  have h₁ : (∑ p ∈ early N, log p * a p) / L ≤ 1.000001 := by
    rw [div_le_iff₀ hpos]
    have h : (∑ p ∈ early N, log p * a p) ≤ L + 4.78 := I16.early_log_le (by omega)
    linarith only [h,hL]
  have h₂ : (∑ p ∈ early N, (log p)^2 * a p) / L^2 ≤ 0.500001 := by
    rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    exact (I15.second_at_low hn).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L))
  have h₃ : (∑ p ∈ early N, a p) / L ≤ 0.00000012 :=
    (div_le_iff₀ hpos).mpr (reciprocal_le hn he)
  rw [I11.deficit_mul_mass he hd, mul_sum, sum_div, ← sum_sub_distrib]
  calc
    _ ≤ (∑ p ∈ early N, (0.1025 * (log p * a p / L) +
        0.080117 * ((log p)^2 * a p / L^2) + 15 * (a p / L))) * G (support N D) := by
      rw [sum_mul]
      refine sum_le_sum fun p hp => ?_
      have h := mul_le_mul_of_nonneg_left (discounted_edge hn he hd hr hp) (rate he hp).1.le
      unfold boundary at *
      unfold L
      convert h using 1 <;> ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (I11.mass_positive he hd).le
      simp only [sum_add_distrib, ← mul_sum, ← sum_div]
      linarith only [h₁,h₂,h₃]

/-- Keeping the omitted mass improves the factor 0.80599 from the
deficit alone. The upper scale ensures that one insertion costs at most
3.356 sieve logarithms. -/
theorem improved_factor (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hr : 2.35 * log (Cut.low N) ≤ log D) (hu : log D ≤ 2.356 * log (Cut.low N)) :
    0.857435 * G (support N D) ≤ (1 - deficit N D) * G (early N).powerset := by
  have hz : 3 ≤ Cut.low N := R51.three_le_z hn (by norm_num [ordinary])
  have hL : 0 < log (Cut.low N) := by linarith only [low_log hn]
  have hsub : support N D ⊆ (early N).powerset :=
    fun _ h => mem_powerset.mpr (mem_filter.mp h).2
  have hm : 0 ≤ G (early N).powerset - G (support N D) :=
    sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg hsub fun _ ht _ =>
      (gp he (mem_powerset.mp ht)).le)
  have hd₀ := discounted_sum hn he hd hr
  have ho : 0.24 * (∑ q ∈ early N, log q * a q * boundary N D q) / log (Cut.low N) ≤
      0.80544 * (G (early N).powerset - G (support N D)) := by
    rw [div_le_iff₀ hL]
    unfold boundary
    linarith only [omitted_bound he hd (show 1 ≤ Cut.low N by omega),
      mul_le_mul_of_nonneg_right hu hm]
  have hc : 0.80544 ≤ 1 - deficit N D := by
    linarith only [I11.deficit_bound hn he hd hr]
  linarith only [hd₀,ho,mul_le_mul_of_nonneg_right hc hm]

/-- The early main term retains at least 85.7435 percent of the
untruncated eighteen-unit Euler product. -/
theorem early_density_lower (hn : threshold ≤ N) (he : Even N) :
    15.43383 * (Weighted.x N * Q11.density (small N ordinary)) ≤
      earlyForm N (radius N) (Diagonal51.w N) (Separated.density N) := by
  obtain ⟨hd,hr⟩ := I11.radius_scale hn
  have hu : log (radius N) ≤ 2.356 * log (Cut.low N) := by
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from zero_lt_one.trans (above hn))
    have hl : ordinary * log N ≤ log (Cut.low N) :=
      (R51.log_z hn (show 0.01 ≤ ordinary by norm_num [ordinary])).1
    have h := log_le_log (by exact_mod_cast (show 0 < radius N from hd) : (0 : ℝ) < radius N)
      (show (radius N : ℝ) ≤ (N:ℝ)^(0.205:ℝ) from Nat.floor_le (by positivity))
    rw [log_rpow hN] at h
    unfold ordinary at hl
    linarith only [h,hl,K15.huge hn]
  have h := mul_le_mul_of_nonneg_right (improved_factor hn he hd hr hu)
    (positive_density he ordinary).le
  rw [mul_assoc (1-deficit _ _), full_mass hn he, mul_one] at h
  unfold Diagonal51.w
  rw [I08.earlyForm_eq he hd,div_mul_eq_mul_div,le_div_iff₀ (I11.mass_positive he hd)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ Weighted.x N from Nat.cast_nonneg _)]

/-- The finite signed discrepancy occurs only once and concerns no late forms. -/
theorem log_rough_lower (hn : threshold ≤ N) (he : Even N) :
    15.43383 * (Weighted.x N * Q11.density (small N ordinary)) + discrepancy N ≤
      18 * ∑ p ∈ V20.survivors N, log p := by
  have h := early_minorant hn (I05.radius_pos hn)
    (w := Diagonal51.w N) (G19.weights_empty he (I05.radius_pos hn))
  unfold discrepancy
  simp only [mul_sub, sum_sub_distrib, I06.coeff_sum (I05.radius_level hn)]
  linarith only [h,early_density_lower hn he]

/-- A finite estimate in units of the actual Euler product. -/
theorem rough_density_lower (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    15.43383 * (Weighted.x N * Q11.density (small N ordinary)) -
      (1/10^140 + 1/10^150) * H N ≤
      18 * log N * sumAP N (small N ordinary) (fun _ => 1) := by
  linarith only [log_rough_lower hn he, log_sum_le hn,
    (abs_le.mp (discrepancy_bound hn he hb)).1]

private theorem x_lower (hn : threshold ≤ N) :
    0.999999999999 * N ≤ Weighted.x N := by
  have hn' : 2 ≤ N := above hn
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Weighted.x, Nat.cast_sub hn', Nat.cast_ofNat]
  linarith only [K15.huge hn, log_le_sub_one_of_pos hN]

/-- A relative lower bound in the ordinary sieve normalization. This keeps
the actual Euler product available for sharper estimates of its size. -/
theorem rough_euler_lower (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    0.85743499999 * ((N : ℝ) / log N) * Q11.density (small N ordinary) <
      sumAP N (small N ordinary) (fun _ => 1) := by
  have hL : 1 ≤ log N := by linarith only [K15.huge hn]
  have hl := zero_lt_one.trans_le hL
  have hH := P13.hpos (above hn)
  have hh : 11.361 * H N * log N ≤ Q11.density (small N ordinary) * N := by
    have h := mul_le_mul_of_nonneg_right (Dilate.density hn he) (Nat.cast_nonneg (α := ℝ) N)
    refine le_trans (le_of_eq ?_) h
    unfold H
    field_simp
    ring
  have hx := mul_le_mul_of_nonneg_right (x_lower hn) (positive_density he ordinary).le
  apply lt_of_mul_lt_mul_left _ hl.le
  rw [show log N * (0.85743499999 * ((N : ℝ) / log N) * Q11.density (small N ordinary)) =
    0.85743499999 * N * Q11.density (small N ordinary) by field_simp]
  linarith only [rough_density_lower hn he hb, hx, hh, hH, mul_le_mul_of_nonneg_left hL hH.le]

theorem rough_euler_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    0.85743499999 * ((N : ℝ) / log N) * Q11.density (small N ordinary) <
      sumAP N (small N ordinary) (fun _ => 1) := by
  filter_upwards [bv_eventually, eventually_ge_atTop threshold] with N hb hn he
  exact rough_euler_lower hn he hb

/-- Conversion of any density lower bound to the unmarked rough count. -/
theorem rough_of_density (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N)
    {c : ℝ} (hd : c * CN N / log N ≤ Q11.density (small N ordinary)) :
    (0.999999999999 * 0.857435 * c - 1/10^140) * H N ≤
      sumAP N (small N ordinary) (fun _ => 1) := by
  have hL : 1 ≤ log N := by linarith only [K15.huge hn]
  have hH := P13.hpos (above hn)
  have hx := mul_le_mul hd (x_lower hn)
    (by positivity) (positive_density he ordinary).le
  have hid : c * CN N / log N * (0.999999999999 * N) =
      0.999999999999 * c * H N * log N := by
    have hl := zero_lt_one.trans_le hL
    unfold H
    field_simp
  rw [hid] at hx
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hL)
  linarith only [rough_density_lower hn he hb, hx, hH,
    mul_le_mul_of_nonneg_right hL hH.le]

/-- A positive finite bound requiring only the ordinary reduced BV slice. -/
theorem rough_lower (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    9.74131903 * H N < sumAP N (small N ordinary) (fun _ => 1) := by
  refine lt_of_lt_of_le ?_ (rough_of_density hn he hb (Dilate.density hn he))
  exact mul_lt_mul_of_pos_right (by norm_num) (P13.hpos (above hn))

/-- The unweighted ordinary sum itself, with no distribution hypothesis. -/
theorem rough_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    9.74131903 * H N < sumAP N (small N ordinary) (fun _ => 1) := by
  filter_upwards [bv_eventually, eventually_ge_atTop threshold] with N hb hn he
  exact rough_lower hn he hb

theorem survivors_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    9.74131903 * H N < ((V20.survivors N).card : ℝ) := by
  filter_upwards [rough_eventually, eventually_ge_atTop threshold] with N h hn he
  rw [← rough_eq hn]
  exact h he

/-- Only the eighteen-unit term of the pooled identity is estimated here. -/
theorem raw_eventually : ∀ᶠ N : ℕ in atTop, Even N →
    175.3437425 * H N < 18 * sumAP N (small N ordinary) (fun _ => 1) := by
  filter_upwards [rough_eventually, eventually_ge_atTop threshold] with N h hn he
  linarith only [h he, P13.hpos (above hn)]

end Article169.J11a
