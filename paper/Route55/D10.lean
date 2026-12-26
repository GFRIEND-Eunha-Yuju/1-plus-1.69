import Route55.Duo55
import Route55.L10
import Route55.L02

/-! A corrected harmonic approximation to Euler's constant and a uniform upper
bound for the two root densities and for the lower cutoffs in marked rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
open scoped Classical
namespace Article169.BD10
open Real Sift Finset Filter
variable {N n : ℕ} {c : ℝ}

/-- The trapezoidal bound for the logarithm supplies half the next harmonic term. -/
theorem gamma_correction (m : ℕ) :
    eulerMascheroniSeq m + (1 / ((m:ℝ) + 1)) / 2 ≤ eulerMascheroniConstant := by
  let f (j : ℕ) := eulerMascheroniSeq j + (1 / ((j:ℝ) + 1)) / 2
  have hmono : Monotone f := by
    refine monotone_nat_of_le_succ fun j => ?_
    have h (x : ℝ) (hx : 0 < x) :
        log (x+1) - log x ≤ 1 / x / 2 + 1 / (x+1) / 2 := by
      have h1 : 1 ≤ (x+1)/x := (one_le_div hx).mpr (by linarith)
      have ht := self_le_sinh_iff.mpr (log_nonneg h1)
      rw [sinh_log (by positivity), log_div (by positivity) hx.ne'] at ht
      refine ht.trans_eq ?_
      field_simp
      ring
    have he := h (j+1) (by positivity)
    unfold f eulerMascheroniSeq
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    simp only [one_div] at he ⊢
    linarith only [he]
  have hlim : Tendsto f atTop (nhds eulerMascheroniConstant) := by
    simpa only [zero_div, add_zero] using tendsto_eulerMascheroniSeq.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (eventually_atTop.2 ⟨m, fun j hj => hmono hj⟩)

theorem gamma_lower : 0.57721564 ≤ eulerMascheroniConstant := by
  have hh : (820159049 / 100000000 : ℚ) ≤ harmonic 2047 := by decide +kernel
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hh'
  have h := gamma_correction 2047
  rw [eulerMascheroniSeq, show (↑(2047:ℕ) : ℝ) + 1 = 2^11 by norm_num, log_pow,
    Nat.cast_ofNat] at h
  linarith only [h, hh', log_two_lt_d9]

/- Reuse the shifted Euler product estimates of BL02 before their numerical rounding. -/
open private Article169.BL02.gamma_le Article169.BL02.tilt Article169.BL02.prod_pos'
  Article169.BL02.mass_bound Article169.BL02.shifted_product Article169.BL02.prodM
  Article169.BL02.fac from Route55.L02

private theorem shifted_mertens (hn : 1 ≤ n) (hl : 10^22 ≤ log n) :
    Article169.BL02.prodM 0 n * log n ≤ 0.5614595 := by
  let a : ℝ := 1 / 10^10
  have ha : 0 < a := by unfold a; norm_num
  have hp := Article169.BL02.prod_pos' ha.le n
  have hm := Article169.BL02.prod_pos' (le_refl (0:ℝ)) n
  have hL : 0 < log n := by linarith only [hl]
  have hscale := mul_le_mul_of_nonneg_left (Article169.BL02.mass_bound n) ha.le
  have hlog := log_le_log (mul_pos ha hL) hscale
  have hg := Article169.BL02.gamma_le ((mul_pos ha hL).trans_le hscale)
  have h : 0.577215638 + log (a * log n) + log (Article169.BL02.prodM 0 n) ≤
      log (Article169.BL02.prodM a n) := by
    have hs : 11*a ≤ 0.000000002 := by unfold a; norm_num
    linear_combination gamma_lower + hlog + hg + Article169.BL02.tilt ha n + hs
  rw [← exp_le_exp, exp_add, exp_add, exp_log (mul_pos ha hL), exp_log hm, exp_log hp] at h
  have hx : 1.781072368 ≤ exp 0.577215638 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have ht : (n:ℝ)^(-a) ≤ 1 / 10^11 := by
    rw [rpow_def_of_pos (by exact_mod_cast (show 0 < n from hn)), mul_neg, exp_neg]
    have hu : 10^11 ≤ log n * a := by unfold a; linarith only [hl]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (hu.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  have hlo := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (mul_pos ha hL).le) hm.le).trans h
  have hhi := (mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) hp.le).trans
    (Article169.BL02.shifted_product ha hn)
  have hu := (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 1 - 1/10^11)).trans hhi
  unfold a at hu
  linarith only [hu]

/-- The reciprocal Euler product at a strict integer cutoff. -/
theorem mertens (hl : 10^22 ≤ log n) :
    log n ≤ 0.5614595 * ∏ p ∈ primes n, X02.factor p := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by
    intro e
    rw [e, Nat.cast_zero, log_zero] at hl
    norm_num at hl)
  have ht := shifted_mertens hn hl
  have heq : Article169.BL02.prodM 0 n = (∏ p ∈ primes n, X02.factor p)⁻¹ := by
    rw [Article169.BL02.prodM, ← prod_inv_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [Article169.BL02.fac, sub_zero, rpow_neg_one, X02.factor, inv_inv]
  have hp : 0 < ∏ p ∈ primes n, X02.factor p :=
    prod_pos fun _ h => zero_lt_one.trans_le (X02.factor_ge (mem_filter.mp h).2)
  rwa [heq, inv_mul_eq_div, div_le_iff₀ hp] at ht

/-- Full singular-series normalization, with the cutoff independent of the target. -/
theorem density_nat (hn : 0 < N) (he : Even N) (hl : 10^22 ≤ log n) :
    Q11.density ((primes n).filter fun p => ¬p ∣ N) * log n ≤ 1.12291902 * CN N := by
  have hpos : (0:ℝ) < n := by
    by_contra! h
    have h0 : (n:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, log_zero] at hl
    norm_num at hl
  have hq : 100000000 ≤ n - 1 := by
    have h : (100000001:ℝ) ≤ n := by linarith only [hl, log_le_sub_one_of_pos hpos]
    have hn' : 100000001 ≤ n := by exact_mod_cast h
    omega
  have hh := BL10.density_euler hn he hq
  rw [← Nat.primesBelow_eq_primesLE_sub_one] at hh
  change 0.99999999 * (Q11.density ((primes n).filter fun p => ¬p ∣ N) *
    (∏ p ∈ primes n, X02.factor p)) ≤ 2 * CN N at hh
  have hd : 0 ≤ Q11.density ((primes n).filter fun p => ¬p ∣ N) :=
    Q11.density_nonneg _ fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
  linarith only [mul_le_mul_of_nonneg_left (mertens hl) hd, hh, Sector.cn N]

private theorem cutoff (hn : threshold ≤ N) (hc : c ≤ 1) :
    small N c = (primes (Cut.z N c)).filter (fun p => ¬p ∣ N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hu : Cut.z N c ≤ N := Nat.ceil_le.mpr
    ((rpow_le_rpow_of_exponent_le hN.le hc).trans_eq (rpow_one _))
  have iff' (p : ℕ) (h : p.Prime) : p < Cut.z N c ↔ log p / log N < c := by
    rw [Cut.z, Nat.lt_ceil, div_lt_iff₀ (log_pos hN), ← log_rpow hp,
      log_lt_log_iff (by exact_mod_cast h.pos) (rpow_pos_of_pos hp _)]
  ext p
  simp only [small, primes, mem_filter, mem_range]
  exact ⟨fun ⟨⟨_, h⟩, hl, hd⟩ => ⟨⟨(iff' p h).mpr hl, h⟩, hd⟩,
    fun ⟨⟨hl, h⟩, hd⟩ => ⟨⟨hl.trans_le hu, h⟩, (iff' p h).mp hl, hd⟩⟩

/-- The same constant works for every marked-row exponent of sufficient height. -/
theorem density_height (hn : threshold ≤ N) (he : Even N)
    (hl : 10^22 ≤ c * log N) (hc : c ≤ 1) :
    Q11.density (small N c) * (c * log N) ≤ 1.12291902 * CN N := by
  have hn' : 0 < N := zero_lt_one.trans (above hn)
  have hN : (0:ℝ) < N := by exact_mod_cast hn'
  have hz : c * log N ≤ log (Cut.z N c) := by
    rw [← log_rpow hN]
    exact log_le_log (rpow_pos_of_pos hN c) (Nat.le_ceil _)
  refine (mul_le_mul_of_nonneg_left hz (positive_density he c).le).trans ?_
  rw [cutoff hn hc]
  exact density_nat hn' he (hl.trans hz)

theorem density_scaled (hn : threshold ≤ N) (he : Even N)
    (hc : 1 / 10^200 ≤ c) (hu : c ≤ 1) :
    Q11.density (small N c) * (c * log N) ≤ 1.12291902 * CN N := by
  refine density_height hn he ?_ hu
  exact le_trans (by norm_num : (10:ℝ)^22 ≤ 1 / 10^200 * 10^240)
    (mul_le_mul hc (K15.huge hn) (by positivity) (le_trans (by positivity) hc))

/-- Form suitable for inserting a variable cutoff in the signed row estimates. -/
theorem density_upper (hn : threshold ≤ N) (he : Even N)
    (hc : 0.01 ≤ c) (hu : c ≤ 1) :
    Q11.density (small N c) * log N ≤ 1.12291902 / c * CN N := by
  have h := density_scaled hn he (le_trans (by norm_num) hc) hu
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hc] : 0 < c), mul_assoc, mul_comm (log _)]
  exact h

theorem density (hn : threshold ≤ N) (he : Even N) :
    Q11.density (small N ordinary) ≤ 12.90234 * CN N / log N := by
  have h := density_upper hn he (by norm_num [ordinary] : 0.01 ≤ ordinary)
    (by norm_num [ordinary])
  rw [le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < N from above hn)))]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [ordinary])
    (le_trans (by norm_num) (Sector.cn N).le))

theorem density_shifted (hn : threshold ≤ N) (he : Even N) :
    Q11.density (small N shifted) ≤ 10.694467 * CN N / log N := by
  have h := density_upper hn he (by norm_num [shifted] : 0.01 ≤ shifted)
    (by norm_num [shifted])
  rw [le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < N from above hn)))]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [shifted])
    (le_trans (by norm_num) (Sector.cn N).le))

end Article169.BD10
