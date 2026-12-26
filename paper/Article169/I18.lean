import Article169.Separated

/-! Absolute and signed progression transfers at the separated level. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.I18
open Separated Finset Real Weighted F20 Chebyshev

variable {N : ℕ} {c : ℕ → ℝ} {s : Finset ℕ}

/-- Removing the harmonic denominator costs at most the level.
The cubic divisor moment contributes only eight logarithms. -/
theorem coeff_mass (hn : threshold ≤ N) (hs : s ⊆ Icc 1 (limit N))
    (hc : ∀ q ∈ s, |c q| ≤ 54 * tau q ^ 3) :
    ∑ q ∈ s, |c q| ≤ 54 * (limit N : ℝ) * (1 + log N)^8 := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have hlim : limit N ≤ N := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.499:ℝ))).trans
      (rpow_le_self_of_one_le hN (by norm_num))
  have sub : s ⊆ Icc 1 N := hs.trans (Icc_subset_Icc le_rfl hlim)
  have hm : (∑ q ∈ s, tau q ^ 3 / q) ≤ (1 + log N)^8 := by
    refine le_trans ?_ (G20.divisor_moment N 3)
    exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by unfold tau; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun q hq => (hc q hq).trans ?_
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp (hs hq)
  have hpos : 0 < (q : ℝ) := by exact_mod_cast hq1
  rw [← mul_div_assoc, le_div_iff₀ hpos, mul_right_comm 54]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq2) (by norm_num)) (by unfold tau; positivity)

/-- The prime powers and removed prime divisors share one error allowance. -/
private theorem cost (hn : threshold ≤ N) :
    54 * (limit N : ℝ) * (1 + log N)^8 * (psi N - theta N + log N) ≤ H N / 10^150 := by
  have h := Sector.at_tower hn
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hl := log_pos hN
  have hlim : (limit N : ℝ) ≤ (N:ℝ)^(0.499:ℝ) := Nat.floor_le (by positivity)
  have hs : 1 ≤ √(N:ℝ) := le_sqrt_of_sq_le (by simpa using hN.le)
  have hu : psi N - theta N + log N ≤ 3 * √(N:ℝ) * log N := by
    linarith only [psi_sub_theta_le hN.le, mul_le_mul_of_nonneg_right hs hl.le]
  refine le_trans ?_ (Sector.tiny_bound hn)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlim
    (by norm_num : (0:ℝ) ≤ 54)) (by positivity : 0 ≤ (1 + log N)^8)) hu
    (add_nonneg (sub_nonneg.mpr (theta_le_psi _)) hl.le) (by positivity)).trans ?_
  rw [Sector.tiny, sqrt_eq_rpow]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity), log_rpow hp, log_pow,
    log_mul (by positivity) hl.ne', log_mul (by norm_num) (by positivity),
    log_rpow hp, log_div hp.ne' (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h, Sector.log_cut h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 54),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    log_le_log hl (show log N ≤ 1 + log N by linarith)]

/-- Simultaneous versions of the prime-power and removed-prime estimates.
The residues and inclusive endpoints can depend on the modulus. -/
theorem combined (hn : threshold ≤ N) (hs : s ⊆ Icc 1 (limit N))
    (hc : ∀ q ∈ s, |c q| ≤ 54 * tau q ^ 3)
    (a : ℕ → ℕ) (y : ℕ → ℝ) (hy : ∀ q ∈ s, y q ≤ N) :
    (∑ q ∈ s, |c q| * |psiAP (y q) q (a q) - thetaAP (y q) q (a q)|) +
      (∑ q ∈ s, |c q|) * log N ≤ H N / 10^150 := by
  have hl : 0 ≤ log N := by linarith only [Sector.at_tower hn]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (coeff_mass hn hs hc)
    (add_nonneg (sub_nonneg.mpr (theta_le_psi (N:ℝ))) hl)).trans (cost hn))
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  rw [sum_mul]
  exact sum_le_sum fun q hq =>
    mul_le_mul_of_nonneg_left (powers_le (hy q hq) q (a q)) (abs_nonneg _)

/-- Absolute transfer on an arbitrary subset, with no coprimality requirement. -/
theorem weighted_error_on (hn : threshold ≤ N) (hs : s ⊆ Icc 1 (limit N))
    (hc : ∀ q ∈ s, |c q| ≤ 54 * tau q ^ 3) :
    (∑ q ∈ s, |c q| * |psiAP (x N) q N - logAP N q|) ≤ H N / 10^150 := by
  have hx : x N ≤ N := Nat.cast_le.mpr (Nat.sub_le N 2)
  refine le_trans ?_ (combined hn hs hc (fun _ => N) (fun _ => x N) (fun _ _ => hx))
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have ht := H02.thetaAP_sub_logAP (above hn) q
  refine (abs_sub_le _ (thetaAP (x N) q N) _).trans (add_le_add le_rfl ?_)
  rw [abs_of_nonneg ht.1]
  exact ht.2

/-- The coprime progression error at level floor(N^0.499). -/
theorem weighted_error (hn : threshold ≤ N)
    (hc : ∀ q ∈ Icc 1 (limit N), |c q| ≤ 54 * tau q ^ 3) :
    (∑ q ∈ Icc 1 (limit N) with q.Coprime N,
      |c q| * |psiAP (x N) q N - logAP N q|) ≤ H N / 10^140 :=
  (weighted_error_on hn (filter_subset _ _) (fun q hq => hc q (mem_filter.mp hq).1)).trans
    (div_le_div_of_nonneg_left (P13.hpos (above hn)).le (by norm_num) (by norm_num))

/-- The prime-power part alone, for comparison with H04. -/
theorem weighted_powers_le (hn : threshold ≤ N)
    (hc : ∀ q ∈ Icc 1 (limit N), |c q| ≤ 54 * tau q ^ 3) :
    (∑ q ∈ Icc 1 (limit N) with q.Coprime N,
      |c q| * |psiAP (x N) q N - thetaAP (x N) q N|) ≤ H N / 10^150 := by
  have hl : 0 ≤ log N := by linarith only [Sector.at_tower hn]
  have hx : x N ≤ N := Nat.cast_le.mpr (Nat.sub_le N 2)
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hl))
    (combined hn (filter_subset _ _) (fun q hq => hc q (mem_filter.mp hq).1)
      (fun _ => N) (fun _ => x N) (fun _ _ => hx))

/-- The removed-prime part alone, for comparison with H05. -/
theorem coeff_mass_log (hn : threshold ≤ N)
    (hc : ∀ q ∈ Icc 1 (limit N), |c q| ≤ 54 * tau q ^ 3) :
    (∑ q ∈ Icc 1 (limit N) with q.Coprime N, |c q|) * log N ≤ H N / 10^150 := by
  have hx : x N ≤ N := Nat.cast_le.mpr (Nat.sub_le N 2)
  exact le_trans (le_add_of_nonneg_left
    (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    (combined hn (filter_subset _ _) (fun q hq => hc q (mem_filter.mp hq).1)
      (fun _ => N) (fun _ => x N) (fun _ _ => hx))

/-- Outside the coprime range both the pooled sum and its density vanish. -/
theorem identity (N : ℕ) (c : ℕ → ℝ) :
    (∑ q ∈ Icc 1 (limit N) with q.Coprime N,
      c q * (psiAP (x N) q N - x N / q.totient)) -
    (∑ q ∈ Icc 1 (limit N), c q * (logAP N q - Separated.density N q)) =
    ∑ q ∈ Icc 1 (limit N) with q.Coprime N, c q * (psiAP (x N) q N - logAP N q) := by
  have eq : (∑ q ∈ Icc 1 (limit N) with q.Coprime N,
      c q * (logAP N q - Separated.density N q)) =
      ∑ q ∈ Icc 1 (limit N), c q * (logAP N q - Separated.density N q) := by
    refine sum_subset (filter_subset _ _) ?_
    intro q hq h
    have hnc : ¬ q.Coprime N := fun h' => h (mem_filter.mpr ⟨hq,h'⟩)
    simp [H02.logAP_eq_zero hnc, Separated.density, hnc]
  rw [← eq, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [Separated.density, ite_eq_left (mem_filter.mp hq).2, ← mul_sub, sub_sub_sub_cancel_right]

/-- The signed errors differ by at most the combined allowance in either direction. -/
theorem signed_transfer (hn : threshold ≤ N)
    (hc : ∀ q ∈ Icc 1 (limit N), |c q| ≤ 54 * tau q ^ 3) :
    |(∑ q ∈ Icc 1 (limit N) with q.Coprime N,
      c q * (psiAP (x N) q N - x N / q.totient)) -
    (∑ q ∈ Icc 1 (limit N), c q * (logAP N q - Separated.density N q))| ≤
      H N / 10^150 := by
  rw [identity]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  exact weighted_error_on hn (filter_subset _ _) (fun q hq => hc q (mem_filter.mp hq).1)

end Article169.I18
