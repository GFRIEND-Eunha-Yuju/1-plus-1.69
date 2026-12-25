import Article169.Rows

/-! §3.4. The angular wall and the low-product truncation. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.Sector

private theorem inject {r q i j : ℕ} (hr : r.Prime) (hq : q.Prime) (hi : i ≠ 0)
    (h : Real.log ((r:ℝ)^i) = Real.log ((q:ℝ)^j)) : r = q := by
  have h1 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have h2 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have he := (Real.log_injOn_pos (show (r:ℝ)^i ∈ Set.Ioi (0:ℝ) from pow_pos h1 _)
    (show (q:ℝ)^j ∈ Set.Ioi (0:ℝ) from pow_pos h2 _) h)
  have hd : r ∣ q^j := by
    rw [← (show r^i = q^j by exact_mod_cast he)]
    exact dvd_pow_self _ hi
  exact (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd)

theorem wall {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hne : r ≠ q) :
    (500000:ℝ) * Real.log r ≠ 349999 * Real.log q := by
  intro h
  have e : Real.log ((r:ℝ)^500000) = Real.log ((q:ℝ)^349999) := by
    rw [Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    exact h
  exact hne (inject (i:=500000) (j:=349999) hr hq (by decide) e)

theorem angle {r q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (h : (q:ℝ)^b170 < (r:ℝ)) :
    (349999:ℝ)/849999 * Real.log ((r:ℝ)*q) < Real.log r := by
  have h1 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have h2 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hw := Real.log_lt_log (Real.rpow_pos_of_pos h2 b170) h
  rw [Real.log_rpow h2, b170] at hw
  rw [Real.log_mul h1.ne' h2.ne']
  linarith only [hw]

theorem at_tower {N : ℕ} (hn : threshold ≤ N) : 10^16 ≤ Real.log (N:ℝ) := by
  have aux (t : ℕ) (ht : 17 ≤ t) : 10^17 ≤ E 6 t := by
    have h : E 1 t ≤ E 6 t := (P20.steps t (by omega)).monotone (by decide : 1 ≤ 6)
    rw [E_one] at h
    exact le_trans (Nat.pow_le_pow_right (by decide) ht) h
  have h₁ := aux 14000 (by decide)
  unfold threshold at hn
  rw [E_step 6] at hn
  generalize E 6 14000 = k at h₁ hn
  have h₂ := hn
  have h₃ := Real.log_le_log (show (0:ℝ) < ((10^k:ℕ):ℝ) by positivity)
    (show ((10^k:ℕ):ℝ) ≤ (N:ℝ) by exact_mod_cast h₂)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h₃
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (10:ℝ)⁻¹)
  rw [Real.log_inv] at ht
  have h₄ : (10:ℝ)^17 ≤ (k:ℝ) := by exact_mod_cast h₁
  exact le_trans (by norm_num : (10:ℝ)^16 ≤ 10^17*(9/10)) (le_trans
    (mul_le_mul h₄ (show 9/10 ≤ Real.log 10 by linarith only [ht]) (by norm_num)
      (Nat.cast_nonneg _)) h₃)

theorem log_cut {L : ℝ} (h : 10^16 ≤ L) :
    12 * Real.log (1 + L) < 47647/1399996000 * L := by
  have ha : 0 < 1+L := by linarith
  have hb := Real.sqrt_pos.mpr ha
  have hc := Real.log_le_sub_one_of_pos hb
  rw [Real.log_sqrt ha.le] at hc
  have hd : Real.sqrt (1+L) < L / 1000000 := by
    rw [Real.sqrt_lt (by linarith) (by linarith)]
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ L by linarith)]
  linarith

theorem low {r q N : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hn : threshold ≤ N) (h : (q:ℝ)^b170 < (r:ℝ))
    (small : Real.log r ≤ 0.41175 * Real.log N) :
    (r:ℝ)*q < N / (1 + Real.log N)^12 := by
  have hL := at_tower hn
  have h0 : 0 < 1 + Real.log N := by linarith
  have hN : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hrq : 0 < (r:ℝ)*q := by exact_mod_cast Nat.mul_pos hr.pos hq.pos
  apply (Real.log_lt_log_iff hrq (div_pos hN (pow_pos h0 12))).mp
  rw [Real.log_div hN.ne' (pow_pos h0 12).ne', Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [angle hr hq h, small, log_cut hL]

end Article169.Sector
