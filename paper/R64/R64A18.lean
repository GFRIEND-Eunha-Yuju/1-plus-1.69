import Route60.Pool60

/-! Exact uniform absorption cutoff for the A = 136 error, with a rational tower bound.
The argument uses only real inequalities and the definition of the printed threshold. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Article169.R64A18

/-- The largest coefficient allowed at log size x. -/
def capacity (x : ℝ) : ℝ := x ^ 136 / (1 + x) ^ 135

private theorem capacity_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    capacity x ≤ capacity y := by
  have hy := hx.trans hxy
  have hr : x / (1 + x) ≤ y / (1 + y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hxy]
  have eqn (z : ℝ) : capacity z = (z / (1 + z)) ^ 135 * z := by
    rw [capacity, div_pow, pow_succ z 135, div_mul_eq_mul_div]
  rw [eqn, eqn]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hr 135) hxy hx (by positivity)

private theorem at_size (K : ℝ) {N : ℕ} (hn : 2 ≤ N) :
    K * (N : ℝ) / Real.log N ^ (136 : ℝ) ≤ (N : ℝ) / (1 + Real.log N) ^ 135 ↔
      K ≤ capacity (Real.log N) := by
  have hn' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from hn)
  have hp := Real.log_pos hn'
  have hn0 := zero_lt_one.trans hn'
  rw [show (136 : ℝ) = ((136 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    div_le_div_iff₀ (by positivity) (by positivity), mul_comm K, mul_assoc,
    mul_le_mul_iff_right₀ hn0, capacity, le_div_iff₀ (by positivity)]

/-- The worst case over the whole infinite range occurs at the left endpoint. -/
theorem uniform_iff (K : ℝ) :
    (∀ N : ℕ, threshold ≤ N →
      K * (N : ℝ) / Real.log N ^ (136 : ℝ) ≤ (N : ℝ) / (1 + Real.log N) ^ 135) ↔
      K ≤ capacity ((E 6 14000 : ℝ) * Real.log 10) := by
  have ht : 2 ≤ threshold := above le_rfl
  have hlog : Real.log threshold = (E 6 14000 : ℝ) * Real.log 10 := by
    unfold threshold
    rw [E_step 6, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [← hlog]
  constructor
  · exact fun h ↦ (at_size K ht).mp (h threshold le_rfl)
  · intro h N hn
    have hp : (1 : ℝ) < threshold := by exact_mod_cast (show 1 < threshold from ht)
    exact (at_size K (above hn)).mpr (h.trans (capacity_mono (Real.log_pos hp).le
      (Real.log_le_log (zero_lt_one.trans hp) (Nat.cast_le.mpr hn))))

/-- A polynomial form of Bernoulli's inequality loses only n additively. -/
private theorem shift (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (x - n) * (1 + x) ^ n ≤ x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((x - n) * x - ((n : ℝ) + 1)) * (1 + x) ^ n := by
        rw [Nat.cast_succ, pow_succ]
        ring
      _ ≤ ((x - n) * x) * (1 + x) ^ n :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
      _ = (x - n) * (1 + x) ^ n * x := by ring
      _ ≤ x ^ (n + 1) * x := mul_le_mul_of_nonneg_right ih hx
      _ = _ := (pow_succ _ _).symm

set_option maxRecDepth 8192 in
/-- The ratio 2^485 / 10^146 is close to one, so the tangent estimate suffices. -/
private theorem log_ten_lower : 2.30258508 ≤ Real.log 10 := by
  have h := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < 2 ^ 485 / 10 ^ 146 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  rw [show (2 : ℝ) ^ 485 = (2 ^ 97) ^ 5 by rw [← pow_mul]] at h
  norm_num at h
  linarith only [h, Real.log_two_gt_d9]

private theorem tower_lower (t : ℕ) (ht : 10 ≤ t) : (10 : ℝ) ^ 10 ≤ (E 6 t : ℝ) := by
  have h : E 1 t ≤ E 6 t := (P20.steps t (by omega)).monotone (by decide : 1 ≤ 6)
  rw [E_one] at h
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 10) ht).trans h

/-- An explicit tower-sized BV coefficient budget, independent of any BV or level bound. -/
theorem absorb {K : ℝ} (hK : K ≤ 2.302585 * (E 6 14000 : ℝ)) :
    ∀ N : ℕ, threshold ≤ N →
      K * (N : ℝ) / Real.log N ^ (136 : ℝ) ≤ (N : ℝ) / (1 + Real.log N) ^ 135 := by
  apply (uniform_iff K).mpr
  have ht := tower_lower 14000 (by decide)
  generalize (E 6 14000 : ℝ) = t at ht hK ⊢
  have ht0 : 0 ≤ t := by linarith only [ht]
  have hlog := mul_le_mul_of_nonneg_left log_ten_lower ht0
  have hx : 0 ≤ t * Real.log 10 := by linarith only [ht, hlog]
  rw [capacity, le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (shift _ hx 135)
  norm_num
  linarith only [ht, hlog, hK]

/-- Concrete instance in the exact input form of the prefix error estimate. -/
theorem absorb_explicit :
    ∀ N : ℕ, E 7 14000 ≤ N →
      2.302585 * (E 6 14000 : ℝ) * (N : ℝ) / Real.log N ^ (136 : ℝ) ≤
        (N : ℝ) / (1 + Real.log N) ^ 135 :=
  absorb le_rfl

#print axioms uniform_iff
#print axioms absorb
#print axioms absorb_explicit

end Article169.R64A18
