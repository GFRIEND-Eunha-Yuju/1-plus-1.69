import Article169.Thin

/-! Normalized second-moment retention at the two pooled sieve cutoffs. -/
noncomputable section
set_option autoImplicit false
namespace Article169.F17
open Real

variable {N : ℕ}

/-- Taking the floor costs at most one in the logarithm of the level. -/
theorem log_limit_lower (hn : threshold ≤ N) :
    0.49 * log N - 1 ≤ log (M68.limit N) := by
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hd : (2 : ℝ) ≤ M68.limit N := by exact_mod_cast (M68.limit_bounds hn).1
  have hu : (N : ℝ) ^ (0.49 : ℝ) ≤ 2 * M68.limit N := by
    unfold M68.limit at hd ⊢
    linarith only [Nat.lt_floor_add_one ((N : ℝ) ^ (0.49 : ℝ)), hd]
  have h := log_le_log (rpow_pos_of_pos hN _) hu
  rw [log_rpow hN, log_mul (by norm_num) (by linarith only [hd])] at h
  linarith only [h, log_two_lt_d9]

/-- A rational test for any shift a times log N. Completing the square absorbs
the linear term in the variance bound and the ceiling error together. -/
theorem retained (hn : threshold ≤ N) {b a r : ℝ} (hb : 0.01 ≤ b)
    (hg : 0 < 0.49 - 2*b + a - 1/10^12) (hr : r ≤ 1)
    (ht : (b + 1/10^12)^2 + a^2 ≤ (1-r) * (0.49 - 2*b + a - 1/10^12)^2) :
    let z := Cut.z N b
    let h := log (M68.limit N) - K13.L N z
    let B := (log z)^2 + 50 * log z
    let c := a * log N
    0 < h + c ∧ r ≤ 1 - (B + c^2) / (h + c)^2 := by
  intro z h B c
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hz : 3 ≤ z := R51.three_le_z hn hb
  have hu : log z ≤ b * log N + 1 := (R51.log_z hn hb).2
  have hm := M68.first N (show 2 ≤ z by omega)
  have hgap : (0.49 - 2*b + a - 1/10^12) * log N ≤ h + c := by
    unfold h c
    linarith only [log_limit_lower hn, hm, hu, hl]
  have hpos := (mul_pos hg hp).trans_le hgap
  have hz0 : 0 ≤ log z := log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have htop : log z + 25 ≤ (b + 1/10^12) * log N := by
    linarith only [hu, hl]
  have hB : B ≤ ((b + 1/10^12) * log N)^2 := by
    unfold B
    linarith only [pow_le_pow_left₀ (by positivity) htop 2]
  refine ⟨hpos, ?_⟩
  rw [le_sub_comm, div_le_iff₀ (pow_pos hpos 2)]
  calc
    B + c^2 ≤ ((b + 1/10^12) * log N)^2 + (a * log N)^2 := add_le_add hB le_rfl
    _ = ((b + 1/10^12)^2 + a^2) * (log N)^2 := by rw [mul_pow, mul_pow, add_mul]
    _ ≤ (1-r) * (0.49 - 2*b + a - 1/10^12)^2 * (log N)^2 :=
      mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ ≤ (1-r) * (h+c)^2 := by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hg hp).le hgap 2)
        (sub_nonneg.mpr hr)

/-- Retention at the ordinary cutoff with shift 0.025 log N. -/
theorem ordinary_sharp (hn : threshold ≤ N) :
    let z := Cut.z N Sift.ordinary
    let h := log (M68.limit N) - K13.L N z
    let B := (log z)^2 + 50 * log z
    let c := 0.025 * log N
    0 < h + c ∧ 0.92945793 ≤ 1 - (B + c^2) / (h + c)^2 := by
  apply retained hn (b := Sift.ordinary) (a := 0.025) (r := 0.92945793) <;>
    norm_num [Sift.ordinary]

/-- Retention at exponent 0.16 with shift 0.153 log N. -/
theorem high_sharp (hn : threshold ≤ N) :
    let z := Cut.z N 0.16
    let h := log (M68.limit N) - K13.L N z
    let B := (log z)^2 + 50 * log z
    let c := 0.153 * log N
    0 < h + c ∧ 0.53024566 ≤ 1 - (B + c^2) / (h + c)^2 := by
  apply retained hn (b := 0.16) (a := 0.153) (r := 0.53024566) <;> norm_num

theorem ordinary_retained (hn : threshold ≤ N) :
    let z := Cut.low N
    let h := log (M68.limit N) - K13.L N z
    let c := 0.025 * log N
    0 < h + c ∧ 0.928 ≤ 1 - ((log z)^2 + 50 * log z + c^2) / (h + c)^2 :=
  ⟨(ordinary_sharp hn).1, le_trans (by norm_num : (0.928:ℝ) ≤ 0.92945793)
    (ordinary_sharp hn).2⟩

theorem high_retained (hn : threshold ≤ N) :
    let z := Cut.high N
    let h := log (M68.limit N) - K13.L N z
    let c := 0.153 * log N
    0 < h + c ∧ 0.523 ≤ 1 - ((log z)^2 + 50 * log z + c^2) / (h + c)^2 :=
  ⟨(high_sharp hn).1, le_trans (by norm_num : (0.523:ℝ) ≤ 0.53024566)
    (high_sharp hn).2⟩

end Article169.F17
