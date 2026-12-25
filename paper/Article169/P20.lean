import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P20

theorem steps (t : ℕ) (ht : 1 ≤ t) : StrictMono (fun j => E j t) := by
  apply strictMono_nat_of_lt_succ
  intro j
  change E j t < E (j + 1) t
  induction j with
  | zero =>
    change t < 10 ^ t
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [pow_succ]
      omega
  | succ j ih =>
    change 10 ^ E j t < 10 ^ E (j + 1) t
    exact Nat.pow_lt_pow_right (by decide : 1 < 10) ih

private theorem lower (t : ℕ) (ht : 1 ≤ t) (j : ℕ) : t + j ≤ E j t := by
  induction j with
  | zero => exact Nat.le_refl t
  | succ j ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (steps t ht (Nat.lt_succ_self j)))

theorem even_tower (t : ℕ) (ht : 1 ≤ t) : 4 ≤ E 7 t := by
  exact le_trans (by omega : 4 ≤ t + 7) (lower t ht 7)

private theorem log_bound (n : ℕ) (hn : 14000 ≤ n) :
    (4600 : ℝ) < Real.log (↑((10 : ℕ) ^ n) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (10 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  have hten : (9 : ℝ) / 10 ≤ Real.log 10 := by linarith
  have hn' : (14000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact lt_of_lt_of_le (by norm_num : (4600 : ℝ) < 14000 * (9 / 10))
    (mul_le_mul hn' hten (by norm_num) (Nat.cast_nonneg n))

theorem large_log (t : ℕ) (ht : 14000 ≤ t) : (4600 : ℝ) < Real.log (E 7 t) := by
  have h : 14000 ≤ E 6 t :=
    le_trans (by omega : 14000 ≤ t + 6) (lower t (by omega) 6)
  exact log_bound (E 6 t) h

end Article169.P20
