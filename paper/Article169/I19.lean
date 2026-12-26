import Article169.Separated

/-! Transfer an unweighted progression estimate to signed coefficients at the separated level. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
open scoped Classical

namespace Article169.I19
open Finset Real Weighted F20 Separated

variable {N : ℕ} {c : ℕ → ℝ} {s : Finset ℕ}

/-- Two coefficient factors and the pointwise progression bound cost seven divisor factors. -/
theorem second_moment (hn : 1 < N) (hs : s ⊆ Icc 1 N)
    (hc : ∀ q ∈ s, |c q| ≤ 54 * tau q ^ 3) :
    (∑ q ∈ s, |c q| ^ 2 * H07.error N q) ≤ 8748 * N * (1 + log N) ^ 129 := by
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  have hm : (∑ q ∈ s, tau q ^ 7 / q) ≤ (1 + log N) ^ 128 := by
    refine le_trans ?_ (G20.divisor_moment N 7)
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by unfold tau; positivity
  calc
    _ ≤ 8748 * N * (1 + log N) * ∑ q ∈ s, tau q ^ 7 / q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs hq)
      unfold H07.error
      refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hc q hq) 2)
        (H08.psiAP_error_le hn h₁ h₂) (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
      ring
    _ ≤ 8748 * N * (1 + log N) * (1 + log N) ^ 128 :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_succ']

/-- Cauchy transfers the slice estimate to the sum of absolute weighted errors. -/
theorem weighted_bv (hn : 1 < N) (hs : s ⊆ Icc 1 N)
    (hc : ∀ q ∈ s, |c q| ≤ 54 * tau q ^ 3)
    (hb : (∑ q ∈ s, H07.error N q) ≤ (N : ℝ) / (1 + log N)^135) :
    (∑ q ∈ s, |c q| * H07.error N q) ≤ √8748 * N / (1 + log N)^3 := by
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (H09.cauchy s c (fun q => psiAP (x N) q N - x N / q.totient)).trans ?_
  refine (mul_le_mul (second_moment hn hs hc) hb
    (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show 135 = 129 + 3 * 2 from rfl, pow_add, pow_mul, div_pow, mul_pow,
    sq_sqrt (by norm_num)]
  field_simp

/-- The unweighted distribution hypothesis only concerns reduced residue classes. -/
def BVSlice (N : ℕ) : Prop :=
  (∑ q ∈ (Icc 1 (limit N)).filter (fun q => q.Coprime N), H07.error N q) ≤
    (N : ℝ) / (1 + log N)^135

/-- The separated level fits inside the divisor moment range. -/
theorem limit_le (hn : 1 ≤ N) : limit N ≤ N := by
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (Nat.floor_le (by positivity : 0 ≤ (N : ℝ) ^ (0.499 : ℝ))).trans
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

/-- The absolute weighted error on the reduced slice fits the separated budget. -/
theorem abs_of_bv (hn : threshold ≤ N)
    (hc : ∀ q ∈ Icc 1 (limit N), |c q| ≤ 54 * tau q ^ 3) (hb : BVSlice N) :
    (∑ q ∈ (Icc 1 (limit N)).filter (fun q => q.Coprime N), |c q| * H07.error N q) ≤
      H N / 10^140 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hs : (Icc 1 (limit N)).filter (fun q => q.Coprime N) ⊆ Icc 1 N := by
    intro q hq
    obtain ⟨ha,hb'⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨ha, hb'.trans (limit_le (Nat.le_of_lt (above hn)))⟩
  refine (weighted_bv (above hn) hs (fun q hq => hc q (mem_filter.mp hq).1) hb).trans ?_
  have hr : √(8748 : ℝ) ≤ 94 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have ht : √(8748 : ℝ) * 10^140 ≤ CN N * log N := by
    have ht := mul_le_mul_of_nonneg_right (Sector.cn N).le hl.le
    linarith only [ht, hr, K15.huge hn]
  have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg (log N))
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hhh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le
    (show log N ≤ 1 + log N by linarith) 3) hcn
  unfold H
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    mul_le_mul_of_nonneg_right hhh (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

/-- Signed progression errors for arbitrary coefficients at the separated cutoff. -/
theorem of_bv (hn : threshold ≤ N)
    (hc : ∀ q ∈ Icc 1 (limit N), |c q| ≤ 54 * tau q ^ 3) (hb : BVSlice N) :
    |∑ q ∈ (Icc 1 (limit N)).filter (fun q => q.Coprime N),
      c q * (psiAP (x N) q N - x N / q.totient)| ≤ H N / 10^140 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  exact abs_of_bv hn hc hb

/-- The filter can be dropped when the coefficients vanish off the reduced slice. -/
theorem of_bv_Icc (hn : threshold ≤ N)
    (hc : ∀ q ∈ Icc 1 (limit N), |c q| ≤ 54 * tau q ^ 3)
    (hzero : ∀ q ∈ Icc 1 (limit N), ¬ q.Coprime N → c q = 0) (hb : BVSlice N) :
    |∑ q ∈ Icc 1 (limit N), c q * (psiAP (x N) q N - x N / q.totient)| ≤
      H N / 10^140 := by
  have h := of_bv hn hc hb
  rw [sum_filter] at h
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) h
  intro q hq
  by_cases hcop : q.Coprime N
  · rw [ite_eq_left hcop]
  · rw [ite_eq_right hcop, hzero q hq hcop, zero_mul]

end Article169.I19
