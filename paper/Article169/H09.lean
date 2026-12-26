import Article169.Weighted
import Article169.G20

/-! A seventh divisor moment transfers an unweighted progression bound to signed weights. -/
noncomputable section
set_option autoImplicit false
namespace Article169.H09
open Finset Real Weighted
variable {N d : ℕ} {c e : ℕ → ℝ} {w : Finset ℕ → ℝ}

/-- Enlarge the range to N before applying the divisor moment, including the zero level. -/
theorem seventh_moment (hn : threshold ≤ N) (hd : (d : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ)) :
    (∑ q ∈ coprime N d, tau q ^ 7 / q) ≤ (1 + log N) ^ 128 := by
  have hp : 0 < N := lt_of_lt_of_le (by decide) (above hn)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hp
  have hlevel : G12.level N d ≤ N := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (G12.level_bound hp hd).trans
      ((rpow_le_rpow_of_exponent_le hN (by norm_num : (0.4985 : ℝ) ≤ 1)).trans_eq (rpow_one _))
  have sub : coprime N d ⊆ Icc 1 N := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨h₁, h₂.trans hlevel⟩
  refine le_trans ?_ (G20.divisor_moment N 7)
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by unfold tau; positivity

/-- Two coefficient factors and one crude error cost seven powers of the divisor function. -/
theorem squared_general (hn : threshold ≤ N) (hd : (d : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ))
    (hc : ∀ q ∈ interval N d, |c q| ≤ 36 * tau q ^ 3)
    (he : ∀ q ∈ coprime N d, |e q| ≤ 3 * (1 + log N) * tau q * ((N : ℝ) / q)) :
    (∑ q ∈ coprime N d, |c q| ^ 2 * |e q|) ≤ 3888 * N * (1 + log N) ^ 129 := by
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from above hn))
  calc
    _ ≤ 3888 * N * (1 + log N) * ∑ q ∈ coprime N d, tau q ^ 7 / q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hc q (mem_filter.mp hq).1) 2)
        (he q hq) (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
      ring
    _ ≤ 3888 * N * (1 + log N) * (1 + log N) ^ 128 :=
      mul_le_mul_of_nonneg_left (seventh_moment hn hd) (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_succ']

/-- Specialization to the signed band coefficients at the endpoint N - 2. -/
theorem weighted_sq (hn : threshold ≤ N) (hd : (d : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ))
    (hc : ∀ q ∈ interval N d, |coeff N d w q| ≤ 36 * tau q ^ 3)
    (he : ∀ q ∈ coprime N d, |F20.psiAP (x N) q N - x N / q.totient| ≤
      3 * (1 + log N) * tau q * ((N : ℝ) / q)) :
    (∑ q ∈ coprime N d, |coeff N d w q| ^ 2 * |F20.psiAP (x N) q N - x N / q.totient|) ≤
      3888 * N * (1 + log N) ^ 129 :=
  squared_general (e := fun q => F20.psiAP (x N) q N - x N / q.totient) hn hd hc he

/-- Weighted Cauchy with the unweighted absolute error as the second factor. -/
theorem cauchy (s : Finset ℕ) (c e : ℕ → ℝ) :
    (∑ q ∈ s, |c q| * |e q|)^2 ≤ (∑ q ∈ s, |c q|^2 * |e q|) * ∑ q ∈ s, |e q| := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)) (fun _ _ => abs_nonneg _) ?_
  intro q _
  rw [mul_pow, sq |e q|, mul_assoc]

/-- The signed progression error is controlled by the unweighted absolute sum. -/
theorem psiErr_sq (hn : threshold ≤ N) (hd : (d : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ))
    (hc : ∀ q ∈ interval N d, |coeff N d w q| ≤ 36 * tau q ^ 3)
    (he : ∀ q ∈ coprime N d, |F20.psiAP (x N) q N - x N / q.totient| ≤
      3 * (1 + log N) * tau q * ((N : ℝ) / q)) :
    |psiErr N d w|^2 ≤ 3888 * N * (1 + log N)^129 *
      ∑ q ∈ coprime N d, |F20.psiAP (x N) q N - x N / q.totient| := by
  let E := fun q : ℕ => F20.psiAP (x N) q N - x N / q.totient
  have ha : |psiErr N d w| ≤ ∑ q ∈ coprime N d, |coeff N d w q| * |E q| := by
    simp_rw [← abs_mul]
    exact abs_sum_le_sum_abs _ _
  exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans
    ((cauchy _ _ _).trans (mul_le_mul_of_nonneg_right (weighted_sq hn hd hc he)
      (sum_nonneg fun _ _ => abs_nonneg _)))

/-- An unweighted saving of 129 + 2k logarithms gives k logarithms after weighting. -/
theorem weighted_bv (hn : threshold ≤ N) (hd : (d : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ))
    (hc : ∀ q ∈ interval N d, |coeff N d w q| ≤ 36 * tau q ^ 3)
    (he : ∀ q ∈ coprime N d, |F20.psiAP (x N) q N - x N / q.totient| ≤
      3 * (1 + log N) * tau q * ((N : ℝ) / q))
    {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbv : (∑ q ∈ coprime N d, |F20.psiAP (x N) q N - x N / q.totient|) ≤
      C * N / (1 + log N)^(129 + 2*k)) :
    |psiErr N d w| ≤ √(3888 * C) * N / (1 + log N)^k := by
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from above hn))
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (psiErr_sq hn hd hc he).trans
    ((mul_le_mul_of_nonneg_left hbv (by positivity)).trans_eq ?_)
  rw [pow_add, Nat.mul_comm 2 k, pow_mul, div_pow, mul_pow, sq_sqrt (by positivity)]
  field_simp

end Article169.H09
