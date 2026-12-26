import Route52.Dominance
import Route52.L05

/-! The divisor model as a harmonic sum over ordered factor pairs. -/

set_option autoImplicit false
namespace Article169.Pairs52
open Finset Real

/-- Multiplication by m enumerates exactly the admissible multiples of m.
Each factor must be coprime to 30, but the factors may share primes. -/
private theorem multiples (D m : ℕ) (hm : 0 < m) (hc : m.Coprime 30) :
    (∑ n ∈ Icc 1 (D / m) with n.Coprime 30, 1 / ((m : ℝ) * n)) =
      ∑ k ∈ (Icc 1 D).filter (fun k => k.Coprime 30) with m ∣ k, 1 / (k : ℝ) := by
  refine sum_bij (fun n _ => m * n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hi, hn'⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    have hcut : m * n ≤ D := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hm).mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm hl, hcut⟩,
      Nat.coprime_mul_iff_left.mpr ⟨hc, hn'⟩⟩, dvd_mul_right m n⟩
  · exact fun _ _ _ _ h => Nat.mul_left_cancel hm h
  · intro k hk
    obtain ⟨hi, hd⟩ := mem_filter.mp hk
    obtain ⟨n, rfl⟩ := hd
    obtain ⟨hmn, hcop⟩ := mem_filter.mp hi
    obtain ⟨hl, hu⟩ := mem_Icc.mp hmn
    have hn : 0 < n := Nat.pos_of_dvd_of_pos (dvd_mul_left n m) hl
    exact ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, (Nat.le_div_iff_mul_le hm).mpr
      ((Nat.mul_comm n m).le.trans hu)⟩, (Nat.coprime_mul_iff_left.mp hcop).2⟩, rfl⟩
  · intro n _
    rw [Nat.cast_mul]

/-- Count each divisor once, then sum first over that divisor. -/
theorem model_eq_double (D : ℕ) :
    Dominance.model D =
      ∑ m ∈ Icc 1 D with m.Coprime 30,
        ∑ n ∈ Icc 1 (D / m) with n.Coprime 30, 1 / ((m : ℝ) * n) := by
  let S := (Icc 1 D).filter (fun k => k.Coprime 30)
  calc
    Dominance.model D = ∑ k ∈ S, ∑ m ∈ S, if m ∣ k then 1 / (k : ℝ) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hi, hc⟩ := mem_filter.mp hk
      obtain ⟨hl, hu⟩ := mem_Icc.mp hi
      have he : S.filter (fun m => m ∣ k) = k.divisors := by
        ext m
        rw [mem_filter, Nat.mem_divisors]
        refine ⟨fun h => ⟨h.2, Nat.ne_of_gt hl⟩, fun h => ⟨?_, h.1⟩⟩
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 hl,
          (Nat.le_of_dvd hl h.1).trans hu⟩, hc.of_dvd_left h.1⟩
      rw [← sum_filter, he, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨hi, hc⟩ := mem_filter.mp hm
      rw [← sum_filter]
      exact (multiples D m (mem_Icc.mp hi).1 hc).symm

theorem model_le_double (D : ℕ) :
    Dominance.model D ≤
      ∑ m ∈ Icc 1 D with m.Coprime 30,
        ∑ n ∈ Icc 1 (D / m) with n.Coprime 30, 1 / ((m : ℝ) * n) :=
  (model_eq_double D).le

/-- Keep the exact leading and linear coefficients of the harmonic bound. -/
theorem model_le_sharp (D : ℕ) :
    Dominance.model D ≤ 8 / 225 * (log D)^2 + 16 / 15 * log D + 4 := by
  refine ((model_le_double D).trans (L05.double_le_sharp D)).trans_eq ?_
  rw [L05.totient30, Nat.cast_ofNat]
  ring

theorem model_le (D : ℕ) :
    Dominance.model D ≤ 0.036 * (log D)^2 + 2 * log D + 4 := by
  linarith only [model_le_sharp D, sq_nonneg (log D), log_natCast_nonneg D]

end Article169.Pairs52
