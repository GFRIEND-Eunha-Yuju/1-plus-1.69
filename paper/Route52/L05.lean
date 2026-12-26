import Article169

/-! Harmonic sums on the reduced residue classes modulo 30. -/

namespace Article169.L05
open Finset Real

theorem totient30 : Nat.totient 30 = 8 := by
  rw [Nat.totient_eq_card_coprime]
  decide +kernel

/-- The eight reduced residues occupy eight different indices in a block. -/
private theorem residue_index : ∀ r ∈ range 30, Nat.Coprime r 30 →
    [1, 7, 11, 13, 17, 19, 23, 29].getD (4 * r / 15) 0 = r := by
  decide +kernel

private theorem index_inj {m n : ℕ} (hm : m.Coprime 30) (hn : n.Coprime 30)
    (he : 4 * m / 15 = 4 * n / 15) : m = n := by
  have recover (k : ℕ) (hk : k.Coprime 30) :
      [1, 7, 11, 13, 17, 19, 23, 29].getD (4 * (k % 30) / 15) 0 = k % 30 := by
    refine residue_index _ (mem_range.mpr (Nat.mod_lt _ (by decide))) ?_
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
    exact hk.symm.gcd_eq_one
  have shift (k : ℕ) : 4 * k / 15 = 8 * (k / 30) + 4 * (k % 30) / 15 := by omega
  have block (k : ℕ) : 4 * (k % 30) / 15 < 8 := by omega
  have hi : 4 * (m % 30) / 15 = 4 * (n % 30) / 15 := by
    have hm' := shift m
    have hn' := shift n
    have h₁ := block m
    have h₂ := block n
    omega
  have hr : m % 30 = n % 30 := by rw [← recover m hm, hi, recover n hn]
  omega

/-- The first term is exceptional. All remaining reciprocals inject into
the ordinary harmonic sum with a factor of 4/15. -/
theorem harmonic_strong (D : ℕ) :
    (∑ n ∈ Icc 1 D with n.Coprime 30, 1 / (n : ℝ)) ≤ 4 / 15 * log D + 2 := by
  by_cases hD : D = 0
  · simp [hD]
  let s := (Icc 1 D).filter (fun n => n.Coprime 30)
  have hone : 1 ∈ s := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr hD⟩, by decide⟩
  have bounds (n : ℕ) (hn : n ∈ s.erase 1) : 4 * n / 15 ∈ Icc 1 D := by
    obtain ⟨hne, hs⟩ := mem_erase.mp hn
    obtain ⟨hi, hc⟩ := mem_filter.mp hs
    have hu := (mem_Icc.mp hi).2
    have hz : 4 * n / 15 ≠ 0 := fun h => hne (index_inj hc (by decide : Nat.Coprime 1 30) h)
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hz, by omega⟩
  have htail : (∑ n ∈ s.erase 1, 1 / (n : ℝ)) ≤ 4 / 15 * (1 + log D) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Y09.harmonic_bound D) (by norm_num : (0:ℝ) ≤ 4/15))
    rw [mul_sum]
    apply sum_le_sum_of_injOn (fun n => 4 * n / 15)
    · intro m hm n hn he
      exact index_inj (mem_filter.mp (mem_erase.mp hm).2).2
        (mem_filter.mp (mem_erase.mp hn).2).2 he
    · intro k hk
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
      exact bounds n hn
    · intro n hn
      have hn' : 0 < (n : ℝ) := by
        exact_mod_cast (mem_Icc.mp (mem_filter.mp (mem_erase.mp hn).2).1).1
      have hk : 0 < ((4 * n / 15 : ℕ) : ℝ) := by exact_mod_cast (mem_Icc.mp (bounds n hn)).1
      rw [← div_eq_mul_inv, div_le_div_iff₀ hn' hk]
      have h : ((4 * n / 15 : ℕ) : ℝ) * 15 ≤ 4 * n := by exact_mod_cast Nat.div_mul_le_self (4*n) 15
      linarith only [h]
    · intro k _ _
      positivity
  rw [← sum_erase_add s _ hone, Nat.cast_one, div_one]
  linarith only [htail]

theorem harmonic_le (D : ℕ) :
    (∑ n ∈ Icc 1 D with n.Coprime 30, 1 / (n : ℝ)) ≤
      (Nat.totient 30 : ℝ) / 30 * log D + 10 := by
  rw [totient30, Nat.cast_ofNat]
  linarith only [harmonic_strong D]

/-- Raising the cutoff multiplies its logarithmic increment by the old
harmonic sum. The new term enters with zero logarithmic weight. -/
theorem log_weight_le (D : ℕ) :
    (∑ m ∈ Icc 1 D with m.Coprime 30, (log D - log m) * (1 / (m : ℝ))) ≤
      2 / 15 * (log D)^2 + 2 * log D := by
  induction D with
  | zero => simp
  | succ d ih =>
    have hd : 0 ≤ log (d+1 : ℕ) - log d := by
      by_cases hz : d = 0
      · simp [hz]
      exact sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ d)))
    have step :
        (∑ m ∈ Icc 1 (d+1) with m.Coprime 30, (log (d+1 : ℕ) - log m) * (1 / (m : ℝ))) =
        (∑ m ∈ Icc 1 d with m.Coprime 30, (log d - log m) * (1 / (m : ℝ))) +
        (log (d+1 : ℕ) - log d) * ∑ m ∈ Icc 1 d with m.Coprime 30, 1 / (m : ℝ) := by
      rw [sum_filter, sum_Icc_succ_top (by omega : 1 ≤ d + 1), sub_self, zero_mul,
        ite_self, add_zero, ← sum_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      ring
    rw [step]
    linarith only [ih, mul_le_mul_of_nonneg_left (harmonic_strong d) hd,
      sq_nonneg (log (d+1 : ℕ) - log d)]

/-- Ordered positive pairs with product at most D, including pairs with a factor of one. -/
theorem double_le_sharp (D : ℕ) :
    (∑ m ∈ Icc 1 D with m.Coprime 30,
      ∑ n ∈ Icc 1 (D / m) with n.Coprime 30, 1 / ((m : ℝ) * n)) ≤
      (1 / 2 : ℝ) * ((Nat.totient 30 : ℝ) / 30)^2 * (log D)^2 +
        16 / 15 * log D + 4 := by
  calc
    _ ≤ ∑ m ∈ Icc 1 D with m.Coprime 30,
        (4 / 15 * ((log D - log m) * (1 / (m : ℝ))) + 2 * (1 / (m : ℝ))) := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hm1, hmD⟩ := mem_Icc.mp (mem_filter.mp hm).1
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hm1
      have hD : 0 < (D : ℝ) := by exact_mod_cast hm1.trans hmD
      have hl : log (D / m : ℕ) ≤ log D - log m := by
        rw [← log_div hD.ne' hm'.ne']
        exact log_le_log (by exact_mod_cast Nat.div_pos hmD hm1) Nat.cast_div_le
      have hi : (∑ n ∈ Icc 1 (D / m) with n.Coprime 30, 1 / (n : ℝ)) ≤
          4 / 15 * (log D - log m) + 2 := by
        linarith only [harmonic_strong (D / m), hl]
      calc
        _ = (∑ n ∈ Icc 1 (D / m) with n.Coprime 30, 1 / (n : ℝ)) * (1 / (m : ℝ)) := by
          rw [sum_mul]
          refine sum_congr rfl fun n _ => ?_
          rw [div_mul_div_comm, one_mul, mul_comm (n : ℝ)]
        _ ≤ (4 / 15 * (log D - log m) + 2) * (1 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hi (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, totient30, Nat.cast_ofNat]
      linarith only [log_weight_le D, harmonic_strong D]

theorem double_le (D : ℕ) :
    (∑ m ∈ Icc 1 D with m.Coprime 30,
      ∑ n ∈ Icc 1 (D / m) with n.Coprime 30, 1 / ((m : ℝ) * n)) ≤
      (1 / 2 : ℝ) * ((Nat.totient 30 : ℝ) / 30)^2 * (log D)^2 +
        20 * (1 + log D) := by
  linarith only [double_le_sharp D, log_natCast_nonneg D]

end Article169.L05
