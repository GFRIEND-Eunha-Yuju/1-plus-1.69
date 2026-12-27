import R70A17

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.R71A16
open Finset Real Wider51 Abel54 Pool54 F20 Charge55
open ArithmeticFunction hiding log id
variable {N m : ℕ}

/-- The E7 range gives the coefficient margin needed to pass from the Cut3
bound to the logarithmic sample bound. This is the explicit tower step in the
late grid argument. -/
private theorem coefficient_e7 (hE : E 7 14000 ≤ N) :
    2.302585 * (E 6 14000 : ℝ) ≤ Real.log N := by
  have hNnat : threshold ≤ N := by
    simpa only [threshold] using hE
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast (zero_lt_one.trans (above hNnat))
  have hl : 0 < Real.log N := by
    linarith only [K15.huge hNnat]
  have ha := R64A18.absorb_explicit N hE
  rw [show (136 : ℝ) = ((136 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ha
  have ha' := (div_le_div_iff₀ (pow_pos hl 136)
    (pow_pos (by positivity : (0 : ℝ) < 1 + Real.log N) 135)).mp ha
  have hmul :
      (2.302585 * (E 6 14000 : ℝ) * (1 + Real.log N) ^ 135) * (N : ℝ) ≤
        (Real.log N) ^ 136 * (N : ℝ) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using ha'
  have hk :
      2.302585 * (E 6 14000 : ℝ) * (1 + Real.log N) ^ 135 ≤
        (Real.log N) ^ 136 :=
    (mul_le_mul_iff_left₀ hN).mp hmul
  have hk' : 2.302585 * (E 6 14000 : ℝ) ≤
      (Real.log N) ^ 136 / (1 + Real.log N) ^ 135 :=
    (le_div_iff₀ (pow_pos (by positivity : (0 : ℝ) < 1 + Real.log N) 135)).mpr
      (by simpa only [mul_comm] using hk)
  have hpow : (Real.log N) ^ 135 ≤ (1 + Real.log N) ^ 135 :=
    pow_le_pow_left₀ hl.le (by linarith) 135
  have hratio : (Real.log N) ^ 136 / (1 + Real.log N) ^ 135 ≤ Real.log N := by
    rw [show (136 : ℕ) = 135 + 1 by decide, pow_succ]
    apply (div_le_iff₀ (pow_pos (by positivity : (0 : ℝ) < 1 + Real.log N) 135)).mpr
    calc
      (Real.log N) ^ 135 * Real.log N ≤
          (1 + Real.log N) ^ 135 * Real.log N :=
        mul_le_mul_of_nonneg_right hpow hl.le
      _ = Real.log N * (1 + Real.log N) ^ 135 := by ring
  exact hk'.trans hratio

/-- Cut3 controls every grid point at the N/log^2 scale, including the
initial part supplied by the elementary estimate. -/
private theorem grid_sample (hn : threshold ≤ N) (h : R70A17.Cut3 N)
    (hm : m ≤ N - 2) (hg : m = N - 2 ∨ R70A17.stride N ∣ m) :
    R70A17.discrepancy N m ≤ (N : ℝ) / (Real.log N) ^ 2 := by
  have hl : 2 ≤ Real.log N := by linarith only [K15.huge hn]
  have hp : 0 < Real.log N := by linarith only [hl]
  by_cases hy : R70A17.start N ≤ (m : ℝ)
  · have hs : slice N ⊆
        (Icc 1 ⌊Real.sqrt N / Real.log N ^ R64A17.endpoint threshold⌋₊).filter
          (fun q ↦ q.Coprime N) :=
      filter_subset_filter _
        (Icc_subset_Icc le_rfl (R64A17.level_bound le_rfl N hn))
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ ↦ abs_nonneg _)) ((h m hm hy hg).trans ?_)
    have hE : E 7 14000 ≤ N := by simpa only [threshold] using hn
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coefficient_e7 hE) (Nat.cast_nonneg N))
      (by positivity : 0 ≤ Real.log N ^ 3)).trans_eq ?_
    field_simp
  · refine (R70A17.early hn hm (le_of_not_ge hy)).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    rw [pow_succ (1 + Real.log N) 2, mul_comm _ (1 + Real.log N)]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hp.le (by linarith) 2)
      (sq_nonneg _) (by positivity)

/-- A sharper constant follows from the same Cut3 grid proof. The extra
margin is 5e-9 of H/10^150, obtained by retaining the exact 3/10^160 grid
allowance instead of rounding it to 2e-8. -/
theorem cut3_error_sharpened (hn : threshold ≤ N) (h : R70A17.Cut3 N) :
    totalErr N ≤ 2.000000015 * H N / 10^150 := by
  have hl : 2 ≤ Real.log N := by linarith only [K15.huge hn]
  have hp : 0 < Real.log N := by linarith only [hl]
  have hh : ∀ m : ℕ, m ≤ N - 2 → R70A17.start N ≤ (m : ℝ) →
      R70A17.discrepancy N m ≤ (3 / 10^160) * N / Real.log N := by
    intro m hm _
    let a := m / R70A17.stride N * R70A17.stride N
    let b := min (N - 2) (a + R70A17.stride N)
    have ha : a ≤ m := Nat.div_mul_le_self _ _
    have hb : m ≤ b := by
      apply le_min hm
      have hi := Nat.mod_lt m (R70A17.stride_pos hn)
      have hj := Nat.mod_add_div m (R70A17.stride N)
      rw [mul_comm (R70A17.stride N)] at hj
      unfold a
      omega
    have hd : R70A17.stride N ∣ a := dvd_mul_left _ _
    have hga := grid_sample hn h (ha.trans hm) (Or.inr hd)
    have hgb := grid_sample hn h (show b ≤ N - 2 from min_le_left _ _)
      (by unfold b; rcases min_choice (N - 2) (a + R70A17.stride N) with he | he
          · exact Or.inl he
          · rw [he]; exact Or.inr (dvd_add hd dvd_rfl))
    have hw : (b : ℝ) - a ≤ R70A17.stride N := by
      rw [sub_le_iff_le_add']
      exact_mod_cast (show b ≤ a + R70A17.stride N from min_le_right _ _)
    have hstride : (R70A17.stride N : ℝ) ≤
        (N : ℝ) / (1 + Real.log N) ^ 5 := by
      unfold R70A17.stride
      exact Nat.floor_le (by positivity)
    have hgap : ((b : ℝ) - a) * (1 + Real.log N) ^ 2 ≤
        (N : ℝ) / (Real.log N) ^ 2 := by
      refine (mul_le_mul_of_nonneg_right (hw.trans hstride)
        (sq_nonneg _)).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
        mul_assoc, show (5 : ℕ) = 2 + 3 by decide, pow_add]
      have hsq := (pow_le_pow_left₀ hp.le (by linarith : Real.log N ≤ 1 + Real.log N) 2).trans
        (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3))
      gcongr
    refine le_trans (by linarith only [R70A17.interpolate hn ha hb, hga, hgb, hgap] :
      R70A17.discrepancy N m ≤ 3 * ((N : ℝ) / Real.log N ^ 2)) ?_
    field_simp
    have hN : (0 : ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
    nlinarith only [K15.huge hn,
      mul_le_mul_of_nonneg_right (K15.huge hn) hN.le, hN]
  have hf := R70A17.flat_error hn (by norm_num) hh
  have hcoef : (1.54 : ℝ) * (3 / 10^160) ≤ 0.000000005 / 10^150 := by
    norm_num
  have hsmall :
      1.54 * (3 / 10^160) * H N ≤ 0.000000005 * (H N / 10^150) := by
    have hmul := mul_le_mul_of_nonneg_right hcoef (P13.hpos (above hn)).le
    convert hmul using 1 <;> ring
  linarith only [hf, hsmall]

#print axioms cut3_error_sharpened
end Article169.R71A16
