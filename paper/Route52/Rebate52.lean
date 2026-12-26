import Wider51
import Route52.L09

/-! An eventual upper bound for the singleton rebate at the wider sieve level. -/
noncomputable section
set_option autoImplicit false

namespace Article169.Rebate52
open Filter Finset Real Separated Weighted Wider51

/-- Discarding the nonnegative cost of the high sector leaves the late test bound. -/
theorem rebate_le_form {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    Diagonal51.rebate N ≤ lateForm N (testD N) (L09.gapWeights N (testD N)) (logAP N) := by
  classical
  unfold Diagonal51.rebate
  refine (sub_le_self _ (mul_nonneg (by norm_num) (sum_nonneg ?_))).trans (L09.gap_sum hn he)
  intro p hp
  have hpool : p ∈ Sift.pool N := (mem_filter.mp hp).1
  exact log_nonneg (by exact_mod_cast (mem_filter.mp (mem_filter.mp hpool).1).2.one_le)

/-- Regrouping the scaled tests costs one distribution error over the full modulus range. -/
theorem gap_error : ∀ᶠ N : ℕ in atTop, Even N →
    |lateForm N (testD N) (L09.gapWeights N (testD N)) (logAP N) -
      lateForm N (testD N) (L09.gapWeights N (testD N)) (density N)| ≤
        (1/10^140 + 1/10^150) * H N := by
  filter_upwards [Wider51.all_coefficients] with N ha he
  have hd : ∀ q ∈ Thin.latePrimes N, q * testD N q ^ 2 ≤ capN N := by
    intro q _
    rw [testD, sq, mul_comm]
    exact (Nat.mul_le_mul_right q (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)
  rw [Wider51.lateForm_eq hd, Wider51.lateForm_eq hd, ← sum_sub_distrib]
  simp only [← mul_sub]
  apply ha
  intro b hb
  have h := I04.lateC_le (N := N) (d := testD N) (v := L09.gapWeights N (testD N))
    (b := b) (mem_Icc.mp hb).1 (fun q _ s _ => L09.gapWeights_le he _ q s)
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by unfold tau; positivity))

/-- Each eligible late prime carries its own Selberg mass and unused tariff. -/
theorem rebate_upper : ∀ᶠ N : ℕ in atTop, Even N →
    Diagonal51.rebate N ≤
      (∑ q ∈ G19.late N, (max 9 (V20.debit (Tables.level N q)) -
        V20.debit (Tables.level N q)) * Z13.a q * Reserve51.unitMass N (Wider51.testD N q)) +
      (1/10^140 + 1/10^150) * H N := by
  filter_upwards [gap_error, eventually_ge_atTop threshold] with N herr hn he
  have h := (abs_le.mp (herr he)).2
  rw [L09.gap_density he (fun _ hq => later_pos hn (mem_filter.mp hq).1)] at h
  refine (rebate_le_form hn he).trans ?_
  rw [add_comm, ← sub_le_iff_le_add]
  simpa only [L09.gapRate, Reserve51.unitMass, ← mul_div_assoc] using h

end Article169.Rebate52
