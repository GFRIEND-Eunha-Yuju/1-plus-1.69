import Route52.L16
import Route52.Rebate52
import Route52.L10

/-! Cancel the tariff excess at each late prime before comparing Selberg masses. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.Pay52
open Finset Filter Wider51 Reserve51 Tables V20

variable {N : ℕ}

/-- At the original late cutoffs, refunding the excess leaves exactly the debit. -/
theorem mainTerm_add_gap_eq (N : ℕ) :
    Wider51.mainTerm N +
        (∑ q ∈ G19.late N, (Band.tariff N q - debit (level N q)) * Z13.a q *
          unitMass N (testD N q)) =
      18 * unitMass N (cutD N) * (1 - Separated.deficit N (cutD N)) -
        ∑ q ∈ G19.late N, debit (level N q) * Z13.a q * unitMass N (testD N q) := by
  unfold Wider51.mainTerm unitMass
  simp only [sub_mul, sum_sub_distrib]
  simp only [← mul_div_assoc]
  abel

/-- The remaining debits are nonnegative, so the common cutoff lowers their sum. -/
theorem debit_sum_le (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, debit (level N q) * Z13.a q) * unitMass N (cutD N) ≤
      ∑ q ∈ G19.late N, debit (level N q) * Z13.a q * unitMass N (testD N q) := by
  rw [sum_mul]
  refine sum_le_sum fun q hq => ?_
  have hl : q ∈ Thin.latePrimes N := (mem_filter.mp hq).1
  refine mul_le_mul_of_nonneg_left
    (L16.unitMass_anti he (later_pos hn hl) (L16.testD_le_cutD hn hl)) ?_
  exact mul_nonneg (debit_bounds _).1 (div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast (F18.mem_late.mp hl).1.one_le)))

/-- The total increase in the common coefficient is the eligible tariff excess. -/
theorem debit_coefficient_lt (hn : threshold ≤ N) :
    G19.coefficient N (fun q => debit (level N q)) <
      G19.coefficient N (Band.tariff N) + 0.9262627895554 := by
  have h := L10.eligible_lt hn
  simp only [sub_mul, sum_sub_distrib] at h
  unfold G19.coefficient
  linarith only [h]

/-- The finite comparison keeps the early deficit and the full precision of the gap bound. -/
theorem mainTerm_add_gap_le (hn : threshold ≤ N) (he : Even N) :
    Wider51.mainTerm N +
        (∑ q ∈ G19.late N, (Band.tariff N q - debit (level N q)) * Z13.a q *
          unitMass N (testD N q)) ≤
      (G19.coefficient N (Band.tariff N) + 0.9262627895554 -
        18 * Separated.deficit N (cutD N)) * unitMass N (cutD N) := by
  rw [mainTerm_add_gap_eq]
  refine (sub_le_sub le_rfl (debit_sum_le hn he)).trans ?_
  have hm : 0 ≤ unitMass N (cutD N) :=
    div_nonneg (Nat.cast_nonneg _) (I11.mass_positive he (first_pos hn)).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (sub_le_sub (debit_coefficient_lt hn).le (le_refl (18 * Separated.deficit N (cutD N)))) hm)
  unfold G19.coefficient
  ring

/-- The rebate costs only the common tariff excess and one distribution error. -/
theorem mainTerm_add_rebate_le_sharp : ∀ᶠ N : ℕ in atTop, Even N →
    Wider51.mainTerm N + Diagonal51.rebate N ≤
      (G19.coefficient N (Band.tariff N) + 0.9262627895554 -
        18 * Separated.deficit N (cutD N)) * unitMass N (cutD N) +
      (1/10^140 + 1/10^150) * H N := by
  filter_upwards [Rebate52.rebate_upper, eventually_ge_atTop threshold] with N hr hn he
  refine (add_le_add le_rfl (hr he)).trans ?_
  rw [← add_assoc]
  refine add_le_add (le_trans (le_of_eq ?_) (mainTerm_add_gap_le hn he)) le_rfl
  refine congrArg (Wider51.mainTerm N + ·) (sum_congr rfl fun q hq => ?_)
  have hl := (F18.mem_late.mp (mem_filter.mp hq).1).2.1
  rw [Band.tariff, ite_eq_right hl.not_gt]

/-- Rounded common coefficient bound for the wider main term including the rebate. -/
theorem mainTerm_add_rebate_le : ∀ᶠ N : ℕ in atTop, Even N →
    Wider51.mainTerm N + Diagonal51.rebate N ≤
      (G19.coefficient N (Band.tariff N) + 0.927) * unitMass N (cutD N) +
      (1/10^140 + 1/10^150) * H N := by
  filter_upwards [mainTerm_add_rebate_le_sharp, eventually_ge_atTop threshold] with N h hn he
  have hm : 0 ≤ unitMass N (cutD N) :=
    div_nonneg (Nat.cast_nonneg _) (I11.mass_positive he (first_pos hn)).le
  refine (h he).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hm) le_rfl)
  exact (sub_le_self _ (mul_nonneg (by norm_num) (L16.deficit_nonneg he))).trans
    (add_le_add le_rfl (by norm_num))

end Article169.Pay52
