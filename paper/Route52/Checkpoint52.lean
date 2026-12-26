import Route52.Relax52
import Route52.J11a
import Route52.J14a
import Route52.J18a

/-! A numerical lower bound on the actual pooled sum. The remaining
deductions can also be tested in aggregate against an explicit allowance. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Checkpoint52
open Finset Filter Sift Joint
variable {N : ℕ}

def score (N : ℕ) := sumAP N (small N ordinary) (combined N)
def deductions (N : ℕ) := -(∑ p ∈ pool N, Sift.indicator (small N ordinary) (N-p) *
    U04.correction N p)

theorem decomposition (N : ℕ) : score N = 18 * Book52.sift N ordinary - deductions N := by
  unfold score Book52.sift deductions
  simp only [expand _ _ _ (is_prime N ordinary),U04.combined_eq,sub_neg_eq_add,
    mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  ring

theorem finite (hn : threshold ≤ N) (he : Even N) :
    -3347.13 * H N ≤ score N ∧ Pricing.Upper N 10.205094 :=
  ⟨J14a.floor_original hn he,J18a.upper hn he⟩

theorem lower : ∀ᶠ N : ℕ in atTop, Even N → -3306.25225746 * H N < score N := by
  filter_upwards [J11a.survivors_eventually,eventually_ge_atTop threshold] with N h hn he
  exact lt_of_lt_of_le (by linarith only [h he])
    ((le_max_right _ _).trans (J14a.original_lower hn he))

theorem pooled : ∀ᶠ N : ℕ in atTop, Even N → Pooled N 188.922148 := by
  filter_upwards [lower,eventually_ge_atTop threshold] with N h hn he
  refine ⟨(small N ordinary).card, ?_⟩
  rw [full_lower]
  exact (mul_le_mul_of_nonneg_right (by norm_num [R] :
    R - 18 * 188.922148 ≤ -3306.25225746) (P13.hpos (above hn)).le).trans (h he).le

/-- Only the weighted net deductions enter here. No individual row estimate
or separate shifted rough bound is required by this criterion. -/
theorem sufficient (hn : threshold ≤ N)
    (h₀ : 9.74131903 * H N < Book52.sift N ordinary)
    (h : deductions N ≤ 80.99776326 * H N) :
    Pooled N (23333 / 10^9) := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [full_lower]
  change _ ≤ score N
  rw [decomposition]
  unfold R
  linarith only [h₀,h,P13.hpos (above hn)]

theorem reduction : ∀ᶠ N : ℕ in atTop, Even N →
    deductions N ≤ 80.99776326 * H N →
    Transfer52.Active N (5/10^6) → Pricing.Upper N (1/10^5) →
    (3439258:ℝ) / 10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [J11a.rough_eventually,eventually_ge_atTop threshold] with N h hn he hd ha hu
  have ht := Transfer52.transfer hn (sufficient hn (h he) hd) (by norm_num) ha hu
    (c:=3439258/10^12) (by norm_num)
  linarith only [ht,J07a.credit_nonneg N,V17.saving_nonneg N]

end Article169.Checkpoint52
