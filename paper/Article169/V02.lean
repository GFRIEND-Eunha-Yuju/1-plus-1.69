import Article169.U07

/-! Signed first losses relative to the surviving pool. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.V02
open Finset Sift U07

/-- Excess loss at `q`, relative to the mass surviving all smaller sieve primes. -/
def localError (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (q : ℕ) : ℝ :=
  firstLoss N s w q - sumAP N (s.filter (· < q)) w / ((q : ℝ) - 1)

private theorem prefix_insert {a q : ℕ} (s : Finset ℕ) (h : q ≤ a) :
    (insert a s).filter (· < q) = s.filter (· < q) := by
  rw [filter_insert, ite_eq_right (not_lt.mpr h)]

private theorem density_insert {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) :
    Q11.density (insert a s) = Q11.density s * (1 - 1 / ((a : ℝ) - 1)) := by
  unfold Q11.density
  rw [prod_insert ha, mul_comm]

/-- Each signed error is multiplied only by the Euler factors of later primes. -/
theorem sumAP_eq (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (hs : ∀ q ∈ s, q.Prime) :
    sumAP N s w = (∑ p ∈ pool N, w p) * Q11.density s -
      ∑ q ∈ s, localError N s w q * Q11.density (s.filter (q < ·)) := by
  induction s using Finset.induction_on_max with
  | empty => simp [buchstab N ∅ w hs, Q11.density]
  | @insert a s h ih =>
    have ha : a ∉ s := fun he ↦ lt_irrefl a (h a he)
    have hp : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (mem_insert_of_mem hq)
    have step : sumAP N (insert a s) w = sumAP N s w - firstLoss N (insert a s) w a := by
      have same : ∀ q ∈ s, firstLoss N (insert a s) w q = firstLoss N s w q := by
        intro q hq
        unfold firstLoss
        rw [prefix_insert s (h q hq).le]
      rw [buchstab _ _ _ hs, sum_insert ha, sum_congr rfl same, buchstab _ _ _ hp, sub_sub,
        add_comm (firstLoss N (insert a s) w a)]
    have pre : (insert a s).filter (· < a) = s := by
      rw [prefix_insert s le_rfl]
      exact filter_true_of_mem h
    have post : (insert a s).filter (a < ·) = ∅ := by
      rw [filter_insert, ite_eq_right (lt_irrefl _)]
      exact filter_false_of_mem fun q hq ↦ (h q hq).not_gt
    have damp : ∀ q ∈ s,
        localError N (insert a s) w q * Q11.density ((insert a s).filter (q < ·)) =
          localError N s w q * Q11.density (s.filter (q < ·)) * (1 - 1 / ((a : ℝ) - 1)) := by
      intro q hq
      have hne : a ∉ s.filter (q < ·) := fun he ↦ ha (mem_filter.mp he).1
      unfold localError firstLoss
      rw [prefix_insert s (h q hq).le, filter_insert, ite_eq_left (h q hq), density_insert hne,
        mul_assoc]
    rw [step, sum_insert ha, sum_congr rfl damp, ← sum_mul, post, density_insert ha,
      show Q11.density ∅ = 1 by simp [Q11.density], mul_one, localError, pre, ih hp]
    ring

/-- Upper bounds on the local errors suffice for a lower bound with signed weights. -/
theorem lower_of_local_le (N : ℕ) (s : Finset ℕ) (w E : ℕ → ℝ) (hs : ∀ q ∈ s, q.Prime)
    (hE : ∀ q ∈ s, localError N s w q ≤ E q) :
    (∑ p ∈ pool N, w p) * Q11.density s -
      (∑ q ∈ s, E q * Q11.density (s.filter (q < ·))) ≤ sumAP N s w := by
  rw [sumAP_eq N s w hs]
  apply sub_le_sub_left
  exact sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right (hE q hq)
    (Q11.density_nonneg _ fun r hr ↦ hs r (mem_filter.mp hr).1)

/-- The pooled target is equivalent to a single bound on the damped signed errors. -/
theorem pooled_iff (N : ℕ) (er : ℝ) :
    Joint.Pooled N er ↔
      (∑ q ∈ small N ordinary, localError N (small N ordinary) (Joint.combined N) q *
        Q11.density ((small N ordinary).filter (q < ·))) ≤
      (∑ p ∈ pool N, Joint.combined N p) * Q11.density (small N ordinary) -
        (R - 18 * er) * H N := by
  rw [Joint.pooled_iff N er 0, ← euler, sumAP_eq _ _ _ (is_prime N ordinary), le_sub_comm]

end Article169.V02
