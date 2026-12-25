import Article169.Joint

/-! Finite Buchstab decomposition of the signed pool. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.U07
open Sift

/-- The least member of `s` dividing `m` takes the entire lost weight. -/
theorem least_divisor_sum (s : Finset ℕ) (m : ℕ) (x : ℝ) :
    (∑ q ∈ s, indicator (s.filter (· < q)) m * (if q ∣ m then x else 0)) =
      x - indicator s m * x := by
  by_cases h : ∀ q ∈ s, ¬q ∣ m
  · rw [show indicator s m = 1 by exact ite_eq_left h, one_mul, sub_self]
    exact Finset.sum_eq_zero fun q hq => by rw [ite_eq_right (h q hq), mul_zero]
  rw [show indicator s m = 0 by exact ite_eq_right h, zero_mul, sub_zero]
  push Not at h
  obtain ⟨a, ha, hd⟩ := h
  let t := s.filter (· ∣ m)
  have ht : t.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hd⟩⟩
  let q := t.min' ht
  obtain ⟨hq, hdiv⟩ := Finset.mem_filter.mp (t.min'_mem ht)
  have least (r : ℕ) (hr : r ∈ s) (hd : r ∣ m) : q ≤ r :=
    t.min'_le r (Finset.mem_filter.mpr ⟨hr, hd⟩)
  rw [Finset.sum_eq_single_of_mem q hq]
  · have hfirst : indicator (s.filter (· < q)) m = 1 := by
      apply ite_eq_left
      intro r hr hrd
      obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hr
      exact (least r hs hrd).not_gt hlt
    rw [hfirst, ite_eq_left hdiv, one_mul]
  · intro r hr hne
    by_cases hd' : r ∣ m
    · have hzero : indicator (s.filter (· < r)) m = 0 := by
        apply ite_eq_right
        intro he
        exact he q (Finset.mem_filter.mpr ⟨hq, lt_of_le_of_ne (least r hr hd') hne.symm⟩) hdiv
      rw [hzero, zero_mul]
    rw [ite_eq_right hd', mul_zero]

/-- Sift the class `p ≡ N (mod q)` only by primes strictly below `q`. -/
def firstLoss (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (q : ℕ) : ℝ :=
  sumAP N (s.filter (· < q)) (fun p => if q ∣ N-p then w p else 0)

theorem firstLoss_eq (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ)
    (hs : ∀ q ∈ s, q.Prime) (q : ℕ) :
    firstLoss N s w q = ∑ p ∈ pool N,
      indicator (s.filter (· < q)) (N-p) * (if q ∣ N-p then w p else 0) :=
  expand _ _ _ (fun r hr => hs r (Finset.mem_filter.mp hr).1)

/-- Exact for signed weights, including the empty sieve. -/
theorem buchstab (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (hs : ∀ q ∈ s, q.Prime) :
    sumAP N s w = (∑ p ∈ pool N, w p) - ∑ q ∈ s, firstLoss N s w q := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, expand N s w hs,
    ← Finset.sum_sub_distrib]
  simp only [firstLoss_eq N s w hs]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => least_divisor_sum s (N-p) (w p)

/-- Dropping the earlier sieve gives a one-prime lower bound, possibly negative. -/
theorem lower_ap (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (hs : ∀ q ∈ s, q.Prime)
    (hw : ∀ p ∈ pool N, 0 ≤ w p) :
    (∑ p ∈ pool N, w p) - ∑ q ∈ s, ap N w q ≤ sumAP N s w := by
  rw [buchstab N s w hs]
  apply sub_le_sub_left
  refine Finset.sum_le_sum fun q _ => ?_
  rw [firstLoss_eq N s w hs, ap]
  refine Finset.sum_le_sum fun p hp => ?_
  have hl := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  simp only [← Q10.dvd_sub_iff_modEq hl.le]
  unfold indicator
  split
  · rw [one_mul]
  rw [zero_mul]
  split
  · exact hw p hp
  · exact le_rfl

/-- The pooled target is exactly a budget on the signed first losses. -/
theorem pooled_iff (N : ℕ) (er : ℝ) :
    Joint.Pooled N er ↔
      (∑ q ∈ small N ordinary, firstLoss N (small N ordinary) (Joint.combined N) q) ≤
        (∑ p ∈ pool N, Joint.combined N p) - (R - 18 * er) * H N := by
  rw [Joint.pooled_iff N er 0, ← euler, buchstab _ _ _ (is_prime N ordinary),
    le_sub_comm]

end Article169.U07
