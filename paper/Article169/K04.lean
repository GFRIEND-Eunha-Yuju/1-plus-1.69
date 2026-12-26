import Article169.Credit

/-! Tail bounds for first losses and signed local errors on the prime pool. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.K04
open Finset Sift U07

/-- The sieve in force just before the cutoff z. -/
def «prefix» (s : Finset ℕ) (z : ℕ) := s.filter (· < z)

private theorem prefix_prime {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (z : ℕ) :
    ∀ q ∈ «prefix» s z, q.Prime :=
  fun q hq => hs q (mem_filter.mp hq).1

private theorem nested (s : Finset ℕ) {z q : ℕ} (h : z ≤ q) :
    «prefix» («prefix» s q) z = «prefix» s z := by
  ext r
  simp only [«prefix», mem_filter]
  exact ⟨fun hr => ⟨hr.1.1, hr.2⟩, fun hr => ⟨⟨hr.1, hr.2.trans_le h⟩, hr.2⟩⟩

private theorem mass_nonneg (N : ℕ) {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime)
    (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) : 0 ≤ sumAP N s w := by
  rw [expand _ _ _ hs]
  refine sum_nonneg fun p _ => mul_nonneg ?_ (hw p)
  unfold indicator
  split <;> simp

private theorem loss_nonneg (N : ℕ) {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (q : ℕ) :
    0 ≤ firstLoss N s (fun _ => 1) q := by
  exact mass_nonneg N (prefix_prime hs q) _ (fun p => by split <;> simp)

/-- Cancelling the early losses gives an exact identity for signed weights. -/
theorem late_loss_eq (N : ℕ) (s : Finset ℕ) (z : ℕ) (w : ℕ → ℝ)
    (hs : ∀ q ∈ s, q.Prime) :
    (∑ q ∈ s with z ≤ q, firstLoss N s w q) =
      sumAP N («prefix» s z) w - sumAP N s w := by
  have cut : s.filter (z ≤ ·) = s \ «prefix» s z := by
    ext q
    simp only [«prefix», mem_filter, mem_sdiff, not_and, not_lt]
    tauto
  have early : (∑ q ∈ «prefix» s z, firstLoss N («prefix» s z) w q) =
      ∑ q ∈ «prefix» s z, firstLoss N s w q := by
    refine sum_congr rfl fun q hq => ?_
    unfold firstLoss
    rw [show («prefix» s z).filter (· < q) = s.filter (· < q) from
      nested s (mem_filter.mp hq).2.le]
  rw [cut, sum_sdiff_eq_sub (show «prefix» s z ⊆ s from filter_subset _ _),
    buchstab _ _ _ (prefix_prime hs z), buchstab _ _ _ hs, early]
  abel

/-- The late losses spend at most the mass surviving the strict prefix. -/
theorem late_loss (N : ℕ) (s : Finset ℕ) (z : ℕ) (hs : ∀ q ∈ s, q.Prime) :
    (∑ q ∈ s with z ≤ q, firstLoss N s (fun _ => 1) q) ≤
      sumAP N («prefix» s z) (fun _ => 1) := by
  rw [late_loss_eq _ _ _ _ hs]
  exact sub_le_self _ (mass_nonneg N hs _ fun _ => zero_le_one)

/-- Enlarging the prefix can only decrease the surviving mass. -/
theorem prefix_anti (N : ℕ) (s : Finset ℕ) {z q : ℕ}
    (hs : ∀ r ∈ s, r.Prime) (h : z ≤ q) :
    sumAP N («prefix» s q) (fun _ => 1) ≤ sumAP N («prefix» s z) (fun _ => 1) := by
  have e := late_loss_eq N _ z (fun _ => 1) (prefix_prime hs q)
  rw [nested s h] at e
  rw [← sub_nonneg, ← e]
  exact sum_nonneg fun r _ => loss_nonneg N (prefix_prime hs q) r

/-- The actual losses and the local model are charged to the same prefix mass. -/
theorem late_error (N : ℕ) (s : Finset ℕ) (z : ℕ) (hs : ∀ q ∈ s, q.Prime) :
    (∑ q ∈ s with z ≤ q, |V02.localError N s (fun _ => 1) q|) ≤
      (1 + ∑ q ∈ s with z ≤ q, 1 / ((q : ℝ) - 1)) *
        sumAP N («prefix» s z) (fun _ => 1) := by
  rw [add_mul, one_mul, sum_mul]
  refine le_trans ?_ (add_le_add (late_loss N s z hs) le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq, hz⟩ := mem_filter.mp hq
  have hd : 0 ≤ (q : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (hs q hq).one_le)
  have hm := mass_nonneg N (prefix_prime hs q) (fun _ => 1) (fun _ => zero_le_one)
  unfold «prefix» at hm
  rw [V02.localError]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (loss_nonneg N hs q), abs_of_nonneg (div_nonneg hm hd),
    div_mul_eq_mul_div, one_mul]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (prefix_anti N s hs hz) hd)

end Article169.K04
