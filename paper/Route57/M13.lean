import Route57.Anchor57
import Route55.Prime55
import Route55.L14

/-! Exact survivor counts for the initial prime and the remaining marked pairs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.BM13
open Finset
variable {N : ℕ}

/-- A prime in the initial band contributes once per surviving complement it divides. -/
theorem count (N : ℕ) :
    (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card : ℝ)) = J12a.bandCount N 0 := by
  rw [BL14.bandCount_eq]
  exact sum_congr rfl fun p _ => by rw [BL14.hits, sum_boole, Anchor57.start]

/-- The two prime conditions are equivalent to divisibility by their set modulus. -/
theorem actual_of_pair {i : ℕ} {x : ℕ × ℕ} (hx : x ∈ Anchor57.pairs N i) :
    Anchor57.actual N x = ∑ p ∈ V20.survivors N,
      if x.1 ∣ N-p ∧ x.2 ∣ N-p then (1:ℝ) else 0 := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hx).1
  have prime {j q : ℕ} (hq : q ∈ J12a.band N j) : q.Prime :=
    (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have hs : ∀ q ∈ ({x.1,x.2} : Finset ℕ), q.Prime := by
    simp [prime ha,prime hb]
  rw [Anchor57.actual, ← Prime55.count_eq, S14.count, ← sum_boole]
  refine sum_congr rfl fun p _ => ?_
  have h : Sift.modulus {x.1,x.2} ∣ N-p ↔ x.1 ∣ N-p ∧ x.2 ∣ N-p :=
    (Q10.forall_dvd_iff_prod_dvd _ (N-p) hs).symm.trans (by simp)
  simp only [h]

/-- Threshold form for use in the marked-prime ledger. -/
theorem actual (hn : threshold ≤ N) {i : ℕ} {x : ℕ × ℕ} (hx : x ∈ Anchor57.pairs N i) :
    Anchor57.actual N x = ∑ p ∈ V20.survivors N,
      if x.1 ∣ N-p ∧ x.2 ∣ N-p then (1:ℝ) else 0 := by
  exact (fun _ : threshold ≤ N => actual_of_pair hx) hn

end Article169.BM13
