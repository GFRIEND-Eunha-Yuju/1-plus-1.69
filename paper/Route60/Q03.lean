import Route60.Base60

/-! Payments on the non-anchor factors in the first three bands. The upper edge of
label two is 269/2000. Keeping the distance to this edge gives a refined lower bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.BQ03
open Finset Base57 Base59 Base60
variable {N p q : ℕ}

/-- An off-band hit is a prime divisor outside the first band. -/
theorem off_subset_rest (hp : p ∈ V20.survivors N) : off N p ⊆ rest N p := by
  intro q hq
  obtain ⟨ho,hd⟩ := mem_filter.mp hq
  obtain ⟨he,hn⟩ := mem_sdiff.mp ho
  have hm : 1 < N-p := (mem_filter.mp hp).2.1
  exact mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨BD05.early_prime N q he,hd,(zero_lt_one.trans hm).ne'⟩,
    fun hs ↦ hn (mem_filter.mp hs).1⟩

/-- The strict upper endpoint follows directly from the definition of the label. -/
theorem off_size (hq : q ∈ off N p) : V04.size N q < 0.1345 := by
  have hl : Tables.level N q < 3 :=
    (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hq).1).1).2
  have he : Range52.edge 3 = 0.1345 := by norm_num [Range52.edge, Tables.edges, List.getD]
  rw [← he]
  exact lt_of_not_ge fun h ↦ hl.not_ge
    ((V18.le_level_iff (by decide : 1 ≤ 3) (by decide)).mpr h)

/-- Retain the full excess over the uniform payment for each counted divisor. -/
theorem debit_with_gap
    (hcard : ∀ p ∈ V20.survivors N, Base60.b N p = (off N p).card) :
    0.16 * hitsOne N + (∑ p ∈ single N, ∑ q ∈ off N p, (0.1345 - V04.size N q)) ≤
      debit N := by
  rw [hitsOne, mul_sum, ← sum_add_distrib, debit]
  refine sum_le_sum fun p hp ↦ ?_
  have hv : p ∈ V20.survivors N := (mem_inter.mp (mem_filter.mp hp).1).1
  rw [hcard p hv, mul_comm (0.16 : ℝ), ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (off_subset_rest hv)
    (fun _ _ _ ↦ le_max_left _ _))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← add_sub_assoc, show (0.16 : ℝ) + 0.1345 = 0.2945 by norm_num]
  exact le_max_right _ _

/-- Each hit outside the first band pays at least 0.2945 - 0.1345. -/
theorem debit_lower
    (hcard : ∀ p ∈ V20.survivors N, Base60.b N p = (off N p).card) :
    0.16 * hitsOne N ≤ debit N :=
  (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦
    sum_nonneg fun _ hq ↦ sub_nonneg.mpr (off_size hq).le)).trans (debit_with_gap hcard)

end Article169.BQ03
