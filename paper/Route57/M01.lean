import Route57.Anchor57
import Route57.G01

/-! Transpose the anchor and the remaining charges separately. Pairs are
ordered, so two distinct anchors in band zero give two contributions. -/
set_option autoImplicit false
namespace Article169.BM01
open Finset Anchor57 Base57

variable {N p i : ℕ} {x : ℕ × ℕ}

/-- Each band-zero divisor supplies one copy of the starting credit. -/
theorem start_sum (N : ℕ) :
    (∑ p ∈ V20.survivors N, ∑ _r ∈ start N p, (0.265 : ℝ)) =
      0.265 * J12a.bandCount N 0 := by
  simp only [start, sum_filter, Band55.count_band, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- The progression for the pair modulus counts the simultaneous hits. -/
theorem actual_eq (hx : x ∈ pairs N i) :
    actual N x = (((V20.survivors N).filter fun p =>
      x.1 ∣ N-p ∧ x.2 ∣ N-p).card : ℝ) := by
  obtain ⟨hr, hq⟩ := mem_product.mp (mem_filter.mp hx).1
  have prime {j q : ℕ} (h : q ∈ J12a.band N j) : q.Prime :=
    (F18.mem_late.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have ht : ∀ q ∈ ({x.1, x.2} : Finset ℕ), q.Prime := by
    simp [prime hr, prime hq]
  rw [actual, ← Prime55.count_eq, S14.count]
  congr 2
  ext p
  rw [mem_filter, mem_filter, Sift.modulus, ← Q10.forall_dvd_iff_prod_dvd _ _ ht]
  simp

/-- Transpose one band of ordered pairs without identifying the two orientations. -/
theorem paid_eq (N i : ℕ) :
    paid N i = ∑ p ∈ V20.survivors N, ∑ r ∈ start N p, ∑ q ∈ J12a.band N i,
      if r ≠ q ∧ q ∣ N-p then pay N q else 0 := by
  have row (x : ℕ × ℕ) (hx : x ∈ pairs N i) :
      pay N x.2 * actual N x = ∑ p ∈ V20.survivors N,
        if x.1 ∣ N-p ∧ x.2 ∣ N-p then pay N x.2 else 0 := by
    rw [actual_eq hx, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [paid, sum_congr rfl row, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [pairs, sum_filter, sum_product, start, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : r ∣ N-p <;> simp [hr, ite_and]

/-- Removing the anchor from the prime factors deletes just the diagonal. -/
theorem side_eq (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) (r : ℕ) :
    side N p r = ∑ i ∈ range 16, ∑ q ∈ J12a.band N i,
      if r ≠ q ∧ q ∣ N-p then pay N q else 0 := by
  have hm : ∀ q ∈ G19.late N, Tables.level N q ∈ range 16 := fun _ hq =>
    mem_range.mpr ((F09.level_lt_iff hn).mpr (F18.mem_late.mp (mem_filter.mp hq).1).2.2)
  have hs : (((N-p).primeFactors.erase r).filter fun q => 0 < pay N q) =
      ((G19.late N).filter fun q => r ≠ q ∧ q ∣ N-p) := by
    ext q
    have h := Finset.ext_iff.mp (BG01.paid_factors hn hp) q
    simp only [mem_filter, mem_erase] at h ⊢
    rw [and_assoc, h, ne_comm]
    tauto
  unfold J12a.band
  rw [sum_fiberwise_of_maps_to (g := Tables.level N) hm, ← sum_filter, ← hs, side]
  exact (sum_filter_of_ne fun q _ h => lt_of_le_of_ne (BG01.pay_nonneg N q) (Ne.symm h)).symm

theorem sum_side (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, ∑ r ∈ start N p, side N p r) =
      ∑ i ∈ range 16, paid N i := by
  simp only [paid_eq]
  rw [sum_comm (s := range 16)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm (s := range 16)]
  exact sum_congr rfl fun r _ => side_eq hn hp r

theorem mass (hn : threshold ≤ N) :
    Anchor57.mass N = 0.265 * J12a.bandCount N 0 - ∑ i ∈ range 16, Anchor57.paid N i := by
  simp only [Anchor57.mass, weight, sum_sub_distrib, start_sum, sum_side hn]

end Article169.BM01
