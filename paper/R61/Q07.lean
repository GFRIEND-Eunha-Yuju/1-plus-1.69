import R61.Base61

/-! The middle-strip debit is an actual-prime correction for the shifted
single-anchor sum. The remaining numerical estimate is isolated explicitly. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000
open scoped Classical

namespace Article169.Q07
open Finset Article169.Base61 Article169.Base59 Article169.BM19
  Article169.Anchor57 Article169.Shift59 Article169.BQ18

variable {N p q : ℕ}

private theorem strip_prime (hq : q ∈ BQ12.strip N) : q.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1

private theorem sum_filter_transpose (S T : Finset ℕ) (N : ℕ)
    (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ S, ∑ q ∈ T.filter (fun q => q ∣ N - p), f p q) =
      ∑ q ∈ T, ∑ p ∈ S.filter (fun p => q ∣ N - p), f p q := by
  simp only [sum_filter]
  rw [sum_comm]

/-- A middle-strip divisor of a single anchor is a genuine non-anchor
prime factor of the complement. -/
theorem middle_subset_rest (hp : p ∈ single N) (hq : q ∈ middle N p) :
    q ∈ rest N p := by
  have hpN : p < N := by
    have hm := (mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1).2.1
    omega
  have hs : q ∈ BQ12.strip N := (mem_filter.mp hq).1
  have hd : q ∣ N - p := (mem_filter.mp hq).2
  have hqfactor : q ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨strip_prime hs,hd,Nat.sub_ne_zero_of_lt hpN⟩
  have hnot : q ∉ start N p := by
    intro hqstart
    have hb := (mem_filter.mp hqstart).1
    have hzero := (mem_filter.mp hb).2
    have hthree := (mem_filter.mp hs).2.1
    omega
  unfold Base59.rest
  exact mem_sdiff.mpr ⟨hqfactor,hnot⟩

/-- The part of the middle-strip debit carried by long complements. -/
def longMidDebit (N : ℕ) : ℝ :=
  ∑ p ∈ long N, ∑ q ∈ middle N p, Base57.pay N q

/-- The debit is exactly a weighted incidence sum over actual strip primes.
The inner cardinality counts long single-anchor complements hit by q. -/
theorem longMidDebit_transpose (N : ℕ) :
    longMidDebit N =
      ∑ q ∈ BQ12.strip N,
        Base57.pay N q *
          ((long N).filter (fun p => q ∣ N - p)).card := by
  unfold longMidDebit
  calc
    (∑ p ∈ long N, ∑ q ∈ middle N p, Base57.pay N q) =
        ∑ q ∈ BQ12.strip N,
          ∑ p ∈ (long N).filter (fun p => q ∣ N - p), Base57.pay N q := by
      simpa only [middle] using
        (sum_filter_transpose (long N) (BQ12.strip N) N
          (fun _ q => Base57.pay N q))
    _ = ∑ q ∈ BQ12.strip N,
        Base57.pay N q *
          ((long N).filter (fun p => q ∣ N - p)).card := by
      apply sum_congr rfl
      intro q hq
      rw [sum_const, nsmul_eq_mul]
      ring

theorem longMidDebit_le_rest (N : ℕ) :
    longMidDebit N ≤ ∑ p ∈ long N, ∑ q ∈ rest N p, Base57.pay N q := by
  unfold longMidDebit
  refine sum_le_sum fun p hp => ?_
  apply sum_le_sum_of_subset_of_nonneg
    (fun q hq => middle_subset_rest (mem_filter.mp hp).1 hq)
  intro q hq _
  unfold Base57.pay Base57.y
  positivity

/-- Every long complement pays at least its middle-strip debit, leaving only
the first-band card term. -/
theorem shifted_add_longMidDebit_le (N : ℕ) :
    Shift59.shiftedNet N 0.2945 + longMidDebit N ≤
      0.5775 * ((long N).card : ℝ) := by
  rw [Shift59.shiftedNet, longMidDebit, ← sum_add_distrib]
  calc
    (∑ p ∈ long N,
        ((BM19.boosted N p + 0.2945) +
          (∑ q ∈ middle N p, Base57.pay N q))) ≤
        ∑ p ∈ long N, (0.5775 : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have hs : p ∈ single N := (mem_filter.mp hp).1
      have hw := side_weight hs
      have ha := anchor_range hs
      have hrest :
          (∑ q ∈ middle N p, Base57.pay N q) ≤
            ∑ q ∈ rest N p, Base57.pay N q := by
        exact sum_le_sum_of_subset_of_nonneg
          (fun q hq => middle_subset_rest hs hq)
          (fun q hq _ => by
            unfold Base57.pay Base57.y
            positivity)
      have hw' :
          BM19.boosted N p + 0.2945 =
            0.4725 + BN19.anchorSum N p -
              ∑ q ∈ rest N p, Base57.pay N q := by
        simpa [Base57.pay,Base57.y] using hw
      linarith only [hw',ha.2,hrest]
    _ = 0.5775 * ((long N).card : ℝ) := by
      rw [sum_const,nsmul_eq_mul]
      ring

/-- The target follows once the actual-prime middle debit closes the
remaining numerical gap. -/
theorem shifted_upper_of_actual_prime_estimate
    (hactual :
      0.5775 * ((long N).card : ℝ) - longMidDebit N ≤
        0.73315721247 * H N) :
    Shift59.shiftedNet N 0.2945 ≤ 0.73315721247 * H N := by
  linarith only [shifted_add_longMidDebit_le N,hactual]

/-- The same target in the transposed weighted actual-prime form. -/
theorem shifted_upper_of_weighted_actual_prime_estimate
    (hactual :
      0.5775 * ((long N).card : ℝ) -
          ∑ q ∈ BQ12.strip N,
            Base57.pay N q *
              ((long N).filter (fun p => q ∣ N - p)).card ≤
        0.73315721247 * H N) :
    Shift59.shiftedNet N 0.2945 ≤ 0.73315721247 * H N := by
  apply shifted_upper_of_actual_prime_estimate
  rw [longMidDebit_transpose]
  exact hactual

end Article169.Q07

