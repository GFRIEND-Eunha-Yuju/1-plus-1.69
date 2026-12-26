import Article169

/-! Upper bounds for the singleton rebate from independently truncated late tests. -/
noncomputable section
set_option autoImplicit false

namespace Article169.L09
open Finset Real Separated Thin Band

variable {N p q : ℕ} {d : ℕ → ℕ} {w : ℕ → Weights} {b : ℕ → ℝ}

/-- The unused part of the tariff on a singleton hit. -/
def gapRate (N q : ℕ) : ℝ :=
  max 9 (V20.debit (Tables.level N q)) - V20.debit (Tables.level N q)

theorem gapRate_nonneg (N q : ℕ) : 0 ≤ gapRate N q :=
  sub_nonneg.mpr (le_max_right _ _)

theorem gapRate_le_tariff (N q : ℕ) : gapRate N q ≤ tariff N q := by
  refine le_trans ?_ (G02.tariff_bounds N q).1
  rw [gapRate, sub_le_iff_le_add, max_le_iff]
  exact ⟨le_add_of_nonneg_right (V20.debit_bounds _).1, le_add_of_nonneg_left (by norm_num)⟩

private theorem tariff_pos (N q : ℕ) : 0 < tariff N q :=
  lt_of_lt_of_le (by norm_num) (G02.tariff_bounds N q).1

/-- Scaling both copies of the test replaces the tariff by the rate b. -/
def scaled (N : ℕ) (b : ℕ → ℝ) (w : ℕ → Weights) (q : ℕ) : Weights :=
  fun s => √(b q / tariff N q) * w q s

private theorem scale_sq (hb : 0 ≤ b q) :
    tariff N q * (√(b q / tariff N q)) ^ 2 = b q := by
  rw [Real.sq_sqrt (div_nonneg hb (tariff_pos N q).le), mul_div_cancel₀ _ (tariff_pos N q).ne']

/-- The same change of rate works for every progression function. -/
theorem lateForm_scaled (hb : ∀ q ∈ latePrimes N, 0 ≤ b q) (d : ℕ → ℕ)
    (w : ℕ → Weights) (f : ℕ → ℝ) :
    lateForm N d (scaled N b w) f =
      ∑ q ∈ latePrimes N, b q *
        ∑ s ∈ Y15.family (Cut.low N) (d q), ∑ t ∈ Y15.family (Cut.low N) (d q),
          w q s * w q t * f (Nat.lcm q (Nat.lcm (Sift.modulus s) (Sift.modulus t))) := by
  unfold lateForm
  refine sum_congr rfl fun q hq => ?_
  simp only [mul_sum, scaled]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  conv_rhs => lhs; rw [← scale_sq (N := N) (hb q hq)]
  ring

/-- On a singleton the normalized test is one. All other contributions are nonnegative. -/
theorem singleton_le_lateCharge (hn : threshold ≤ N) (hp : p ∈ Sift.pool N)
    (hd : ∀ q ∈ latePrimes N, 1 ≤ d q) (hw : ∀ q ∈ latePrimes N, w q ∅ = 1)
    (hb : ∀ q ∈ latePrimes N, 0 ≤ b q) :
    (∑ q ∈ latePrimes N, if p ∈ solo N q then b q else 0) ≤
      lateCharge N p (fun q => test N (d q) (scaled N b w q)) := by
  refine sum_le_sum fun q hq => ?_
  by_cases hs : p ∈ solo N q
  · have ht := G02.test_eq_one hn hp (hd q hq) (hw q hq)
      (.inr ⟨q, hq, (G01.mem_solo_iff hp hq).mp hs⟩)
    have ht' : test N (d q) (scaled N b w q) p = √(b q / tariff N q) := by
      unfold test at ht ⊢
      simp only [scaled, mul_assoc, ← mul_sum, ht, mul_one]
    dsimp only
    rw [ite_eq_left hs, Band.indicator, ite_eq_left (mem_filter.mp hs).2.1, mul_one, ht',
      scale_sq (hb q hq)]
  · rw [ite_eq_right hs]
    exact mul_nonneg (mul_nonneg (tariff_pos N q).le
      (ite_nonneg zero_le_one le_rfl)) (sq_nonneg _)

/-- The log-weighted singleton sum is bounded by a single separated form. -/
theorem singleton_sum_le_lateForm (hn : threshold ≤ N)
    (hd : ∀ q ∈ latePrimes N, 1 ≤ d q) (hw : ∀ q ∈ latePrimes N, w q ∅ = 1)
    (hb : ∀ q ∈ latePrimes N, 0 ≤ b q) :
    (∑ p ∈ Sift.pool N, log p * ∑ q ∈ latePrimes N, if p ∈ solo N q then b q else 0) ≤
      lateForm N d (scaled N b w) (Weighted.logAP N) := by
  rw [← I02.late_eq]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (singleton_le_lateCharge hn hp hd hw hb) ?_
  exact log_nonneg (by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_le)

/-- Selberg weights scaled to the unused tariff at each late prime. -/
def gapWeights (N : ℕ) (d : ℕ → ℕ) :=
  scaled N (gapRate N) (fun q => G19.weights N (d q))

theorem gapWeights_le (he : Even N) (d : ℕ → ℕ) (q : ℕ) (s : Finset ℕ) :
    |gapWeights N d q s| ≤ 1 := by
  rw [gapWeights, scaled, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) (G19.weights_le he _ _)).trans ?_
  rw [Real.sqrt_le_iff, one_pow]
  exact ⟨zero_le_one, (div_le_one (tariff_pos N q)).mpr (gapRate_le_tariff N q)⟩

theorem gap_sum_of_levels (hn : threshold ≤ N) (he : Even N)
    (hd : ∀ q ∈ latePrimes N, 1 ≤ d q) :
    (∑ p ∈ Sift.pool N, log p * G09.gap N p) ≤
      lateForm N d (gapWeights N d) (Weighted.logAP N) :=
  singleton_sum_le_lateForm (w := fun q => G19.weights N (d q)) (b := gapRate N)
    hn hd (fun q hq => G19.weights_empty he (hd q hq)) (fun q _ => gapRate_nonneg N q)

/-- Both the late form and the residual credit after the score bound the rebate. -/
theorem gap_sum_le_min (hn : threshold ≤ N) (he : Even N)
    {D : ℕ} {u : Weights} (hD : 1 ≤ D) (hu : u ∅ = 1)
    (hd : ∀ q ∈ latePrimes N, 1 ≤ d q) :
    (∑ p ∈ Sift.pool N, log p * G09.gap N p) ≤
      min (lateForm N d (gapWeights N d) (Weighted.logAP N))
        (log N * raw N + 18 * (∑ p ∈ Cut.dead N, log p) -
          score N D u d (fun q => G19.weights N (d q))) := by
  refine le_min (gap_sum_of_levels hn he hd) ?_
  rw [le_sub_iff_add_le, add_comm]
  exact I01.score_gap_dead hn hD hu hd (fun q hq => G19.weights_empty he (hd q hq))

/-- Only eligible primes contribute when the gap form is evaluated at the density. -/
theorem gap_density (he : Even N) (hd : ∀ q ∈ G19.late N, 1 ≤ d q) :
    lateForm N d (gapWeights N d) (density N) =
      ∑ q ∈ G19.late N, gapRate N q * Z13.a q * Weighted.x N /
        Z13.G (G19.support N (d q)) := by
  rw [gapWeights, lateForm_scaled (b := gapRate N) (fun q _ => gapRate_nonneg N q)]
  have sub : G19.late N ⊆ latePrimes N := filter_subset _ _
  rw [← sum_subset sub (by
    intro q hq ho
    have hpr := (mem_filter.mp (mem_sdiff.mp hq).1).2
    have hdv : q ∣ N := by_contra fun h => ho (mem_filter.mpr ⟨hq, h⟩)
    simp only [I09.density_zero hpr hdv, mul_zero, sum_const_zero])]
  refine sum_congr rfl fun q hq => ?_
  rw [I09.late_term he (hd q hq) hq]
  ring

/-- The wider truncation level, definitionally equal to Wider51.testD. -/
abbrev wideD (N q : ℕ) := Nat.sqrt (⌊(N : ℝ) ^ (0.4999 : ℝ)⌋₊ / q)

theorem wideD_pos (hn : threshold ≤ N) (hq : q ∈ latePrimes N) : 1 ≤ wideD N q := by
  refine (I05.adaptive_pos hn hq).trans (Nat.sqrt_le_sqrt (Nat.div_le_div_right ?_))
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) (above hn))
  exact Nat.floor_mono (rpow_le_rpow_of_exponent_le hN (by norm_num))

/-- Pointwise majorant at the wider level. -/
theorem gap_pointwise (hn : threshold ≤ N) (he : Even N) (hp : p ∈ Sift.pool N) :
    G09.gap N p ≤ lateCharge N p (fun q =>
      test N (wideD N q) (gapWeights N (wideD N) q)) :=
  singleton_le_lateCharge (d := wideD N) (w := fun q => G19.weights N (wideD N q))
    (b := gapRate N) hn hp (fun _ hq => wideD_pos hn hq)
    (fun _ hq => G19.weights_empty he (wideD_pos hn hq)) (fun q _ => gapRate_nonneg N q)

/-- Finite upper bound for the entire logarithmic rebate at the wider level. -/
theorem gap_sum (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ Sift.pool N, log p * G09.gap N p) ≤
      lateForm N (wideD N) (gapWeights N (wideD N)) (Weighted.logAP N) :=
  gap_sum_of_levels hn he fun _ hq => wideD_pos hn hq

end Article169.L09
