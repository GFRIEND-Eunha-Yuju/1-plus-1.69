import Article169.Separated

/-! The separated tests are bounded by the exact early sieve. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.I01
open Separated Finset Real Thin Band

variable {N p D : ℕ} {w : Weights} {d : ℕ → ℕ} {v : ℕ → Weights}

private theorem ind_nonneg (q m : ℕ) : 0 ≤ Band.indicator q m := by
  unfold Band.indicator
  split <;> norm_num

/-- One early hit exhausts the credit before the late penalties are deducted. -/
theorem point_nonpos {q : ℕ} (hq : q ∈ primes (Cut.low N)) (hit : q ∣ N - p) :
    point N p D w d v ≤ 0 := by
  have h := single_le_sum (f := fun r => Band.indicator r (N - p))
    (fun r _ => ind_nonneg r _) hq
  rw [show Band.indicator q (N - p) = 1 from ite_eq_left hit] at h
  have he : earlyCharge N p ≤ 0 := by
    unfold earlyCharge
    linarith only [h]
  refine sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg _)).trans ?_)
  unfold lateCharge
  exact sum_nonneg fun r _ => mul_nonneg (mul_nonneg
    ((by norm_num : (0 : ℝ) ≤ 9).trans (G02.tariff_bounds N r).1) (ind_nonneg _ _)) (sq_nonneg _)

/-- In the absence of early hits every normalized test equals one, regardless
of the sign of the net charge. -/
theorem point_eq_charge (hp : p ∈ Sift.pool N)
    (hD : 1 ≤ D) (hw : w ∅ = 1) (hd : ∀ q ∈ latePrimes N, 1 ≤ d q)
    (hv : ∀ q ∈ latePrimes N, v q ∅ = 1)
    (he : ∀ q ∈ primes (Cut.low N), ¬ q ∣ N - p) :
    point N p D w d v = charge N p := by
  have hb : p ∈ K05.base N (Cut.low N) := mem_filter.mpr ⟨hp, he⟩
  have h₀ : earlyCharge N p = 18 := by
    rw [earlyCharge, sum_eq_zero (fun q hq => show Band.indicator q (N - p) = 0 from
      ite_eq_right (he q hq)), mul_zero, sub_zero]
  have hs : points N p = (latePrimes N).filter (fun q => q ∣ N - p) := by
    ext q
    rw [points, latePrimes, mem_filter, mem_filter, mem_sdiff]
    exact ⟨fun ⟨hq, h⟩ => ⟨⟨hq, fun hq' => he q hq' h⟩, h⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [point, h₀, G02.test_of_base hb hD hw, one_pow, mul_one, charge, hs, sum_filter]
  refine congrArg ((18 : ℝ) - ·) (sum_congr rfl fun q hq => ?_)
  simp only [G02.test_of_base hb (hd q hq) (hv q hq), one_pow, Band.indicator,
    mul_ite, mul_one, mul_zero]

/-- Taking all early subsets realizes the exact avoidance indicator. -/
private theorem full_test (N p : ℕ) :
    test N (Sift.modulus (primes (Cut.low N))) (fun s => (-1 : ℝ) ^ s.card) p =
      Sift.indicator (primes (Cut.low N)) (N - p) := by
  let s := primes (Cut.low N)
  have hs : ∀ q ∈ s, q.Prime := fun _ h => (mem_filter.mp h).2
  have hf : Y15.family (Cut.low N) (Sift.modulus s) = s.powerset := by
    ext t
    rw [Y15.mem_family, mem_powerset]
    exact ⟨And.left, fun h => ⟨h, Nat.le_of_dvd (Moment.mp hs)
      (prod_dvd_prod_of_subset t s (fun q => q) h)⟩⟩
  rw [test, hf, Sift.indicator, Q09.exact_sift]
  refine sum_congr rfl fun t ht => ?_
  have ht' : ∀ q ∈ t, q.Prime := fun q h => hs q (mem_powerset.mp ht h)
  have hi : (∀ q ∈ t, q ∣ N - p) ↔ Sift.modulus t ∣ N - p :=
    Q10.forall_dvd_iff_prod_dvd t _ ht'
  by_cases h : Sift.modulus t ∣ N - p <;> simp [Band.indicator, hi, h]

private theorem full_pos (N : ℕ) : 1 ≤ Sift.modulus (primes (Cut.low N)) :=
  Moment.mp fun _ h => (mem_filter.mp h).2

private theorem point_le_full (hp : p ∈ Sift.pool N)
    (hD : 1 ≤ D) (hw : w ∅ = 1) (hd : ∀ q ∈ latePrimes N, 1 ≤ d q)
    (hv : ∀ q ∈ latePrimes N, v q ∅ = 1) :
    point N p D w d v ≤ charge N p *
      (test N (Sift.modulus (primes (Cut.low N))) (fun s => (-1 : ℝ) ^ s.card) p)^2 := by
  rw [full_test, Sift.indicator]
  split
  · rename_i he
    rw [point_eq_charge hp hD hw hd hv he, one_pow, mul_one]
  · rename_i he
    push Not at he
    obtain ⟨q, hq, hit⟩ := he
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact point_nonpos hq hit

/-- The singleton saving is retained for independently chosen late tests. -/
theorem pointwise_gap (hn : threshold ≤ N) (hp : p ∈ Sift.pool N)
    (hD : 1 ≤ D) (hw : w ∅ = 1) (hd : ∀ q ∈ latePrimes N, 1 ≤ d q)
    (hv : ∀ q ∈ latePrimes N, v q ∅ = 1) :
    point N p D w d v + G09.gap N p ≤ pay N p :=
  (add_le_add (point_le_full hp hD hw hd hv) le_rfl).trans
    (G09.pointwise_gap hn hp (full_pos N) (by simp))

/-- Keep each high-sector prime at its own logarithm. -/
theorem score_gap_dead (hn : threshold ≤ N) (hD : 1 ≤ D) (hw : w ∅ = 1)
    (hd : ∀ q ∈ latePrimes N, 1 ≤ d q) (hv : ∀ q ∈ latePrimes N, v q ∅ = 1) :
    score N D w d v + (∑ p ∈ Sift.pool N, log p * G09.gap N p) ≤
      log N * raw N + 18 * ∑ p ∈ Cut.dead N, log p := by
  refine le_trans (add_le_add ?_ le_rfl)
    (H06.total_gap_dead (w := fun s => (-1 : ℝ) ^ s.card) hn (full_pos N) (by simp))
  unfold score Weighted.total
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (point_le_full hp hD hw hd hv) ?_
  have hpr := (mem_filter.mp (mem_filter.mp hp).1).2
  exact log_nonneg (by exact_mod_cast hpr.one_le)

end Article169.I01
