import Article169

/-! Exact losses in the separated sieve and a second square for the early penalty. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical

namespace Article169.L18
open Separated Finset Real Thin Band

variable {N p D : ℕ} {w : Weights} {d : ℕ → ℕ} {v : ℕ → Weights}

/-- Distinct prime divisors below the first cutoff. -/
def earlyHits (N p : ℕ) := (primes (Cut.low N)).filter fun q => q ∣ N - p

/-- Distinct prime divisors in the late band. -/
def lateHits (N p : ℕ) := (latePrimes N).filter fun q => q ∣ N - p

theorem early_eq (N p : ℕ) :
    earlyCharge N p = 18 - 18 * ((earlyHits N p).card : ℝ) := by
  simp [earlyCharge, earlyHits, Band.indicator, sum_boole]

theorem late_eq (N p : ℕ) (f : ℕ → ℕ → ℝ) :
    lateCharge N p f = ∑ q ∈ lateHits N p, tariff N q * (f q p)^2 := by
  rw [lateCharge, lateHits, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : q ∣ N - p <;> simp [Band.indicator, h]

/-- The late tariff exceeds the available credit only from the second hit on. -/
def lateExcess (N p : ℕ) : ℝ :=
  if 2 ≤ (lateHits N p).card then (∑ q ∈ lateHits N p, tariff N q) - 18 else 0

theorem late_bounds (N p : ℕ) :
    (lateHits N p).card * (9 : ℝ) ≤ (∑ q ∈ lateHits N p, tariff N q) ∧
    (∑ q ∈ lateHits N p, tariff N q) ≤ (lateHits N p).card * (18 : ℝ) := by
  have hl : (∑ _ ∈ lateHits N p, (9 : ℝ)) ≤ ∑ q ∈ lateHits N p, tariff N q :=
    sum_le_sum fun q _ => (G02.tariff_bounds N q).1
  have hu : (∑ q ∈ lateHits N p, tariff N q) ≤ ∑ _ ∈ lateHits N p, (18 : ℝ) :=
    sum_le_sum fun q _ => (G02.tariff_bounds N q).2
  simpa only [sum_const, nsmul_eq_mul] using And.intro hl hu

theorem lateExcess_nonneg (N p : ℕ) : 0 ≤ lateExcess N p := by
  unfold lateExcess
  split
  · rename_i h
    linarith only [(late_bounds N p).1, show (2 : ℝ) ≤ (lateHits N p).card by exact_mod_cast h]
  · exact le_rfl

/-- With early hits, recover the negative early square and every late penalty.
With none, recover just the excess of the late tariffs over eighteen. -/
def recovery (N p D : ℕ) (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) : ℝ :=
  if earlyHits N p = ∅ then lateExcess N p
  else 18 * (((earlyHits N p).card - 1 : ℕ) : ℝ) * (test N D w p)^2 +
    ∑ q ∈ lateHits N p, tariff N q * (test N (d q) (v q) p)^2

theorem recovery_nonneg (N p D : ℕ) (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) :
    0 ≤ recovery N p D w d v := by
  unfold recovery
  split
  · exact lateExcess_nonneg N p
  · exact add_nonneg (by positivity) (sum_nonneg fun q _ =>
      mul_nonneg ((by norm_num : (0 : ℝ) ≤ 9).trans (G02.tariff_bounds N q).1) (sq_nonneg _))

private theorem hit_charge (hn : threshold ≤ N) (h : earlyHits N p ≠ ∅) :
    charge N p ≤ 0 := by
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨hq, hit⟩ := mem_filter.mp hq
  obtain ⟨hl, hpr⟩ := mem_filter.mp hq
  have ht := mem_range.mp hl
  exact G02.charge_nonpos_of_low (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (ht.trans_le (G02.low_le_highStart hn)), hpr⟩, hit⟩) ht

/-- Exact remainder in the pointwise inequality of I01, after the singleton gap. -/
theorem pointwise_exact (hn : threshold ≤ N) (hp : p ∈ Sift.pool N)
    (hD : 1 ≤ D) (hw : w ∅ = 1) (hd : ∀ q ∈ latePrimes N, 1 ≤ d q)
    (hv : ∀ q ∈ latePrimes N, v q ∅ = 1) :
    pay N p - point N p D w d v - G09.gap N p = recovery N p D w d v := by
  rw [G09.pay_eq hp, recovery]
  by_cases h : earlyHits N p = ∅
  · have he : ∀ q ∈ primes (Cut.low N), ¬ q ∣ N - p := filter_eq_empty_iff.mp h
    have hs : points N p = lateHits N p := by
      ext q
      rw [points, lateHits, latePrimes, mem_filter, mem_filter, mem_sdiff]
      exact ⟨fun ⟨hq, hit⟩ => ⟨⟨hq, fun hq' => he q hq' hit⟩, hit⟩, fun a => ⟨a.1.1, a.2⟩⟩
    rw [ite_eq_left h, I01.point_eq_charge hp hD hw hd hv he, lateExcess]
    split
    · rename_i ht
      rw [max_eq_right (G02.charge_nonpos_of_two (by rwa [hs])), charge, hs]
      ring
    · rename_i ht
      have hc : (lateHits N p).card ≤ 1 := by omega
      have hz : 0 ≤ charge N p := by
        rw [charge, hs]
        linarith only [(late_bounds N p).2, show ((lateHits N p).card : ℝ) ≤ 1 by exact_mod_cast hc]
      rw [max_eq_left hz]
      ring
  · have hc : 1 ≤ (earlyHits N p).card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    rw [ite_eq_right h, max_eq_right (hit_charge hn h), point, early_eq, late_eq,
      Nat.cast_sub hc, Nat.cast_one]
    ring

/-- The total recovery uses the actual logarithms of the primes. -/
def surplus (N D : ℕ) (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) :=
  ∑ p ∈ Sift.pool N, log p * recovery N p D w d v

private theorem pool_log (hp : p ∈ Sift.pool N) : 0 < log p ∧ log p ≤ log N := by
  obtain ⟨hlt, hpr⟩ := mem_filter.mp (mem_filter.mp hp).1
  exact ⟨log_pos (by exact_mod_cast hpr.one_lt),
    log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (mem_range.mp hlt).le)⟩

theorem surplus_nonneg (N D : ℕ) (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) :
    0 ≤ surplus N D w d v :=
  sum_nonneg fun _ hp => mul_nonneg (pool_log hp).1.le (recovery_nonneg ..)

/-- One clean complement with three late divisors recovers at least nine log p. -/
theorem surplus_of_three (hp : p ∈ Sift.pool N) (he : earlyHits N p = ∅)
    (hl : 3 ≤ (lateHits N p).card) :
    9 * log p ≤ surplus N D w d v := by
  rw [mul_comm]
  refine le_trans ?_ (single_le_sum (f := fun r : ℕ => log r * recovery N r D w d v)
    (fun _ hr => mul_nonneg (pool_log hr).1.le (recovery_nonneg ..)) hp)
  apply mul_le_mul_of_nonneg_left _ (pool_log hp).1.le
  rw [recovery, ite_eq_left he, lateExcess, ite_eq_left (show 2 ≤ (lateHits N p).card by omega)]
  linarith only [(late_bounds N p).1, show (3 : ℝ) ≤ (lateHits N p).card by exact_mod_cast hl]

/-- Only the payment outside the high sector is raised to the endpoint logarithm. -/
def logSaving (N : ℕ) :=
  ∑ p ∈ Sift.pool N \ Cut.dead N, (log N - log p) * pay N p

theorem logSaving_nonneg (N : ℕ) : 0 ≤ logSaving N := by
  refine sum_nonneg fun p h => ?_
  have hp := (mem_sdiff.mp h).1
  rw [G09.pay_eq hp]
  exact mul_nonneg (sub_nonneg.mpr (pool_log hp).2)
    (add_nonneg (le_max_right _ _) (G09.gap_nonneg N p))

/-- The exact version of I01.score_gap_dead retains both nonnegative remainders. -/
theorem score_gap_dead_exact (hn : threshold ≤ N) (hD : 1 ≤ D) (hw : w ∅ = 1)
    (hd : ∀ q ∈ latePrimes N, 1 ≤ d q) (hv : ∀ q ∈ latePrimes N, v q ∅ = 1) :
    score N D w d v + (∑ p ∈ Sift.pool N, log p * G09.gap N p) +
      surplus N D w d v + logSaving N =
      log N * raw N + 18 * ∑ p ∈ Cut.dead N, log p := by
  have hs : score N D w d v + (∑ p ∈ Sift.pool N, log p * G09.gap N p) +
      surplus N D w d v = ∑ p ∈ Sift.pool N, log p * pay N p := by
    rw [score, surplus, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [← pointwise_exact hn hp hD hw hd hv]
    ring
  have sub : Cut.dead N ⊆ Sift.pool N := filter_subset _ _
  have hdead : (∑ p ∈ Cut.dead N, (log N - log p) * pay N p) =
      (↑(Cut.dead N).card * log N - ∑ p ∈ Cut.dead N, log p) * 18 := by
    rw [sum_congr rfl (fun p hp => by rw [G03.pay_dead hn hp] :
      ∀ p ∈ Cut.dead N, (log N - log p) * pay N p = (log N - log p) * 18),
      ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [hs, logSaving, sum_sdiff_eq_sub sub, hdead]
  have hall : (∑ p ∈ Sift.pool N, (log N - log p) * pay N p) =
      log N * (raw N + 18 * ((Cut.dead N).card : ℝ)) -
        ∑ p ∈ Sift.pool N, log p * pay N p := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, G03.sum_pool]
  rw [hall]
  ring

/-- Change the constant coefficient by a and each singleton coefficient by -a.
The resulting offset vanishes on exactly one early hit. -/
def shifted (a : ℝ) (w : Weights) (s : Finset ℕ) : ℝ :=
  w s + (if s = ∅ then a else 0) -
    ∑ q ∈ s, if s = {q} then a else 0

/-- The offset uses only the empty set and singletons already in the family. -/
theorem test_shifted (hD : 1 ≤ D) (hL : Cut.low N - 1 ≤ D) (a : ℝ) (w : Weights) (p : ℕ) :
    test N D (shifted a w) p =
      test N D w p + a * (1 - ((earlyHits N p).card : ℝ)) := by
  have hs : ∀ q ∈ primes (Cut.low N), {q} ∈ Y15.family (Cut.low N) D := by
    intro q hq
    apply Y15.mem_family.mpr
    exact ⟨singleton_subset_iff.mpr hq, by
      simpa only [Sift.modulus, prod_singleton] using
        (Nat.le_sub_one_of_lt (mem_range.mp (mem_filter.mp hq).1)).trans hL⟩
  have hx : ∀ s ∈ Y15.family (Cut.low N) D, shifted a w s =
      w s + (if s = ∅ then a else 0) -
        ∑ q ∈ primes (Cut.low N), if s = {q} then a else 0 := by
    intro s h
    rw [shifted]
    congr 1
    exact sum_subset (Y15.allowed h) fun q _ hq => ite_eq_right fun (e : s = {q}) =>
      hq (by rw [e]; exact mem_singleton_self q)
  have hit : (∑ q ∈ primes (Cut.low N), Band.indicator q (N - p)) =
      ((earlyHits N p).card : ℝ) := by simp [earlyHits, Band.indicator, sum_boole]
  rw [test, sum_congr rfl (fun s h => by rw [hx s h] :
    ∀ s ∈ Y15.family (Cut.low N) D, shifted a w s * Band.indicator (Sift.modulus s) (N-p) =
      (w s + (if s = ∅ then a else 0) -
        ∑ q ∈ primes (Cut.low N), if s = {q} then a else 0) * Band.indicator (Sift.modulus s) (N-p))]
  simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, sum_mul, ite_mul, zero_mul,
    sum_ite_eq', ite_eq_left (Y15.empty_mem _ hD)]
  rw [sum_comm (s := Y15.family (Cut.low N) D) (t := primes (Cut.low N))]
  have hz : Band.indicator (Sift.modulus ∅) (N - p) = 1 := by simp [Sift.modulus, Band.indicator]
  rw [hz, mul_one, ← hit, mul_sub, mul_one, mul_sum, test, ← add_sub_assoc]
  refine congrArg (_ - ·) (sum_congr rfl fun q hq => ?_)
  rw [sum_ite_eq', ite_eq_left (hs q hq)]
  simp only [Sift.modulus, prod_singleton]

/-- Convexly combine the original and offset squares in the early penalty.
Both components keep the original credit and the same late tests. -/
def mixedPoint (N p D : ℕ) (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) (t a : ℝ) :=
  let k : ℝ := (earlyHits N p).card
  let T := test N D w p
  18 * T^2 - 18 * k * ((1 - t) * T^2 + t * (T + a * (1 - k))^2) -
    lateCharge N p (fun q => test N (d q) (v q))

/-- The offset is unrestricted. Half of the original penalty suffices for
two or more early hits, and a single hit leaves the penalty unchanged. -/
theorem mixed_pointwise (hn : threshold ≤ N) (hp : p ∈ Sift.pool N)
    (hD : 1 ≤ D) (hw : w ∅ = 1) (hd : ∀ q ∈ latePrimes N, 1 ≤ d q)
    (hv : ∀ q ∈ latePrimes N, v q ∅ = 1) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) (a : ℝ) :
    mixedPoint N p D w d v t a + G09.gap N p ≤ pay N p := by
  by_cases h : 2 ≤ (earlyHits N p).card
  · have hk : (2 : ℝ) ≤ (earlyHits N p).card := by exact_mod_cast h
    have hb : 1 ≤ ((earlyHits N p).card : ℝ) * (1 - t) := by
      nlinarith only [hk, hu]
    have hl : 0 ≤ lateCharge N p (fun q => test N (d q) (v q)) := by
      rw [late_eq]
      exact sum_nonneg fun q _ =>
        mul_nonneg ((by norm_num : (0 : ℝ) ≤ 9).trans (G02.tariff_bounds N q).1) (sq_nonneg _)
    rw [G09.pay_eq hp]
    refine add_le_add_left (le_trans ?_ (le_max_right _ _)) _
    dsimp only [mixedPoint]
    have hz := mul_le_mul_of_nonneg_right hb (sq_nonneg (test N D w p))
    have hp' := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (earlyHits N p).card) ht)
      (sq_nonneg (test N D w p + a * (1 - ((earlyHits N p).card : ℝ))))
    linarith only [hl, hz, hp']
  · have he : mixedPoint N p D w d v t a = point N p D w d v := by
      rw [point, early_eq]
      dsimp only [mixedPoint]
      rcases show (earlyHits N p).card = 0 ∨ (earlyHits N p).card = 1 by omega with h0 | h1
      · rw [h0, Nat.cast_zero]
        ring
      · rw [h1, Nat.cast_one]
        ring
    rw [he]
    exact I01.pointwise_gap hn hp hD hw hd hv

/-- The linear and quadratic coefficients of the offset saving. -/
def firstMoment (N D : ℕ) (w : Weights) :=
  ∑ p ∈ Sift.pool N, log p * (earlyHits N p).card * ((earlyHits N p).card - (1 : ℝ)) *
    test N D w p

def secondMoment (N : ℕ) :=
  ∑ p ∈ Sift.pool N, log p * (earlyHits N p).card * ((earlyHits N p).card - (1 : ℝ))^2

theorem secondMoment_nonneg (N : ℕ) : 0 ≤ secondMoment N :=
  sum_nonneg fun _ hp => mul_nonneg (mul_nonneg (pool_log hp).1.le (Nat.cast_nonneg _)) (sq_nonneg _)

/-- The gain is measured against the original signed score with the same weights. -/
theorem mixed_score (N D : ℕ) (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) (t a : ℝ) :
    (∑ p ∈ Sift.pool N, log p * mixedPoint N p D w d v t a) =
      score N D w d v + 18 * t * (2 * a * firstMoment N D w - a^2 * secondMoment N) := by
  unfold score firstMoment secondMoment
  rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [point, early_eq]
  dsimp only [mixedPoint]
  ring

/-- The half mixture with the least weighted square penalty, including the
degenerate case where no complement has two early hits. -/
def offset (N D : ℕ) (w : Weights) := firstMoment N D w / secondMoment N

def saving (N D : ℕ) (w : Weights) := 9 * (firstMoment N D w)^2 / secondMoment N

theorem saving_nonneg (N D : ℕ) (w : Weights) : 0 ≤ saving N D w :=
  div_nonneg (by positivity) (secondMoment_nonneg N)

private theorem moment_pos (h : firstMoment N D w ≠ 0) : 0 < secondMoment N := by
  obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have hk : 2 ≤ (earlyHits N p).card := by
    by_contra! hlt
    rcases show (earlyHits N p).card = 0 ∨ (earlyHits N p).card = 1 by omega with h0 | h1
    · simp [h0] at hne
    · simp [h1] at hne
  have hkr : (2 : ℝ) ≤ (earlyHits N p).card := by exact_mod_cast hk
  refine sum_pos' (fun r hr => mul_nonneg (mul_nonneg (pool_log hr).1.le (Nat.cast_nonneg _))
    (sq_nonneg _)) ⟨p, hp, ?_⟩
  exact mul_pos (mul_pos (pool_log hp).1 (by linarith only [hkr]))
    (pow_pos (by linarith only [hkr]) _)

/-- A nonzero first moment is necessary and sufficient for strict improvement. -/
theorem saving_pos_iff : 0 < saving N D w ↔ firstMoment N D w ≠ 0 := by
  constructor
  · intro h h0
    simp [saving, h0] at h
  · exact fun h => div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero h)) (moment_pos h)

theorem optimal_score (N D : ℕ) (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) :
    (∑ p ∈ Sift.pool N, log p * mixedPoint N p D w d v (1/2) (offset N D w)) =
      score N D w d v + saving N D w := by
  rw [mixed_score, offset, saving]
  by_cases h : secondMoment N = 0
  · simp [h]
  · field_simp
    ring

/-- No admissible mixture of these two squares gives a larger total. -/
theorem mixed_le_optimal {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) (a : ℝ) :
    (∑ p ∈ Sift.pool N, log p * mixedPoint N p D w d v t a) ≤
      score N D w d v + saving N D w := by
  rw [mixed_score, saving]
  by_cases h : firstMoment N D w = 0
  · rw [h]
    have hp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) ht)
      (mul_nonneg (sq_nonneg a) (secondMoment_nonneg N))
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
    linarith only [hp]
  · have hc := moment_pos h
    refine add_le_add_right ((le_div_iff₀ hc).mpr ?_) _
    linarith only [mul_nonneg ht (sq_nonneg (firstMoment N D w - a * secondMoment N)),
      mul_le_mul_of_nonneg_right hu (sq_nonneg (firstMoment N D w))]

/-- The remaining late recovery is independent of both early tests. -/
def lateSaving (N : ℕ) (d : ℕ → ℕ) (v : ℕ → Weights) :=
  ∑ p ∈ Sift.pool N, log p *
    (if earlyHits N p = ∅ then lateExcess N p else
      ∑ q ∈ lateHits N p, tariff N q * (test N (d q) (v q) p)^2)

theorem lateSaving_nonneg (N : ℕ) (d : ℕ → ℕ) (v : ℕ → Weights) : 0 ≤ lateSaving N d v := by
  refine sum_nonneg fun p hp => mul_nonneg (pool_log hp).1.le ?_
  split
  · exact lateExcess_nonneg N p
  · exact sum_nonneg fun q _ =>
      mul_nonneg ((by norm_num : (0 : ℝ) ≤ 9).trans (G02.tariff_bounds N q).1) (sq_nonneg _)

/-- Only the early negative square pays for the optimized offset. -/
theorem saving_add_late_le (N D : ℕ) (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) :
    saving N D w + lateSaving N d v ≤ surplus N D w d v := by
  apply le_of_add_le_add_left (a := score N D w d v)
  rw [← add_assoc, ← optimal_score, score, lateSaving, surplus, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pool_log hp).1.le
  rw [point, early_eq, recovery]
  dsimp only [mixedPoint]
  by_cases h : earlyHits N p = ∅
  · rw [ite_eq_left h, ite_eq_left h, h, card_empty, Nat.cast_zero]
    exact le_of_eq (by ring)
  rw [ite_eq_right h, ite_eq_right h,
    Nat.cast_sub (show 1 ≤ (earlyHits N p).card from card_pos.mpr (nonempty_iff_ne_empty.mpr h)),
    Nat.cast_one]
  by_cases h1 : (earlyHits N p).card = 1
  · rw [h1, Nat.cast_one]
    exact le_of_eq (by ring)
  have hk : (2 : ℝ) ≤ (earlyHits N p).card := by
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    exact_mod_cast (show 2 ≤ (earlyHits N p).card by omega)
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (test N D w p)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (earlyHits N p).card)
      (sq_nonneg (test N D w p + offset N D w * (1 - ((earlyHits N p).card : ℝ))))]

/-- The new lower bound can retain the full late correction and log saving. -/
theorem score_lower (hn : threshold ≤ N) (hD : 1 ≤ D) (hw : w ∅ = 1)
    (hd : ∀ q ∈ latePrimes N, 1 ≤ d q) (hv : ∀ q ∈ latePrimes N, v q ∅ = 1) :
    score N D w d v + saving N D w + lateSaving N d v + logSaving N +
      (∑ p ∈ Sift.pool N, log p * G09.gap N p) ≤
      log N * raw N + 18 * ∑ p ∈ Cut.dead N, log p := by
  linarith only [saving_add_late_le N D w d v, score_gap_dead_exact hn hD hw hd hv]

/-- The quadratic cost of an early hit, evaluated on progression data. -/
def penaltyForm (N D : ℕ) (w : Weights) (f : ℕ → ℝ) :=
  ∑ s ∈ Y15.family (Cut.low N) D, ∑ t ∈ Y15.family (Cut.low N) D,
    w s * w t * ∑ q ∈ primes (Cut.low N),
      f (Nat.lcm q (Nat.lcm (Sift.modulus s) (Sift.modulus t)))

/-- Change only the weights used in the penalty, keeping the credit fixed. -/
def offsetForm (N D : ℕ) (w : Weights) (a : ℝ) (f : ℕ → ℝ) :=
  earlyForm N D w f + 18 * (penaltyForm N D w f - penaltyForm N D (shifted a w) f)

def mixedForm (N D : ℕ) (w : Weights) (t a : ℝ) (f : ℕ → ℝ) :=
  (1 - t) * earlyForm N D w f + t * offsetForm N D w a f

theorem penalty_eq (N D : ℕ) (w : Weights) :
    penaltyForm N D w (Weighted.logAP N) =
      ∑ p ∈ Sift.pool N, log p * (earlyHits N p).card * (test N D w p)^2 := by
  have h (p : ℕ) : ((earlyHits N p).card : ℝ) =
      ∑ q ∈ primes (Cut.low N), Band.indicator q (N - p) := by
    simp [earlyHits, Band.indicator, sum_boole]
  symm
  simp only [test, sq, sum_mul, mul_sum]
  rw [sum_comm, penaltyForm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [H01.logAP_eq, G04.indicator_lcm, h, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring

/-- The mixed score is evaluated by two early quadratic forms and the unchanged late form. -/
theorem mixed_ap (hD : 1 ≤ D) (hL : Cut.low N - 1 ≤ D)
    (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) (t a : ℝ) :
    mixedForm N D w t a (Weighted.logAP N) - lateForm N d v (Weighted.logAP N) =
      ∑ p ∈ Sift.pool N, log p * mixedPoint N p D w d v t a := by
  rw [mixedForm, offsetForm, penalty_eq, penalty_eq, ← I02.early_eq, ← I02.late_eq]
  simp only [test_shifted hD hL, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [early_eq]
  dsimp only [mixedPoint]
  ring

/-- Changing the penalty does not enlarge the range of progression moduli. -/
theorem mixed_level (hL : F12.level (Cut.low N) D ≤ limit N) (w : Weights) (t a : ℝ)
    {f g : ℕ → ℝ} (h : ∀ b ∈ Icc 1 (limit N), f b = g b) :
    mixedForm N D w t a f = mixedForm N D w t a g := by
  have he : earlyForm N D w f = earlyForm N D w g := by
    rw [I06.earlyForm_eq hL, I06.earlyForm_eq hL]
    exact sum_congr rfl fun b hb => by rw [h b hb]
  have hp (u : Weights) : penaltyForm N D u f = penaltyForm N D u g := by
    refine sum_congr rfl fun s hs => sum_congr rfl fun r hr => ?_
    exact congrArg (_ * ·) (sum_congr rfl fun q hq =>
      h _ (Icc_subset_Icc le_rfl hL ((F12.support hs hr).2 q hq)))
  rw [mixedForm, mixedForm, offsetForm, offsetForm, he, hp w, hp (shifted a w)]

private theorem low_radius (hn : threshold ≤ N) : Cut.low N - 1 ≤ radius N := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  apply Nat.le_floor
  have h : 1 ≤ Cut.low N := by
    have hl : 3 ≤ Cut.low N := R51.three_le_z hn (by norm_num [Sift.ordinary])
    omega
  rw [Nat.cast_sub h, Nat.cast_one]
  have hr := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (N : ℝ) ^ Sift.ordinary by positivity)
  exact (sub_lt_iff_lt_add.mpr hr).le.trans
    (rpow_le_rpow_of_exponent_le hN (by norm_num [Sift.ordinary]))

/-- At the standard radius the optimum is available on the original AP range. -/
theorem optimal_ap (hn : threshold ≤ N) (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) :
    mixedForm N (radius N) w (1/2) (offset N (radius N) w) (Weighted.logAP N) -
      lateForm N d v (Weighted.logAP N) =
      score N (radius N) w d v + saving N (radius N) w := by
  rw [mixed_ap (I05.radius_pos hn) (low_radius hn), optimal_score]

section Density
open G19 Y05 Z13

/-- The linear term in the early penalty when a constant is added to the test. -/
def linearForm (N D : ℕ) (w : Weights) (f : ℕ → ℝ) :=
  ∑ s ∈ Y15.family (Cut.low N) D, w s *
    ∑ q ∈ primes (Cut.low N), f (Nat.lcm q (Sift.modulus s))

private theorem rate (he : Even N) {q : ℕ} (hq : q ∈ early N) :
    0 < a q ∧ a q < 1 := by
  obtain ⟨hp, hnd⟩ := mem_filter.mp hq
  have h : (2 : ℝ) < q := by
    exact_mod_cast (mem_filter.mp hp).2.two_le.lt_of_ne
      (fun e => hnd (e ▸ even_iff_two_dvd.mp he))
  unfold a
  exact ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem orthogonal (he : Even N) (hD : 1 ≤ D) (hL : Cut.low N - 1 ≤ D)
    {q : ℕ} (hq : q ∈ early N) :
    (∑ s ∈ support N D, lambda (support N D) s * rho a (insert q s)) = 0 := by
  have hd : ∀ s ∈ support N D, ∀ t ⊆ s, t ∈ support N D :=
    fun s hs t ht => mem_filter.mpr ⟨Y15.downward _ _ s (mem_filter.mp hs).1 t ht,
      ht.trans (mem_filter.mp hs).2⟩
  have hb : ∀ s ∈ support N D, ∀ p ∈ s, 0 < a p ∧ a p < 1 :=
    fun _ hs _ hp => rate he ((mem_filter.mp hs).2 hp)
  have h0 : ∅ ∈ support N D := mem_filter.mpr ⟨Y15.empty_mem _ hD, empty_subset _⟩
  have hq' := (mem_filter.mp hq).1
  have h1 : {q} ∈ support N D := mem_filter.mpr ⟨Y15.mem_family.mpr
    ⟨singleton_subset_iff.mpr hq', by
      simpa only [Sift.modulus, prod_singleton] using
        (Nat.le_sub_one_of_lt (mem_range.mp (mem_filter.mp hq').1)).trans hL⟩,
    singleton_subset_iff.mpr hq⟩
  let T := support N D
  have hh : (∑ s ∈ T, lambda T s * rho a (insert q s)) =
      a q * transform a T (lambda T) ∅ +
      (1 - a q) * transform a T (lambda T) {q} := by
    rw [transform, transform, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp only [empty_subset, singleton_subset_iff, ite_true]
    by_cases h : q ∈ s
    · rw [ite_eq_left h, insert_eq_of_mem h]
      ring
    · rw [ite_eq_right h, rho, prod_insert h, rho]
      ring
  rw [hh, transform_coeff hd hb h0, transform_coeff hd hb h1]
  simp only [card_empty, pow_zero, card_singleton, pow_one, g, prod_empty, prod_singleton]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  have ha := sub_pos.mpr (rate he hq).2
  rw [show a q * (1 * 1) + (1 - a q) * (-1 * (a q / (1 - a q))) = 0 by
    field_simp
    ring, zero_div]

/-- Each singleton is in the Selberg support, so the linear term cancels exactly. -/
theorem linear_density (he : Even N) (hD : 1 ≤ D) (hL : Cut.low N - 1 ≤ D) :
    linearForm N D (weights N D) (density N) = 0 := by
  have sub : support N D ⊆ Y15.family (Cut.low N) D := filter_subset _ _
  have h : linearForm N D (weights N D) (density N) =
      Weighted.x N * ∑ s ∈ support N D, ∑ q ∈ early N,
        lambda (support N D) s * rho a (insert q s) := by
    rw [linearForm, ← sum_subset sub (by intro s _ hs; simp [weights, hs]), mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [weights, ite_eq_left hs, I08.density_marks (mem_filter.mp hs).2, ← mul_sum, mul_left_comm]
  rw [h, sum_comm, sum_eq_zero (fun _ hq => orthogonal he hD hL hq), mul_zero]

theorem penalty_density (he : Even N) (D : ℕ) :
    penaltyForm N D (weights N D) (density N) =
      Weighted.x N * (deficit N D / G (support N D)) := by
  have sub : support N D ⊆ Y15.family (Cut.low N) D := filter_subset _ _
  rw [← I08.energy_deficit he, ← I08.marked_quad he, penaltyForm, quad,
    ← sum_subset sub (by intro s _ hs; simp [weights, hs]), mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_subset sub (by intro t _ ht; simp [weights, ht]), mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hu : s ∪ t ⊆ early N := union_subset (mem_filter.mp hs).2 (mem_filter.mp ht).2
  rw [weights, weights, ite_eq_left hs, ite_eq_left ht, G05.unmarked_eq (sub hs) (sub ht),
    I08.density_marks hu, mul_left_comm]

/-- Half of the early penalty uses the test (1-b)T+b. -/
def dampedForm (N D : ℕ) (w : Weights) (b : ℝ) (f : ℕ → ℝ) :=
  earlyForm N D w f + 9 * ((2*b - b^2) * penaltyForm N D w f -
    2*b*(1-b) * linearForm N D w f - b^2 * ∑ q ∈ primes (Cut.low N), f q)

def markMass (N : ℕ) := ∑ q ∈ primes (Cut.low N), density N q
def energyMass (N D : ℕ) := Weighted.x N * (deficit N D / G (support N D))

/-- A positive marked energy gives a genuine density improvement, before AP error. -/
theorem damped_density (he : Even N) (hD : 1 ≤ D) (hL : Cut.low N - 1 ≤ D)
    (b : ℝ) :
    dampedForm N D (weights N D) b (density N) =
      earlyForm N D (weights N D) (density N) +
        9 * (2 * b * energyMass N D - b^2 * (energyMass N D + markMass N)) := by
  rw [dampedForm, penalty_density he, linear_density he hD hL, energyMass, markMass]
  ring

/-- The maximizing parameter for the density lies in the unit interval. -/
def damping (N D : ℕ) := energyMass N D / (energyMass N D + markMass N)

theorem damping_mem (he : Even N) (D : ℕ) : damping N D ∈ Set.Icc (0 : ℝ) 1 := by
  have hE : 0 ≤ energyMass N D := by
    rw [energyMass, ← I08.energy_deficit he]
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ hq => energy_nonneg he hq D)
  have hM : 0 ≤ markMass N := by
    refine sum_nonneg fun q _ => ?_
    unfold density
    exact ite_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) le_rfl
  rw [damping]
  exact ⟨div_nonneg hE (add_nonneg hE hM), div_le_one_of_le₀
    (le_add_of_nonneg_right hM) (add_nonneg hE hM)⟩

theorem density_gain (he : Even N) (hD : 1 ≤ D) (hL : Cut.low N - 1 ≤ D) :
    dampedForm N D (weights N D) (damping N D) (density N) =
      earlyForm N D (weights N D) (density N) +
        9 * (energyMass N D)^2 / (energyMass N D + markMass N) := by
  rw [damped_density he hD hL, damping]
  by_cases h : energyMass N D + markMass N = 0
  · simp [h]
  · field_simp
    ring

theorem density_strict (he : Even N) (hD : 1 ≤ D) (hL : Cut.low N - 1 ≤ D)
    (hE : 0 < energyMass N D) :
    earlyForm N D (weights N D) (density N) <
      dampedForm N D (weights N D) (damping N D) (density N) := by
  have hM : 0 ≤ markMass N := by
    refine sum_nonneg fun q _ => ?_
    unfold density
    exact ite_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) le_rfl
  rw [density_gain he hD hL]
  exact lt_add_of_pos_right _ (by positivity)

private theorem singleton_test (he : Even N) (hD : 1 ≤ D) (hL : Cut.low N - 1 ≤ D)
    (h : (earlyHits N p).card = 1) :
    test N D (weights N D) p ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨q, hq⟩ := card_eq_one.mp h
  have hq' : q ∈ earlyHits N p := by simp [hq]
  obtain ⟨hp, hit⟩ := mem_filter.mp hq'
  have h1 : {q} ∈ Y15.family (Cut.low N) D := Y15.mem_family.mpr
    ⟨singleton_subset_iff.mpr hp, by
      simpa only [Sift.modulus, prod_singleton] using
        (Nat.le_sub_one_of_lt (mem_range.mp (mem_filter.mp hp).1)).trans hL⟩
  have hs : ({∅, {q}} : Finset (Finset ℕ)) ⊆ Y15.family (Cut.low N) D :=
    insert_subset_iff.mpr ⟨Y15.empty_mem _ hD, singleton_subset_iff.mpr h1⟩
  have hw : weights N D {q} ≤ 0 := by
    rw [weights]
    split
    · rename_i hq0
      have hb : ∀ s ∈ support N D, 0 < g a s :=
        fun s h' => g_pos fun _ h'' => rate he ((mem_filter.mp h').2 h'')
      rw [lambda, coeff, Y06.c, card_singleton, pow_one, rho, prod_singleton]
      exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (sum_nonneg fun s h' => ite_nonneg (hb s h').le le_rfl))
        (sum_nonneg fun s h' => (hb s h').le))
        (rate he ((mem_filter.mp hq0).2 (mem_singleton_self _))).1.le
    · exact le_rfl
  rw [Band.test, ← sum_subset hs (by
    intro s hmem ho
    have hn : ¬ Sift.modulus s ∣ N - p := by
      intro hdiv
      have hsub : s ⊆ earlyHits N p := fun r hr => mem_filter.mpr
        ⟨Y15.allowed hmem hr, dvd_trans (dvd_prod_of_mem (fun i => i) hr) hdiv⟩
      rw [hq] at hsub
      exact ho (by simpa using (Finset.subset_singleton_iff.mp hsub))
    simp [Band.indicator, hn])]
  simp only [sum_insert (by simp : (∅ : Finset ℕ) ∉ ({ {q} } : Finset (Finset ℕ))),
    sum_singleton, weights_empty he hD, Band.indicator, Sift.modulus, prod_empty, prod_singleton,
    one_dvd, ite_true, ite_eq_left hit, mul_one, Set.mem_Icc]
  exact ⟨by linarith only [(abs_le.mp (weights_le he D {q})).1], by linarith only [hw]⟩

theorem linear_eq (N D : ℕ) (w : Weights) :
    linearForm N D w (Weighted.logAP N) =
      ∑ p ∈ Sift.pool N, log p * (earlyHits N p).card * test N D w p := by
  have h (p : ℕ) : ((earlyHits N p).card : ℝ) =
      ∑ q ∈ primes (Cut.low N), Band.indicator q (N - p) := by
    simp [earlyHits, Band.indicator, sum_boole]
  symm
  simp only [Band.test, mul_sum]
  rw [sum_comm, linearForm]
  refine sum_congr rfl fun s _ => ?_
  simp only [H01.logAP_eq, G04.indicator_lcm, h, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring

/-- The damped AP form has an exact signed correction on the actual pool. -/
theorem damped_ap (N D : ℕ) (w : Weights) (b : ℝ) :
    dampedForm N D w b (Weighted.logAP N) = earlyForm N D w (Weighted.logAP N) +
      ∑ p ∈ Sift.pool N, log p * (9 * (earlyHits N p).card *
        ((test N D w p)^2 - ((1-b) * test N D w p + b)^2)) := by
  have hh : (∑ q ∈ primes (Cut.low N), Weighted.logAP N q) =
      ∑ p ∈ Sift.pool N, log p * (earlyHits N p).card := by
    simp only [H01.logAP_eq]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_sum]
    simp [Band.indicator, earlyHits, sum_boole]
  rw [dampedForm, penalty_eq, linear_eq, hh, mul_sum, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun p _ => by ring)

/-- Damping retains all late recoveries. A single early hit gives a test
in the unit interval, so moving towards one only increases its penalty. -/
theorem damped_lower (hn : threshold ≤ N) (he : Even N) (hD : 1 ≤ D)
    (hL : Cut.low N - 1 ≤ D) (hd : ∀ q ∈ latePrimes N, 1 ≤ d q)
    (hv : ∀ q ∈ latePrimes N, v q ∅ = 1) {b : ℝ} (hb : 0 ≤ b) :
    dampedForm N D (weights N D) b (Weighted.logAP N) - lateForm N d v (Weighted.logAP N) +
      lateSaving N d v + logSaving N + (∑ p ∈ Sift.pool N, log p * G09.gap N p) ≤
        log N * raw N + 18 * ∑ p ∈ Cut.dead N, log p := by
  let u := weights N D
  have hs : (∑ p ∈ Sift.pool N, log p * (9 * (earlyHits N p).card *
      ((Band.test N D u p)^2 - ((1-b) * Band.test N D u p + b)^2))) +
      lateSaving N d v ≤ surplus N D u d v := by
    rw [lateSaving, surplus, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_add, recovery]
    apply mul_le_mul_of_nonneg_left _ (pool_log hp).1.le
    by_cases h : earlyHits N p = ∅
    · simp [h]
    rw [ite_eq_right h, ite_eq_right h]
    apply add_le_add_left
    by_cases h1 : (earlyHits N p).card = 1
    · have ht : Band.test N D u p ∈ Set.Icc (0 : ℝ) 1 := singleton_test he hD hL h1
      have ht' : Band.test N D u p ≤ (1-b) * Band.test N D u p + b := by
        linarith only [mul_nonneg hb (sub_nonneg.mpr ht.2)]
      rw [h1, Nat.cast_one, Nat.sub_self, Nat.cast_zero]
      linarith only [pow_le_pow_left₀ ht.1 ht' 2]
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have hk : (2 : ℝ) ≤ (earlyHits N p).card := by
      exact_mod_cast (show 2 ≤ (earlyHits N p).card by omega)
    rw [Nat.cast_sub (show 1 ≤ (earlyHits N p).card from hpos), Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (Band.test N D u p)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (earlyHits N p).card)
        (sq_nonneg ((1-b) * Band.test N D u p + b))]
  have hx := score_gap_dead_exact hn hD (weights_empty he hD) hd hv
  rw [I02.score_eq] at hx
  rw [damped_ap]
  unfold u at hs
  linarith only [hs, hx]

end Density

open Diagonal51

/-- The signed discrepancy of the damped early form and the original late form. -/
def discrepancy (N : ℕ) :=
  dampedForm N (radius N) (Diagonal51.w N) (damping N (radius N)) (Weighted.logAP N) -
    lateForm N (adaptive N) (Diagonal51.v N) (Weighted.logAP N) -
    (dampedForm N (radius N) (Diagonal51.w N) (damping N (radius N)) (density N) -
      lateForm N (adaptive N) (Diagonal51.v N) (density N))

def densitySaving (N : ℕ) :=
  9 * (energyMass N (radius N))^2 / (energyMass N (radius N) + markMass N)

/-- A finite lower bound with the new discrepancy displayed explicitly. -/
theorem damped_bound (hn : threshold ≤ N) (he : Even N) :
    mainTerm N + densitySaving N + discrepancy N + rebate N +
      lateSaving N (adaptive N) (Diagonal51.v N) + logSaving N ≤ log N * raw N := by
  have hD := I05.radius_pos hn
  have hx := damped_lower (d := adaptive N) (v := Diagonal51.v N) hn he hD (low_radius hn)
    (fun _ hq => I05.adaptive_pos hn hq)
    (fun _ hq => G19.weights_empty he (I05.adaptive_pos hn hq))
    (damping_mem he (radius N)).1
  have hm : earlyForm N (radius N) (Diagonal51.w N) (density N) -
      lateForm N (adaptive N) (Diagonal51.v N) (density N) = mainTerm N := by
    rw [Diagonal51.evaluate hn (density N) (fun _ hq => ite_eq_right hq), Diagonal51.exact_main hn he]
    refine sum_congr rfl fun q hq => ?_
    rw [density, ite_eq_left (mem_filter.mp hq).2]
  unfold discrepancy rebate densitySaving Diagonal51.w
  unfold Diagonal51.w at hm
  rw [density_gain he hD (low_radius hn)]
  linarith only [hm, hx]

/-- The same progression level suffices for every new term. -/
theorem damped_level (hn : threshold ≤ N) (u : Weights) (b : ℝ)
    {f g : ℕ → ℝ} (h : ∀ q ∈ Icc 1 (limit N), f q = g q) :
    dampedForm N (radius N) u b f = dampedForm N (radius N) u b g := by
  have hL := I05.radius_level hn
  have he : earlyForm N (radius N) u f = earlyForm N (radius N) u g := by
    rw [I06.earlyForm_eq hL, I06.earlyForm_eq hL]
    exact sum_congr rfl fun q hq => by rw [h q hq]
  have h0 := Y15.empty_mem (Cut.low N) (I05.radius_pos hn)
  have hp : penaltyForm N (radius N) u f = penaltyForm N (radius N) u g := by
    refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
    exact congrArg (_ * ·) (sum_congr rfl fun q hq =>
      h _ (Icc_subset_Icc le_rfl hL ((F12.support hs ht).2 q hq)))
  have hl : linearForm N (radius N) u f = linearForm N (radius N) u g := by
    refine sum_congr rfl fun s hs => congrArg (_ * ·) (sum_congr rfl fun q hq => h _ ?_)
    simpa [Sift.modulus] using Icc_subset_Icc le_rfl hL ((F12.support hs h0).2 q hq)
  have hc : (∑ q ∈ primes (Cut.low N), f q) = ∑ q ∈ primes (Cut.low N), g q := by
    refine sum_congr rfl fun q hq => h _ ?_
    simpa [Sift.modulus] using Icc_subset_Icc le_rfl hL ((F12.support h0 h0).2 q hq)
  rw [dampedForm, dampedForm, he, hp, hl, hc]

theorem densitySaving_nonneg (he : Even N) : 0 ≤ densitySaving N := by
  have hE : 0 ≤ energyMass N (radius N) := by
    rw [energyMass, ← I08.energy_deficit he]
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ hq => G19.energy_nonneg he hq _)
  have hM : 0 ≤ markMass N := sum_nonneg fun _ _ =>
    ite_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) le_rfl
  exact div_nonneg (by positivity) (add_nonneg hE hM)

/-- The common-level margin increases by the density saving. The adaptive
change of denominator still has to be deducted. -/
theorem positive_margin (hn : threshold ≤ N) (he : Even N) :
    0 < 0.57697 * Reserve51.unitMass N (radius N) + densitySaving N ∧
    0.57697 * Reserve51.unitMass N (radius N) + densitySaving N <
      mainTerm N + densitySaving N + Reserve51.change N := by
  exact ⟨add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (Reserve51.mass_pos hn he))
    (densitySaving_nonneg he), by linarith only [Reserve51.adaptive_lower hn he]⟩

/-- Transfer to the switched sums with the signed AP discrepancy still present. -/
theorem damped_finite (hn : threshold ≤ N) (he : Even N) :
    Assembly51.net N + densitySaving N + discrepancy N +
      lateSaving N (adaptive N) (Diagonal51.v N) + logSaving N -
      log N * ((2/10^100 + 37/10^150) * H N) ≤ log N * (Thin.main N - cost N) := by
  have hl : 0 ≤ log N := by linarith only [K15.huge hn]
  unfold Assembly51.net
  linarith only [damped_bound hn he, mul_le_mul_of_nonneg_left (Model.precision hn).2 hl,
    mul_le_mul_of_nonneg_left (Assembly51.angle hn he) hl]

end Article169.L18
