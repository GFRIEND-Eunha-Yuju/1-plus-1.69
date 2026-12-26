import Article169

/-! Adaptive two-form levels on the rank-three rows with one low factor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Classical
namespace Article169.L14
open Finset Real Thin Y15

variable {N p r q s b D : ℕ}

/-- The product of the row slope and the squared level is bounded by this power. -/
def budget (N : ℕ) := (N : ℝ) ^ (0.999999999 : ℝ)

def rowLevel (N r q : ℕ) := Nat.sqrt (⌊budget N⌋₊ / (r*q))

private theorem one_le_N (hn : threshold ≤ N) : (1 : ℝ) ≤ N := by
  exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)

private theorem slope_pos (hr : r ∈ latePrimes N) (hq : q ∈ F18.middle N r) :
    0 < r*q :=
  Nat.mul_pos (F18.mem_late.mp hr).1.pos (mem_filter.mp (mem_filter.mp hq).1).2.pos

/-- This equivalence includes the integral endpoint of the budget. -/
theorem le_rowLevel_iff (hm : 0 < r*q) :
    D ≤ rowLevel N r q ↔ ((r*q : ℕ) : ℝ) * (D : ℝ)^2 ≤ budget N := by
  rw [rowLevel, Nat.le_sqrt, Nat.le_div_iff_mul_le hm, mul_comm _ (r*q),
    Nat.le_floor_iff (show 0 ≤ budget N by unfold budget; positivity), Nat.cast_mul,
    Nat.cast_mul D D, sq]

theorem rowLevel_eq (hm : 0 < r*q) :
    rowLevel N r q = ⌊√(budget N / ((r*q : ℕ) : ℝ))⌋₊ := by
  have hm' : (0 : ℝ) < ((r*q : ℕ) : ℝ) := by exact_mod_cast hm
  apply le_antisymm
  · rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (Nat.cast_nonneg _)
      (by unfold budget; positivity), le_div_iff₀ hm', mul_comm]
    exact (le_rowLevel_iff hm).mp le_rfl
  · rw [le_rowLevel_iff hm, mul_comm, ← le_div_iff₀ hm',
      ← Real.le_sqrt (Nat.cast_nonneg _) (by unfold budget; positivity)]
    exact Nat.floor_le (Real.sqrt_nonneg _)

theorem product_le (hn : threshold ≤ N) (hq : q ∈ F18.middle N r) :
    ((r*q : ℕ) : ℝ) ≤ (N : ℝ)^(0.7055 : ℝ) := by
  obtain ⟨_, hl, hu⟩ := mem_filter.mp hq
  have hN := zero_lt_one.trans_le (one_le_N hn)
  have h : (N : ℝ)^(0.2945 : ℝ) ≤ q := Nat.ceil_le.mp hl
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hN (0.2945 : ℝ))
  rw [← rpow_add hN, show (0.7055 : ℝ) + 0.2945 = 1 by norm_num, rpow_one]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (by exact_mod_cast hu.le)

/-- The worst row still permits every level through the indicated uniform power. -/
theorem le_rowLevel (hn : threshold ≤ N) (hr : r ∈ latePrimes N)
    (hq : q ∈ F18.middle N r) (hd : (D : ℝ) ≤ (N : ℝ)^(0.1472499995 : ℝ)) :
    D ≤ rowLevel N r q := by
  apply (le_rowLevel_iff (slope_pos hr hq)).mpr
  refine (mul_le_mul (product_le hn hq) (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2)
    (sq_nonneg _) (by positivity)).trans_eq ?_
  have hN := zero_lt_one.trans_le (one_le_N hn)
  rw [sq, ← rpow_add hN, ← rpow_add hN, budget]
  norm_num

theorem fixed_le_rowLevel (hn : threshold ≤ N) (hr : r ∈ latePrimes N)
    (hq : q ∈ F18.middle N r) :
    ⌊(N : ℝ)^(0.147 : ℝ)⌋₊ ≤ rowLevel N r q :=
  le_rowLevel hn hr hq ((Nat.floor_le (by positivity)).trans
    (rpow_le_rpow_of_exponent_le (one_le_N hn) (by norm_num)))

theorem rowLevel_pos (hn : threshold ≤ N) (hr : r ∈ latePrimes N)
    (hq : q ∈ F18.middle N r) : 1 ≤ rowLevel N r q :=
  le_trans (Nat.floor_pos.mpr (one_le_rpow (one_le_N hn) (by norm_num)))
    (fixed_le_rowLevel hn hr hq)

/-- Divisor exclusions are exact on the clean angular support. -/
theorem angle_not_dvd (hp : p ∈ angles N) :
    ¬ p ∣ N ∧ ∀ a : ℕ, a.Prime → a ∣ N-p → ¬ a ∣ N := by
  have hm := F01.core_subset_survivors N (F01.live_subset_core N (mem_filter.mp hp).1)
  have h := (mem_filter.mp hm).1
  exact ⟨(mem_filter.mp h).2.2, fun _ ha hd => F11.not_dvd_of_hit h ha hd⟩

theorem piece_eligible (N i j : ℕ) :
    F11.eligible N (piece N i j) = piece N i j :=
  filter_true_of_mem fun _ hp => (angle_not_dvd (mem_filter.mp hp).1).1

/-- None of the four primes in a clean switched representation divides N. -/
theorem cleanRow_not_dvd (hr : r ∈ latePrimes N) (hq : q ∈ F18.middle N r)
    (hs : s ∈ F18.cleanRow N r q) :
    ¬ (N-r*q*s) ∣ N ∧ ¬ r ∣ N ∧ ¬ q ∣ N ∧ ¬ s ∣ N := by
  have ht : (⟨r,⟨q,s⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ F18.triples N :=
    mem_sigma.mpr ⟨hr,mem_sigma.mpr ⟨hq,hs⟩⟩
  obtain ⟨hp,hf⟩ := F18.recover ht
  obtain ⟨hnd,hd⟩ := angle_not_dvd (mem_filter.mp hp).1
  have aux (a : ℕ) (ha : a ∈ [r,q,s]) : ¬ a ∣ N := by
    have hm : a ∈ (N-(N-r*q*s)).primeFactors :=
      Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by rwa [hf])
    exact hd a (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm)
  exact ⟨hnd,aux r (by simp),aux q (by simp),aux s (by simp)⟩

/-- Remove divisor rows before replacing the exact counts by sieve bounds. -/
theorem costAt_eligible (N b : ℕ) :
    G18.costAt N b = ∑ r ∈ G19.late N, ∑ q ∈ F11.eligible N (G18.rows N r b),
      Band.value N r * ((G18.row N r q b).card : ℝ) := by
  unfold G18.costAt G19.late F11.eligible
  simp only [sum_filter]
  refine sum_congr rfl fun r hr => ?_
  rw [ite_sum_zero]
  refine sum_congr rfl fun q hq => ?_
  by_cases h : (G18.row N r q b).Nonempty
  · obtain ⟨s,hs⟩ := h
    obtain ⟨_,hr',hq',_⟩ := cleanRow_not_dvd hr (mem_filter.mp hq).1 (mem_filter.mp hs).1
    rw [ite_eq_left hr', ite_eq_left hq']
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- The switched sum counts exactly the clean primes above the split. -/
theorem costAt_eq (N b : ℕ) :
    G18.costAt N b = ∑ p ∈ (piece N 3 1).filter (fun p => b ≤ p), Tables.W N (N-p) := by
  have hb := F18.shift_bij N
  calc
    _ = ∑ x ∈ F18.triples N, if b ≤ F18.shift N x then Band.value N x.1 else 0 := by
      rw [G18.costAt, F18.triples, sum_sigma]
      refine sum_congr rfl fun r hr => ?_
      rw [sum_sigma, G18.rows, sum_filter]
      refine sum_congr rfl fun q hq => ?_
      change (if q < G18.topS N r q b then _ else _) =
        ∑ s ∈ F18.cleanRow N r q, if b ≤ N-r*q*s then Band.value N r else 0
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      change _ = ((G18.row N r q b).card : ℝ) * Band.value N r
      split
      · rfl
      · rename_i h
        have hzero : G18.row N r q b = ∅ := eq_empty_of_forall_notMem fun s hs =>
          h (let u := mem_Ioc.mp (G18.bounds hr hq hs).2.2; u.1.trans_le u.2)
        simp [hzero]
    _ = _ := by
      rw [sum_filter]
      refine sum_bij (fun x _ => F18.shift N x) (fun _ h => hb.mapsTo h)
        (fun _ hx _ hy he => hb.injOn hx hy he) ?_ ?_
      · intro p hp
        obtain ⟨x,hx,he⟩ := hb.surjOn hp
        exact ⟨x,hx,he⟩
      · rintro ⟨r,q,s⟩ h
        obtain ⟨hp,hf⟩ := F18.recover h
        have hl := (F18.mem_late.mp (mem_sigma.mp h).1).2.2
        have hw := (F18.weight hp (r := r)
          (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [hf])) hl).1
        by_cases hh : b ≤ N-r*q*s <;> simp [F18.shift, hh, hw, F18.price, Band.value]

/-- The entire small-prime tail is counted once, excluding divisors of N. -/
theorem split_eligible (N b : ℕ) :
    term N 3 1 ≤ 14.8301887 * ((F11.eligible N (primes b)).card : ℝ) + G18.costAt N b := by
  let u := (piece N 3 1).filter fun p => ¬ b ≤ p
  have sub : u ⊆ F11.eligible N (primes b) := by
    intro p hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    have ha := (mem_filter.mp hm).1
    obtain ⟨hc,hr,_⟩ := mem_filter.mp (mem_filter.mp ha).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (not_le.mp hl),
      (Exceptions.conditions hc hr).1⟩, (angle_not_dvd ha).1⟩
  rw [term, ← sum_filter_add_sum_filter_not _ (fun p => b ≤ p), ← costAt_eq, add_comm]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ _p ∈ u, (14.8301887 : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have hm := (mem_filter.mp hp).1
      obtain ⟨r,q,s,hf,hr,_⟩ := F18.ordered hm
      exact (F18.weight hm (r := r)
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [hf]))
        (F18.mem_late.mp hr).2.2).2.2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) (by norm_num)

def rows (N r : ℕ) := F11.eligible N (G18.rows N r (highStart N))

def smallCost (N : ℕ) := 14.8301887 * ((F11.eligible N (primes (highStart N))).card : ℝ)

private theorem value_nonneg (N r : ℕ) : 0 ≤ Band.value N r := by
  unfold Band.value
  linarith only [(V20.debit_bounds (Tables.level N r)).2]

theorem term_le_selberg (he : Even N) (d : ℕ → ℕ → ℕ)
    (hd : ∀ r ∈ G19.late N, ∀ q ∈ rows N r, 1 ≤ d r q) :
    term N 3 1 ≤ smallCost N + ∑ r ∈ G19.late N, ∑ q ∈ rows N r,
      Band.value N r * (G18.main N r q (d r q) + Selberg.norm N (d r q) r ^ 2) := by
  have hs := split_eligible N (highStart N)
  rw [costAt_eligible] at hs
  refine hs.trans (add_le_add le_rfl (sum_le_sum fun r hr => sum_le_sum fun q hq => ?_))
  exact mul_le_mul_of_nonneg_left (G18.row_selberg he (hd r hr q hq) (mem_filter.mp hr).1
    (mem_filter.mp (mem_filter.mp hq).1).1) (value_nonneg N r)

private theorem harmonic {u : Finset ℕ} (h : ∀ p ∈ u, 0 < p ∧ p ≤ N) :
    (∑ p ∈ u, (p : ℝ)⁻¹) ≤ 1 + log N :=
  (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹) (t := Icc 1 N)
    (fun p hp => mem_Icc.mpr (h p hp)) (fun _ _ _ => by positivity)).trans (Y09.harmonic_bound N)

/-- A uniform majorant for the sum of inverse row slopes. -/
theorem reciprocal (hn : threshold ≤ N) :
    (∑ r ∈ G19.late N, ∑ q ∈ rows N r, (r : ℝ)⁻¹ * (q : ℝ)⁻¹) ≤ (1 + log N)^2 := by
  have hl := log_nonneg (one_le_N hn)
  have hfirst : (∑ r ∈ G19.late N, (r : ℝ)⁻¹) ≤ 1 + log N := by
    apply harmonic
    intro r hr
    obtain ⟨pr,_,h⟩ := F18.mem_late.mp (mem_filter.mp hr).1
    have hu := rpow_le_rpow_of_exponent_le (one_le_N hn) (by norm_num : (0.2945 : ℝ) ≤ 1)
    rw [rpow_one] at hu
    exact ⟨pr.pos, h.le.trans (Nat.ceil_le.mpr hu)⟩
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfirst (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply harmonic
  intro q hq
  have hm := (mem_filter.mp (mem_filter.mp hq).1).1
  obtain ⟨h, hp⟩ := mem_filter.mp (mem_filter.mp hm).1
  exact ⟨hp.pos, (mem_range.mp h).le⟩

private theorem row_error (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hm : 0 < r*q) (hu : ((r*q : ℕ) : ℝ) * (D : ℝ)^2 ≤ budget N) :
    Band.value N r * Selberg.norm N D r ^ 2 ≤
      18 * budget N * (1 + log N)^2 * ((r:ℝ)⁻¹ * (q:ℝ)⁻¹) := by
  have h1 := one_le_N hn
  have hL := log_nonneg h1
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hm' : (1:ℝ) ≤ ((r*q : ℕ) : ℝ) := by exact_mod_cast hm
  have hdN : (D : ℝ) ≤ N := by
    calc
      _ ≤ (D : ℝ)^2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hD
      _ ≤ budget N := (le_mul_of_one_le_left (sq_nonneg _) hm').trans hu
      _ ≤ _ := (rpow_le_rpow_of_exponent_le h1
        (by norm_num : (0.999999999 : ℝ) ≤ 1)).trans_eq (rpow_one _)
  have hnorm : Selberg.norm N D r ≤ (D:ℝ) * (1 + log N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hD) hdN)) (Nat.cast_nonneg D))
    refine le_trans ?_ (Y09.aggregate (D := D) (T := family r D)
      (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
    exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (Selberg.weight_le he hs)
  calc
    _ ≤ 18 * ((D:ℝ) * (1 + log N))^2 :=
      mul_le_mul (sub_le_self _ (V20.debit_bounds _).1)
        (pow_le_pow_left₀ (by unfold Selberg.norm; positivity) hnorm 2)
        (sq_nonneg _) (by norm_num)
    _ ≤ 18 * budget N * (1 + log N)^2 / ((r*q : ℕ) : ℝ) := by
      apply (le_div_iff₀ (zero_lt_one.trans_le hm')).mpr
      convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
        (by norm_num : (0:ℝ) ≤ 18)) (sq_nonneg (1 + log N)) using 1
      ring
    _ = _ := by rw [div_eq_mul_inv, Nat.cast_mul, mul_inv]

private theorem smallCost_le (hn : threshold ≤ N) :
    smallCost N ≤ 30 * budget N := by
  have hc : ((F11.eligible N (primes (highStart N))).card : ℝ) ≤ highStart N := by
    apply Nat.cast_le.mpr
    exact (card_filter_le _ _).trans ((card_filter_le _ _).trans_eq (card_range _))
  have hN := one_le_N hn
  unfold smallCost highStart Cut.z budget
  unfold highStart Cut.z at hc
  linarith only [hc, Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)^(0.2945:ℝ)),
    rpow_le_rpow_of_exponent_le hN (by norm_num : (0.2945:ℝ) ≤ 0.999999999),
    one_le_rpow hN (by norm_num : (0:ℝ) ≤ 0.999999999)]

private theorem absorb (hn : threshold ≤ N) :
    48 * budget N * (1 + log N)^4 ≤ H N / 10^150 := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hN := zero_lt_one.trans_le (one_le_N hn)
  have h := log_le_sub_one_of_pos (show 0 < (1 + log N) / 10^16 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at h
  refine le_trans ?_ (Sector.tiny_bound hn)
  unfold budget Sector.tiny
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hN, log_pow, log_div hN.ne' (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hl, h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 48)]

/-- All allowed levels share the same error allowance, including the small shifted primes. -/
theorem errors_le (hn : threshold ≤ N) (he : Even N) (d : ℕ → ℕ → ℕ)
    (hd : ∀ r ∈ G19.late N, ∀ q ∈ rows N r, 1 ≤ d r q ∧ d r q ≤ rowLevel N r q) :
    smallCost N + (∑ r ∈ G19.late N, ∑ q ∈ rows N r,
      Band.value N r * Selberg.norm N (d r q) r ^ 2) ≤ H N / 10^150 := by
  have hl := log_nonneg (one_le_N hn)
  have hb : 0 ≤ budget N := by unfold budget; positivity
  have hrow : (∑ r ∈ G19.late N, ∑ q ∈ rows N r,
      Band.value N r * Selberg.norm N (d r q) r ^ 2) ≤
      18 * budget N * (1 + log N)^2 * (1 + log N)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal hn) (by positivity))
    simp only [mul_sum]
    refine sum_le_sum fun r hr => sum_le_sum fun q hq => ?_
    have hm := slope_pos (mem_filter.mp hr).1 (mem_filter.mp (mem_filter.mp hq).1).1
    obtain ⟨hD,hmax⟩ := hd r hr q hq
    exact row_error hn he hD hm ((le_rowLevel_iff hm).mp hmax)
  refine le_trans (add_le_add (smallCost_le hn) hrow) (le_trans ?_ (absorb hn))
  linarith only [mul_le_mul_of_nonneg_left
    (one_le_pow₀ (le_add_of_nonneg_right hl : 1 ≤ 1 + log N) (n := 4)) hb]

/-- A divisor of N in either leading position makes the clean row empty. -/
theorem cleanRow_empty_of_dvd (hr : r ∈ latePrimes N) (hq : q ∈ F18.middle N r)
    (hd : r ∣ N ∨ q ∣ N) : F18.cleanRow N r q = ∅ := by
  refine eq_empty_of_forall_notMem fun s hs => ?_
  obtain ⟨_,hr',hq',_⟩ := cleanRow_not_dvd hr hq hs
  exact hd.elim hr' hq'

theorem term_eq_eligible (N : ℕ) :
    term N 3 1 = ∑ r ∈ G19.late N, ∑ q ∈ F11.eligible N (G18.rows N r 2),
      Band.value N r * ((G18.row N r q 2).card : ℝ) :=
  (G18.term_eq N).trans (costAt_eligible N 2)

/-- A uniform estimate over all choices of positive levels within the row budgets. -/
theorem term_le_main (hn : threshold ≤ N) (he : Even N) (d : ℕ → ℕ → ℕ)
    (hd : ∀ r ∈ G19.late N, ∀ q ∈ rows N r, 1 ≤ d r q ∧ d r q ≤ rowLevel N r q) :
    term N 3 1 ≤ (∑ r ∈ G19.late N, ∑ q ∈ rows N r,
      Band.value N r * G18.main N r q (d r q)) + H N / 10^150 := by
  have ht := term_le_selberg he d fun r hr q hq => (hd r hr q hq).1
  simp only [mul_add, sum_add_distrib] at ht
  rw [add_left_comm] at ht
  exact ht.trans (add_le_add le_rfl (errors_le hn he d hd))

/-- Use the largest admissible level on each surviving row. -/
theorem adaptive_level (hn : threshold ≤ N) (he : Even N) :
    term N 3 1 ≤ (∑ r ∈ G19.late N, ∑ q ∈ rows N r,
      Band.value N r * G18.main N r q (rowLevel N r q)) + H N / 10^150 := by
  refine term_le_main hn he (rowLevel N) fun r hr q hq => ⟨?_,le_rfl⟩
  exact rowLevel_pos hn (mem_filter.mp hr).1 (mem_filter.mp (mem_filter.mp hq).1).1

def triple1 (N : ℕ) := ∑ r ∈ G19.late N, ∑ q ∈ rows N r,
  Band.value N r * G18.main N r q (rowLevel N r q)

private theorem main_nonneg (he : Even N) (hd : 1 ≤ D) (r q : ℕ) :
    0 ≤ Band.value N r * G18.main N r q D :=
  mul_nonneg (value_nonneg N r)
    (div_nonneg (Nat.cast_nonneg _) (Selberg.G_pos he hd r).le)

/-- The eligible sum is dominated by the adaptive sum on the original support. -/
theorem triple1_le_full (hn : threshold ≤ N) (he : Even N) :
    triple1 N ≤ ∑ r ∈ latePrimes N, ∑ q ∈ G18.rows N r (highStart N),
      Band.value N r * G18.main N r q (rowLevel N r q) := by
  have h (r : ℕ) (hr : r ∈ latePrimes N) (q : ℕ) (hq : q ∈ G18.rows N r (highStart N)) :=
    main_nonneg he (rowLevel_pos hn hr (mem_filter.mp hq).1) r q
  unfold triple1
  refine le_trans (b := ∑ r ∈ G19.late N, ∑ q ∈ G18.rows N r (highStart N),
    Band.value N r * G18.main N r q (rowLevel N r q)) ?_ ?_
  · refine sum_le_sum fun r hr => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    exact fun q hq _ => h r (mem_filter.mp hr).1 q hq
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    exact fun r hr _ => sum_nonneg (h r hr)

/-- The same angular term bound with the index sets of G18.fixed_level. -/
theorem adaptive_level_full (hn : threshold ≤ N) (he : Even N) :
    term N 3 1 ≤ (∑ r ∈ latePrimes N, ∑ q ∈ G18.rows N r (highStart N),
      Band.value N r * G18.main N r q (rowLevel N r q)) + H N / 10^150 :=
  (adaptive_level hn he).trans (add_le_add (triple1_le_full hn he) le_rfl)

/-- No smaller admissible level improves the exact Selberg main term. -/
theorem main_le (he : Even N) (hd : 1 ≤ D) (hu : D ≤ rowLevel N r q) :
    G18.main N r q (rowLevel N r q) ≤ G18.main N r q D :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Selberg.G_pos he hd r) (J15.G_mono he hu r)

theorem triple1_le_fixed (hn : threshold ≤ N) (he : Even N) :
    triple1 N ≤ Assembly51.triple1 N := by
  refine (triple1_le_full hn he).trans (sum_le_sum fun r hr => sum_le_sum fun q hq => ?_)
  exact mul_le_mul_of_nonneg_left
    (main_le he (Nat.floor_pos.mpr (one_le_rpow (one_le_N hn) (by norm_num)))
      (fixed_le_rowLevel hn hr (mem_filter.mp hq).1)) (value_nonneg N r)

/-- Replace just the one-mark rank-three contribution in the angular estimate. -/
def switched (N : ℕ) := Assembly51.triple0 N + triple1 N + Assembly51.quad1 N

theorem switched_le (hn : threshold ≤ N) (he : Even N) :
    switched N ≤ Assembly51.switched N :=
  add_le_add (add_le_add le_rfl (triple1_le_fixed hn he)) le_rfl

theorem angle (hn : threshold ≤ N) (he : Even N) :
    cost N ≤ switched N + (1/10^100 + 2/10^150) * H N := by
  rw [Savings.three hn]
  unfold switched Assembly51.triple0 triple1 Assembly51.quad1
  linarith only [I13.fixed_level hn he, adaptive_level hn he, I14.fixed_level hn he]

end Article169.L14
