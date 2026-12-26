import Article169

/-! Row-dependent Selberg levels for the unmarked rank-three term.
The adaptive budget is proportional to the reciprocal of the slope.
The last quotient and the quadratic error are charged together. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.L13
open Finset Real Thin G14 Y15

variable {N r q D : ℕ}

def budget (N : ℕ) : ℝ := (N : ℝ) ^ (0.9999999 : ℝ)

/-- The largest integral level whose squared cost fits the row budget. -/
def rowLevel (N r q : ℕ) := Nat.sqrt (⌊budget N⌋₊ / (r*q))

def price (N : ℕ) (d : ℕ → ℕ → ℕ) : ℝ :=
  ∑ r ∈ outer N, ∑ q ∈ middle N r, 18 * G18.main N r q (d r q)

def error (N : ℕ) (d : ℕ → ℕ → ℕ) : ℝ :=
  ∑ r ∈ outer N, ∑ q ∈ middle N r, 18 * (Selberg.norm N (d r q) r ^ 2 + 1)

private theorem one_le_N (hn : threshold ≤ N) : (1 : ℝ) ≤ N := by
  exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)

private theorem first (hr : r ∈ outer N) : r.Prime :=
  (mem_filter.mp (mem_filter.mp hr).1).2

private theorem second (hq : q ∈ middle N r) : q.Prime :=
  (mem_filter.mp (mem_filter.mp hq).1).2

private theorem slope_pos (hr : r ∈ outer N) (hq : q ∈ middle N r) : 0 < r*q :=
  Nat.mul_pos (first hr).pos (second hq).pos

/-- Both integer roundings preserve the exact admissibility criterion. -/
theorem le_rowLevel_iff (hm : 0 < r*q) :
    D ≤ rowLevel N r q ↔ ((r*q : ℕ) : ℝ) * (D : ℝ)^2 ≤ budget N := by
  rw [rowLevel, Nat.le_sqrt, Nat.le_div_iff_mul_le hm, mul_comm _ (r*q),
    Nat.le_floor_iff (show 0 ≤ budget N by unfold budget; positivity),
    Nat.cast_mul, Nat.cast_mul, sq, Nat.cast_mul]

theorem rowLevel_eq (hm : 0 < r*q) :
    rowLevel N r q = ⌊√(budget N / ((r*q : ℕ) : ℝ))⌋₊ := by
  have hp : (0 : ℝ) < ((r*q : ℕ) : ℝ) := by exact_mod_cast hm
  have hb : 0 ≤ budget N := by unfold budget; positivity
  have h (k : ℕ) : k ≤ rowLevel N r q ↔ k ≤ ⌊√(budget N / ((r*q : ℕ) : ℝ))⌋₊ := by
    rw [le_rowLevel_iff hm, Nat.le_floor_iff (sqrt_nonneg _),
      le_sqrt (Nat.cast_nonneg _) (div_nonneg hb hp.le), le_div_iff₀' hp]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

/-- Ordering and the strict square condition imply the two-thirds bound. -/
theorem product_le (hr : r ∈ outer N) (hq : q ∈ middle N r) :
    ((r*q : ℕ) : ℝ) ≤ (N : ℝ)^(2/3 : ℝ) := by
  have h₁ : (0 : ℝ) < r := by exact_mod_cast (first hr).pos
  have h₂ : (0 : ℝ) < q := by exact_mod_cast (second hq).pos
  obtain ⟨_,hrq,hu⟩ := mem_filter.mp hq
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hu
  have h₃ := log_le_log h₁ (show (r : ℝ) ≤ q by exact_mod_cast hrq.le)
  have h₄ := log_le_log (by positivity : 0 < (r : ℝ)*q*q)
    (show (r : ℝ)*q*q ≤ N by exact_mod_cast hu.le)
  rw [log_mul (by positivity) h₂.ne', log_mul h₁.ne' h₂.ne'] at h₄
  rw [Nat.cast_mul, ← log_le_log_iff (by positivity) (rpow_pos_of_pos hN _),
    log_mul h₁.ne' h₂.ne', log_rpow hN]
  linarith only [h₃,h₄]

theorem le_rowLevel (hn : threshold ≤ N) (hr : r ∈ outer N) (hq : q ∈ middle N r)
    (hD : (D : ℝ) ≤ (N : ℝ)^(0.1666666 : ℝ)) : D ≤ rowLevel N r q := by
  rw [le_rowLevel_iff (slope_pos hr hq)]
  refine (mul_le_mul (product_le hr hq) (pow_le_pow_left₀ (Nat.cast_nonneg D) hD 2)
    (sq_nonneg _) (by positivity)).trans ?_
  have hp := zero_lt_one.trans_le (one_le_N hn)
  rw [sq, ← rpow_add hp, ← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le (one_le_N hn) (by norm_num : (2/3 : ℝ) +
    (0.1666666 + 0.1666666) ≤ 0.9999999)

theorem rowLevel_pos (hn : threshold ≤ N) (hr : r ∈ outer N) (hq : q ∈ middle N r) :
    1 ≤ rowLevel N r q := by
  apply le_rowLevel hn hr hq
  rw [Nat.cast_one]
  exact one_le_rpow (one_le_N hn) (by norm_num)

/-- Even at the largest level every sieve prime lies below the common cutoff. -/
theorem rowLevel_lt_highStart (hn : threshold ≤ N) (hr : r ∈ outer N)
    (hq : q ∈ middle N r) : rowLevel N r q < highStart N := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have h := (le_rowLevel_iff (N := N) (slope_pos hr hq)).mp le_rfl
  have h0 : (N : ℝ)^(0.2945 : ℝ) ≤ highStart N := Nat.le_ceil _
  have h1 := (mem_filter.mp hr).2.1
  have h2 := (mem_filter.mp hq).2.1
  by_contra! h3
  have ha := h0.trans (Nat.cast_le.mpr h1)
  have hb := ha.trans (Nat.cast_le.mpr h2.le)
  have hc := h0.trans (Nat.cast_le.mpr h3)
  rw [Nat.cast_mul] at h
  have h4 := (mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) hc 2) (sq_nonneg _) (by positivity)).trans h
  rw [sq, ← rpow_add hp, ← rpow_add hp] at h4
  exact (rpow_lt_rpow_of_exponent_lt hN (by norm_num : (0.9999999 : ℝ) <
    (0.2945 + 0.2945) + (0.2945 + 0.2945))).not_ge h4

/-- The main denominator can use the common cutoff without changing its family. -/
theorem G_eq (hn : threshold ≤ N) (hr : r ∈ outer N) (hq : q ∈ middle N r) :
    Selberg.G N r (rowLevel N r q) = Selberg.G N (highStart N) (rowLevel N r q) := by
  have h : family r (rowLevel N r q) = family (highStart N) (rowLevel N r q) := by
    ext s
    constructor
    · intro hs
      refine mem_family.mpr ⟨fun p hp => mem_filter.mpr ⟨mem_range.mpr ?_, all_prime hs hp⟩,
        (mem_family.mp hs).2⟩
      have hs' := downward r _ s hs {p} (singleton_subset_iff.mpr hp)
      have hpd : p ≤ rowLevel N r q := by simpa [Sift.modulus] using (mem_family.mp hs').2
      exact hpd.trans_lt (rowLevel_lt_highStart hn hr hq)
    · intro hs
      refine mem_family.mpr ⟨fun p hp => ?_, (mem_family.mp hs).2⟩
      obtain ⟨hl,hpr⟩ := mem_filter.mp (allowed hs hp)
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hl).trans_le (mem_filter.mp hr).2.1), hpr⟩
  rw [Selberg.G, Selberg.G, h]

private theorem absorb (hn : threshold ≤ N) :
    36 * budget N * (1 + log N)^2 * (1 + log N)^2 ≤ H N / 10^150 := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hN := zero_lt_one.trans_le (one_le_N hn)
  have h := log_le_sub_one_of_pos (show 0 < (1 + log N) / 10^16 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at h
  refine le_trans ?_ (Sector.tiny_bound hn)
  unfold budget Sector.tiny
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow hN, log_pow,
    log_div hN.ne' (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hl, h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 36)]

private theorem harmonic {u : Finset ℕ} (h : ∀ p ∈ u, 0 < p ∧ p ≤ N) :
    (∑ p ∈ u, (p : ℝ)⁻¹) ≤ 1 + log N :=
  (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹) (t := Icc 1 N)
    (fun p hp => mem_Icc.mpr (h p hp)) (fun _ _ _ => by positivity)).trans (Y09.harmonic_bound N)

private theorem reciprocal (hn : threshold ≤ N) :
    (∑ r ∈ outer N, ∑ q ∈ middle N r, (r:ℝ)⁻¹ * (q:ℝ)⁻¹) ≤ (1 + log N)^2 := by
  have hL := log_nonneg (one_le_N hn)
  have aux {u : Finset ℕ} (hu : u ⊆ primes N) :
      (∑ p ∈ u, (p:ℝ)⁻¹) ≤ 1 + log N :=
    harmonic fun p hp => ⟨(mem_filter.mp (hu hp)).2.pos, (mem_range.mp (mem_filter.mp (hu hp)).1).le⟩
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (aux (u := outer N) (filter_subset _ _)) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun r _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (aux (u := middle N r) (filter_subset _ _)) (by positivity)

private theorem cost_le (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hdN : (D : ℝ) ≤ N) (r : ℕ) :
    18 * (Selberg.norm N D r ^ 2 + 1) ≤ 36 * ((D:ℝ) * (1 + log N))^2 := by
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hL := log_nonneg (one_le_N hn)
  have hnorm : Selberg.norm N D r ≤ (D:ℝ) * (1 + log N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hD) hdN)) (Nat.cast_nonneg D))
    refine le_trans ?_ (Y09.aggregate (D := D) (T := family r D)
      (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
    exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (Selberg.weight_le he hs)
  have e := one_le_mul_of_one_le_of_one_le hD (le_add_of_nonneg_right hL)
  linarith only [one_le_pow₀ e (n := 2),
    pow_le_pow_left₀ (by unfold Selberg.norm; positivity) hnorm 2]

private theorem row_error (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hr : r ∈ outer N) (hq : q ∈ middle N r) (hu : D ≤ rowLevel N r q) :
    18 * (Selberg.norm N D r ^ 2 + 1) ≤
      36 * budget N * (1 + log N)^2 * ((r:ℝ)⁻¹ * (q:ℝ)⁻¹) := by
  have hm := slope_pos hr hq
  have hb := (le_rowLevel_iff hm).mp hu
  have hp : (0:ℝ) < ((r*q : ℕ) : ℝ) := by exact_mod_cast hm
  have hdN : D < N := ((hu.trans_lt (rowLevel_lt_highStart hn hr hq)).trans_le
    (mem_filter.mp hr).2.1).trans (mem_range.mp (mem_filter.mp (mem_filter.mp hr).1).1)
  refine (cost_le hn he hd (Nat.cast_le.mpr hdN.le) r).trans ?_
  rw [← mul_inv, ← Nat.cast_mul, ← div_eq_mul_inv, le_div_iff₀ hp]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (by norm_num : (0:ℝ) ≤ 36)) (sq_nonneg (1 + log N)) using 1
  ring

private theorem term_le_price (he : Even N) (d : ℕ → ℕ → ℕ)
    (hd : ∀ r ∈ outer N, ∀ q ∈ middle N r, 1 ≤ d r q) :
    term N 3 0 ≤ price N d + error N d := by
  refine (I13.term_le_selberg he d hd).trans_eq ?_
  simp only [price, error, add_assoc, mul_add, sum_add_distrib]

/-- The two harmonic sums pay for the squared norms and the final endpoints. -/
theorem error_le (hn : threshold ≤ N) (he : Even N) (d : ℕ → ℕ → ℕ)
    (hd : ∀ r ∈ outer N, ∀ q ∈ middle N r, 1 ≤ d r q ∧ d r q ≤ rowLevel N r q) :
    error N d ≤ H N / 10^150 := by
  have hl := log_nonneg (one_le_N hn)
  have err := (mul_le_mul_of_nonneg_left (reciprocal hn)
    (show 0 ≤ 36 * budget N * (1 + log N)^2 by unfold budget; positivity)).trans (absorb hn)
  refine le_trans ?_ err
  simp only [error, mul_sum]
  refine sum_le_sum fun r hr => sum_le_sum fun q hq => ?_
  exact row_error hn he (hd r hr q hq).1 hr hq (hd r hr q hq).2

/-- A switched bound for arbitrary positive levels satisfying the slope budget. -/
theorem term_le_main (hn : threshold ≤ N) (he : Even N) (d : ℕ → ℕ → ℕ)
    (hd : ∀ r ∈ outer N, ∀ q ∈ middle N r,
      1 ≤ d r q ∧ ((r*q : ℕ) : ℝ) * (d r q : ℝ)^2 ≤ budget N) :
    term N 3 0 ≤ (∑ r ∈ outer N, ∑ q ∈ middle N r, 18 * G18.main N r q (d r q)) +
      H N / 10^150 := by
  refine (term_le_price he d (fun r hr q hq => (hd r hr q hq).1)).trans
    (add_le_add le_rfl (error_le hn he d ?_))
  exact fun r hr q hq => ⟨(hd r hr q hq).1, (le_rowLevel_iff (slope_pos hr hq)).mpr
    (hd r hr q hq).2⟩

/-- The maximal integral level on each row, with no analytic hypothesis. -/
theorem adaptive_level (hn : threshold ≤ N) (he : Even N) :
    term N 3 0 ≤ (∑ r ∈ outer N, ∑ q ∈ middle N r,
      18 * G18.main N r q (rowLevel N r q)) + H N / 10^100 := by
  refine (term_le_main hn he (rowLevel N) ?_).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_left (P13.hpos (above hn)).le
      (by norm_num) (by norm_num)))
  exact fun r hr q hq => ⟨rowLevel_pos hn hr hq, (le_rowLevel_iff (slope_pos hr hq)).mp le_rfl⟩

/-- The same estimate with a single small-prime cutoff and a smaller remainder. -/
theorem common_cutoff (hn : threshold ≤ N) (he : Even N) :
    term N 3 0 ≤ (∑ r ∈ outer N, ∑ q ∈ middle N r,
      18 * (((G18.topS N r q (highStart N) - q : ℕ) : ℝ) /
        Selberg.G N (highStart N) (rowLevel N r q))) + H N / 10^150 := by
  refine (term_le_main hn he (rowLevel N) (fun r hr q hq =>
    ⟨rowLevel_pos hn hr hq, (le_rowLevel_iff (slope_pos hr hq)).mp le_rfl⟩)).trans_eq ?_
  refine congrArg (· + H N / 10^150) (sum_congr rfl fun r hr => sum_congr rfl fun q hq => ?_)
  rw [G18.main, G_eq hn hr hq]

private theorem main_le (he : Even N) {d : ℕ} (hd : 1 ≤ d) (h : d ≤ D) (r q : ℕ) :
    18 * G18.main N r q D ≤ 18 * G18.main N r q d :=
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Selberg.G_pos he hd r) (J15.G_mono he h r)) (by norm_num)

/-- The maximal levels minimize the main sum under the prescribed row constraints. -/
theorem adaptive_optimal (he : Even N) (d : ℕ → ℕ → ℕ)
    (hd : ∀ r ∈ outer N, ∀ q ∈ middle N r,
      1 ≤ d r q ∧ ((r*q : ℕ) : ℝ) * (d r q : ℝ)^2 ≤ budget N) :
    price N (rowLevel N) ≤ price N d := by
  refine sum_le_sum fun r hr => sum_le_sum fun q hq => ?_
  exact main_le he (hd r hr q hq).1 ((le_rowLevel_iff (slope_pos hr hq)).mpr
    (hd r hr q hq).2) r q

/-- The uniform level from the two-thirds count in I13. -/
def fixed (N : ℕ) := ⌊I13.cutoff N⌋₊

/-- Near the upper end of the slope range the uniform estimate can pay for more. -/
def bestLevel (N r q : ℕ) := max (rowLevel N r q) (fixed N)

private theorem fixed_pos (hn : threshold ≤ N) : 1 ≤ fixed N :=
  Nat.floor_pos.mpr (I13.cutoff_pos hn)

private theorem fixed_le (hn : threshold ≤ N) : (fixed N : ℝ) ≤ (N : ℝ)^(1/6 : ℝ) :=
  (Nat.floor_le (zero_le_one.trans (I13.cutoff_pos hn))).trans
    (div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right
      (log_nonneg (one_le_N hn)))))

private def envelope (N : ℕ) := I13.cutoff N * (1 + log N)

private theorem absorb_fixed (hn : threshold ≤ N) :
    (N : ℝ)^(2/3 : ℝ) * (36 * envelope N ^ 2) ≤ H N / 10^150 := by
  have hl := K15.huge hn
  have hp : 0 < log N := by linarith only [hl]
  have hN : 0 < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have he : (N : ℝ)^(2/3 : ℝ) * ((N : ℝ)^(1/6 : ℝ))^2 = N := by
    rw [sq, ← rpow_add hN, ← rpow_add hN, show (2/3 : ℝ) + (1/6 + 1/6) = 1 by norm_num,
      rpow_one]
  have hh : (36 : ℝ) * 10^150 ≤ 65/100 * (1 + log N)^2 := by
    nlinarith only [hl, sq_nonneg (log N)]
  have hc : 36 * 10^150 * (log N)^2 ≤ (65:ℝ)/100 * (1 + log N)^4 := by
    refine (mul_le_mul hh (pow_le_pow_left₀ hp.le (le_add_of_nonneg_left zero_le_one) 2)
      (sq_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [H, div_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Sector.cn N).le hN.le)
  have hk := mul_le_mul_of_nonneg_right hc hN.le
  unfold envelope I13.cutoff
  field_simp
  linarith only [hk, congrArg (fun x : ℝ => 36 * 10^150 * (log N)^2 * x) he]

private theorem fixed_error (hn : threshold ≤ N) (he : Even N) :
    error N (fun _ _ => fixed N) ≤ H N / 10^150 := by
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hc : (∑ _x ∈ (outer N).sigma (middle N), 36 * envelope N ^ 2) ≤ H N / 10^150 := by
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (I13.row_count hN) (by positivity)).trans (absorb_fixed hn)
  rw [sum_sigma] at hc
  have hd := (fixed_le hn).trans ((rpow_le_rpow_of_exponent_le (one_le_N hn)
    (by norm_num : (1/6 : ℝ) ≤ 1)).trans_eq (rpow_one _))
  have hl := log_nonneg (one_le_N hn)
  refine le_trans ?_ hc
  refine sum_le_sum fun r _ => sum_le_sum fun q _ => (cost_le hn he (fixed_pos hn) hd r).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans (I13.cutoff_pos hn)))
      (by positivity)) 2) (by norm_num)

private theorem best_error (hn : threshold ≤ N) (he : Even N) :
    error N (bestLevel N) ≤ H N / 10^100 := by
  have h : error N (bestLevel N) ≤ error N (rowLevel N) + error N (fun _ _ => fixed N) := by
    unfold error
    rw [← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    unfold bestLevel
    rcases le_total (rowLevel N r q) (fixed N) with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  refine h.trans ((add_le_add (error_le hn he (rowLevel N) (fun r hr q hq =>
    ⟨rowLevel_pos hn hr hq, le_rfl⟩)) (fixed_error hn he)).trans ?_)
  linarith only [P13.hpos (above hn)]

/-- Taking the larger level on each row costs at most the two separate errors. -/
theorem hybrid_level (hn : threshold ≤ N) (he : Even N) :
    term N 3 0 ≤ (∑ r ∈ outer N, ∑ q ∈ middle N r,
      18 * G18.main N r q (bestLevel N r q)) + H N / 10^100 :=
  (term_le_price he (bestLevel N) (fun _ _ _ _ => (fixed_pos hn).trans
    (le_max_right _ _))).trans (add_le_add le_rfl (best_error hn he))

theorem hybrid_le_adaptive (hn : threshold ≤ N) (he : Even N) :
    price N (bestLevel N) ≤ price N (rowLevel N) :=
  sum_le_sum fun r hr => sum_le_sum fun q hq =>
    main_le he (rowLevel_pos hn hr hq) (le_max_left _ _) r q

/-- Two successive applications of Bertrand give a positive row on which
the slope budget pays for at least twice the uniform level. -/
theorem improving_row (hn : threshold ≤ N) :
    ∃ r ∈ outer N, ∃ q ∈ middle N r,
      q < G18.topS N r q (highStart N) ∧ 2 * fixed N ≤ rowLevel N r q := by
  have hh : 3 ≤ highStart N := R51.three_le_z hn (by norm_num : (0.01 : ℝ) ≤ 0.2945)
  obtain ⟨r,pr,hr,hr'⟩ := Nat.exists_prime_lt_and_le_two_mul (highStart N) (by omega)
  obtain ⟨q,pq,hrq,hq'⟩ := Nat.exists_prime_lt_and_le_two_mul r pr.ne_zero
  have hp := zero_lt_one.trans_le (one_le_N hn)
  have ht := Sector.at_tower hn
  have h0 : (0 : ℝ) < highStart N := by exact_mod_cast (by omega : 0 < highStart N)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast pr.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast pq.pos
  have hlog : log (highStart N) ≤ 0.2945 * log N + 1 :=
    (R51.log_z hn (by norm_num : (0.01 : ℝ) ≤ 0.2945)).2
  have hql : log q ≤ 0.3 * log N := by
    have h := log_le_log hq0 (show (q:ℝ) ≤ 4 * highStart N by
      exact_mod_cast (by omega : q ≤ 4 * highStart N))
    rw [log_mul (by norm_num) h0.ne'] at h
    linarith only [h, ht, hlog, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hrl := log_le_log hr0 (Nat.cast_le.mpr hrq.le)
  have hroom : 3 * (r*q*q) ≤ N := by
    have h : 3 * ((r:ℝ)*q*q) ≤ N := by
      apply (log_le_log_iff (by positivity) hp).mp
      rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) hq0.ne',
        log_mul hr0.ne' hq0.ne']
      linarith only [hrl, hql, ht, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
    exact_mod_cast h
  have hm := Nat.mul_pos pr.pos pq.pos
  have h1 := Nat.le_mul_of_pos_right (r*q) pq.pos
  have h2 := hr.trans_le (Nat.le_mul_of_pos_right r pq.pos)
  have hu : r*q*q < N := by omega
  have hqN := (Nat.le_mul_of_pos_left q hm).trans_lt hu
  have hrN : r^3 < N := by
    rw [pow_succ, sq]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left r hrq.le) hrq.le).trans_lt hu
  refine ⟨r, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hrq.trans hqN),pr⟩,hr.le,hrN⟩,
    q, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqN,pq⟩,hrq,hu⟩,?_,?_⟩
  · rw [G18.topS, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hm,
      mul_comm (q+1), Nat.mul_succ]
    omega
  · have hf0 : (0:ℝ) < fixed N := by exact_mod_cast (fixed_pos hn)
    have hf := log_le_log hf0 (fixed_le hn)
    rw [log_rpow hp] at hf
    rw [le_rowLevel_iff hm, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, budget]
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul hr0.ne' hq0.ne',
      log_pow, log_mul (by norm_num) hf0.ne', log_rpow hp, Nat.cast_ofNat]
    linarith only [hrl, hql, hf, ht, log_two_lt_d9]

private theorem strict_price (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hf : D ≤ fixed N) (d : ℕ → ℕ → ℕ)
    (hu : ∀ r ∈ outer N, ∀ q ∈ middle N r, D ≤ d r q)
    (ha : ∀ r ∈ outer N, ∀ q ∈ middle N r, rowLevel N r q ≤ d r q) :
    price N d < price N (fun _ _ => D) := by
  obtain ⟨r,hr,q,hq,hlen,hgain⟩ := improving_row hn
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (fixed N)
    (Nat.ne_of_gt (fixed_pos hn))
  have hpr := ((hhi.trans hgain).trans_lt (rowLevel_lt_highStart hn hr hq)).trans_le
    (mem_filter.mp hr).2.1
  have hg := J15.G_lt_of_prime he hp hpr (hf.trans_lt hlo)
    ((hhi.trans hgain).trans (ha r hr q hq))
  refine sum_lt_sum (fun a ha' => sum_le_sum fun b hb =>
    main_le he hd (hu a ha' b hb) a b) ⟨r,hr,?_⟩
  refine sum_lt_sum (fun b hb => main_le he hd (hu r hr b hb) r b) ⟨q,hq,?_⟩
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlen)) (Selberg.G_pos he hd r) hg) (by norm_num)

/-- The hybrid main term is strictly smaller than that of I13.fixed_level. -/
theorem hybrid_lt_fixed (hn : threshold ≤ N) (he : Even N) :
    price N (bestLevel N) < price N (fun _ _ => fixed N) :=
  strict_price hn he (fixed_pos hn) le_rfl (bestLevel N)
    (fun _ _ _ _ => le_max_right _ _) (fun _ _ _ _ => le_max_left _ _)

/-- The prescribed slope budget itself strictly improves on I13.power_level. -/
theorem adaptive_lt_power (hn : threshold ≤ N) (he : Even N) :
    price N (rowLevel N) < price N (fun _ _ => ⌊(N : ℝ)^(0.16666 : ℝ)⌋₊) := by
  refine strict_price hn he (Nat.floor_pos.mpr (one_le_rpow (one_le_N hn) (by norm_num)))
    (Nat.floor_mono (I13.power_le_cutoff hn)) (rowLevel N) ?_ (fun _ _ _ _ => le_rfl)
  exact fun r hr q hq => le_rowLevel hn hr hq ((Nat.floor_le (by positivity)).trans
    (rpow_le_rpow_of_exponent_le (one_le_N hn) (by norm_num)))

end Article169.L13
