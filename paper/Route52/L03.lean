import Article169

/-! A finite lower bound for the late prime sum weighted by the middle logarithmic width. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Article169.L03
open Finset Real Thin

/-- The original sixteen labels, subdivided without moving their endpoints. -/
def edge (i : ℕ) : ℚ := Tables.edges.getD i 0

def price (i : ℕ) : ℚ := 18 - (V20.debits.getD i 0 : ℚ) / 10^7

def node (i j : ℕ) : ℚ := edge i + (edge (i+1) - edge i) * j / 64

/-- The first three terms in the odd series for the logarithm. -/
def lower (b : ℚ) : ℚ :=
  let u := 1 - b - 1/100000
  let x := (u - 589/1000) / (u + 589/1000)
  2 * (x + x^3 / 3 + x^5 / 5)

def amount (i j : ℕ) : ℚ :=
  let a := node i j
  let b := node i (j+1)
  price i * lower b * ((b - a - 1/10^12) / b)

def certificate (i : ℕ) : ℚ := ∑ j ∈ range 64, amount i j

theorem checked : (27369 : ℚ)/10000 ≤ ∑ i ∈ range 16, certificate i := by
  decide +kernel

private theorem endpoints : ∀ i ∈ range 16,
    1/100 ≤ edge i ∧ edge i ≤ edge (i+1) ∧ edge (i+1) ≤ 589/2000 := by
  decide +kernel

variable {N r i j : ℕ} {a b : ℝ}

noncomputable def width (x : ℝ) := log ((1 - x - 0.00001) / 0.589)

/-- At the upper endpoint the width is smallest and still strictly positive. -/
theorem width_lower {b : ℚ} (hb : (b : ℝ) ≤ 0.2945) {x : ℝ} (hx : x ≤ b) :
    0 ≤ (lower b : ℝ) ∧ (lower b : ℝ) ≤ width x := by
  let u := 1 - (b : ℝ) - 1/100000
  let t := (u - 589/1000) / (u + 589/1000)
  have hu : 589/1000 < u := by unfold u; linarith only [hb]
  have hd : 0 < u + 589/1000 := by linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu.le) hd.le
  have ht' : t < 1 := (div_lt_one hd).mpr (by linarith)
  have hratio : (1+t)/(1-t) = u / (589/1000) := by
    rw [div_eq_iff (by linarith : 1-t ≠ 0)]
    unfold t
    field_simp
    ring
  have he : (lower b : ℝ) = 2 * (t + t^3 / 3 + t^5 / 5) := by
    unfold lower t u
    push_cast
    rfl
  rw [he]
  refine ⟨by positivity, ?_⟩
  have h := Real.sum_range_le_log_div ht ht' 3
  rw [hratio] at h
  norm_num [sum_range_succ] at h
  refine le_trans (b := log (u / (589/1000))) (by linarith only [h]) ?_
  apply log_le_log (div_pos (by linarith) (by norm_num))
  rw [show (0.589 : ℝ) = 589/1000 by norm_num, show (0.00001 : ℝ) = 1/100000 by norm_num]
  exact div_le_div_of_nonneg_right (by unfold u; linarith only [hx]) (by norm_num)

/-- Strict cutoffs use the prime prefix ending one integer below the ceiling. -/
private theorem prefix_bounds (hn : threshold ≤ N) (ha : 0.01 ≤ a) :
    a * log N - 11 ≤ ∑ r ∈ primes (Cut.z N a), log r / ((r : ℝ) + 1) ∧
    (∑ r ∈ primes (Cut.z N a), log r / ((r : ℝ) + 1)) ≤ a * log N + 3 := by
  let n := Cut.z N a - 1
  have hz := R51.three_le_z hn ha
  have hn2 : 2 ≤ n := by unfold n; omega
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlo : a * log N ≤ log n + 1 := by
    have h : (Cut.z N a : ℝ) ≤ 2 * n := by
      exact_mod_cast (show Cut.z N a ≤ 2 * n by unfold n; omega)
    have hm := log_le_log (show 0 < (Cut.z N a : ℝ) by
      exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) hp.ne'] at hm
    linarith only [hm, (R51.log_z hn ha).1, log_two_lt_d9]
  have h0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by decide) (above hn))
  have hhi : log n ≤ a * log N := by
    rw [← log_rpow h0]
    exact log_le_log hp (Nat.lt_ceil.mp (show n < Cut.z N a by unfold n; omega)).le
  rw [show primes (Cut.z N a) = n.primesLE from Nat.primesBelow_eq_primesLE_sub_one _]
  constructor
  · exact (by linarith only [hlo] : a * log N - 11 ≤ log n - 10).trans
      (Z03.first_lower hn2)
  · refine (Moment.first (show 1 ≤ n by omega) _ (Subset.refl _)).trans ?_
    linarith only [hhi, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private theorem nested (hn : threshold ≤ N) (hab : a ≤ b) :
    primes (Cut.z N a) ⊆ primes (Cut.z N b) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (le_trans (by decide) (above hn))
  have h : Cut.z N a ≤ Cut.z N b := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hab)
  intro r hr
  obtain ⟨hl, hp⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hl).trans_le h), hp⟩

private theorem cut_iff (hn : threshold ≤ N) (hr : r.Prime) (a : ℝ) :
    Cut.z N a ≤ r ↔ a ≤ log r / log N := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  rw [Cut.z, Nat.ceil_le, le_div_iff₀ (log_pos hN), ← log_rpow h0,
    log_le_log_iff (rpow_pos_of_pos h0 _) (by exact_mod_cast hr.pos)]

theorem slice_bounds (hn : threshold ≤ N)
    (hr : r ∈ primes (Cut.z N b) \ primes (Cut.z N a)) :
    a ≤ log r / log N ∧ log r / log N < b := by
  obtain ⟨h, hout⟩ := mem_sdiff.mp hr
  obtain ⟨hlt, hp⟩ := mem_filter.mp h
  exact ⟨(cut_iff hn hp a).mp (le_of_not_gt fun h => hout (mem_filter.mpr
    ⟨mem_range.mpr h, hp⟩)), lt_of_not_ge fun h => (mem_range.mp hlt).not_ge
      ((cut_iff hn hp b).mpr h)⟩

/-- A lower bound for reciprocal prime mass on a half-open exponent interval. -/
theorem slice_mass (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (b - a - 1/10^12) / b ≤
      ∑ r ∈ primes (Cut.z N b) \ primes (Cut.z N a), 1 / (r : ℝ) := by
  have hb := ha.trans hab
  have hL : 0 < log N := by linarith only [Sector.at_tower hn]
  rw [div_le_iff₀ (by linarith : 0 < b)]
  apply le_of_mul_le_mul_right _ hL
  rw [mul_assoc, sum_mul]
  calc
    _ ≤ ∑ r ∈ primes (Cut.z N b) \ primes (Cut.z N a), log r / ((r : ℝ) + 1) := by
      rw [sum_sdiff_eq_sub (nested hn hab)]
      linarith only [(prefix_bounds hn ha).2, (prefix_bounds hn hb).1, Sector.at_tower hn]
    _ ≤ _ := by
      refine sum_le_sum fun r hr => ?_
      have hp := (mem_filter.mp (mem_sdiff.mp hr).1).2
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hp.pos
      have hlog := (div_lt_iff₀ hL).mp (slice_bounds hn hr).2
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast hp.one_le))
        hr0 (by linarith)).trans (div_le_div_of_nonneg_right hlog.le hr0.le)

/-- The ledger price is exact throughout the label, including its left endpoint. -/
theorem value_eq (hi : i < 16) (hl : (edge i : ℝ) ≤ log r / log N)
    (hu : log r / log N < (edge (i+1) : ℝ)) :
    Band.value N r = (price i : ℝ) := by
  have hle : i ≤ Tables.level N r := by
    by_cases h : 1 ≤ i
    · exact (V18.le_level_iff h (by omega)).mpr hl
    omega
  have hlt : Tables.level N r < i + 1 :=
    lt_of_not_ge fun h => hu.not_ge ((V18.le_level_iff (by omega : 1 ≤ i+1) (by omega)).mp h)
  rw [Band.value, show Tables.level N r = i by omega, V20.debit, price]
  push_cast
  rfl

noncomputable def weightedPrefix (N : ℕ) (x : ℝ) :=
  ∑ r ∈ primes (Cut.z N x), Band.value N r / (r : ℝ) * width (log r / log N)

/-- A single box contributes its reciprocal mass times its least weighted width. -/
private theorem box_bound (hn : threshold ≤ N) (hi : i < 16)
    {a b : ℚ} (ha : 0.01 ≤ (a : ℝ)) (hab : (a : ℝ) ≤ b) (hb : (b : ℝ) ≤ 0.2945)
    (hlo : (edge i : ℝ) ≤ a) (hhi : (b : ℝ) ≤ edge (i+1)) :
    (price i : ℝ) * lower b * (((b : ℝ) - a - 1/10^12) / b) ≤
      weightedPrefix N b - weightedPrefix N a := by
  have hp : 0 ≤ (price i : ℝ) := by
    have hd := (V20.debit_bounds i).2
    unfold price
    push_cast
    unfold V20.debit at hd
    linarith only [hd]
  have hw := (width_lower hb (le_refl (b : ℝ))).1
  refine (mul_le_mul_of_nonneg_left (slice_mass hn ha hab) (mul_nonneg hp hw)).trans ?_
  rw [mul_sum, weightedPrefix, weightedPrefix, ← sum_sdiff_eq_sub (nested hn hab)]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hl, hu⟩ := slice_bounds hn hr
  rw [value_eq hi (hlo.trans hl) (hu.trans_le hhi)]
  calc
    _ = (price i : ℝ) / r * (lower b : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (width_lower hb hu.le).2
      (div_nonneg hp (Nat.cast_nonneg _))

private theorem node_first (i : ℕ) : node i 0 = edge i := by simp [node]

private theorem node_last (i : ℕ) : node i 64 = edge (i+1) := by
  norm_num [node]

private theorem node_mono (hi : i < 16) : Monotone (node i) := by
  intro j k hjk
  have h := sub_nonneg.mpr (endpoints i (mem_range.mpr hi)).2.1
  unfold node
  gcongr

private theorem amount_le (hn : threshold ≤ N) (hi : i < 16) (hj : j < 64) :
    (amount i j : ℝ) ≤
      weightedPrefix N (node i (j+1)) - weightedPrefix N (node i j) := by
  obtain ⟨ha, _, hb⟩ := endpoints i (mem_range.mpr hi)
  have h1 : (0.01 : ℝ) ≤ edge i := by
    have h := (Rat.cast_le (K := ℝ)).mpr ha
    push_cast at h
    linarith only [h]
  have h2 : (edge (i+1) : ℝ) ≤ 0.2945 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at h
    linarith only [h]
  have hl : (edge i : ℝ) ≤ node i j :=
    Rat.cast_le.mpr ((node_first i).symm.le.trans (node_mono hi (Nat.zero_le j)))
  have hr : (node i (j+1) : ℝ) ≤ edge (i+1) :=
    Rat.cast_le.mpr ((node_mono hi hj).trans_eq (node_last i))
  unfold amount
  push_cast
  exact box_bound hn hi (h1.trans hl) (Rat.cast_le.mpr (node_mono hi (Nat.le_succ j)))
    (hr.trans h2) hl hr

/-- A certified lower bound for each original label, with strict upper cutoff. -/
theorem label_lower (hn : threshold ≤ N) (hi : i < 16) :
    (certificate i : ℝ) ≤ weightedPrefix N (edge (i+1)) - weightedPrefix N (edge i) := by
  rw [certificate, Rat.cast_sum]
  refine (sum_le_sum fun j hj => amount_le hn hi (mem_range.mp hj)).trans_eq ?_
  rw [sum_range_sub (fun j => weightedPrefix N (node i j)), node_last, node_first]

/-- The sixteen disjoint labels cover the entire late interval. -/
theorem late_lower_strong (hn : threshold ≤ N) :
    2.7369 ≤ ∑ r ∈ latePrimes N, Band.value N r / (r : ℝ) *
      log ((1 - log r / log N - 0.00001) / 0.589) := by
  have h := (Rat.cast_le (K := ℝ)).mpr checked
  rw [Rat.cast_sum] at h
  have h0 : (edge 0 : ℝ) = Sift.ordinary := by
    rw [show edge 0 = 100/1149 by decide +kernel]
    norm_num [Sift.ordinary]
  have h16 : (edge 16 : ℝ) = 0.2945 := by
    rw [show edge 16 = 589/2000 by decide +kernel]
    norm_num
  calc
    (2.7369 : ℝ) = ((27369/10000 : ℚ) : ℝ) := by norm_num
    _ ≤ ∑ i ∈ range 16, (certificate i : ℝ) := h
    _ ≤ ∑ i ∈ range 16,
        (weightedPrefix N (edge (i+1)) - weightedPrefix N (edge i)) :=
      sum_le_sum fun i hi => label_lower hn (mem_range.mp hi)
    _ = weightedPrefix N (edge 16) - weightedPrefix N (edge 0) :=
      sum_range_sub (fun i => weightedPrefix N (edge i)) 16
    _ = _ := by
      rw [h0, h16, weightedPrefix, weightedPrefix, ← sum_sdiff_eq_sub
        (nested hn (by norm_num [Sift.ordinary] : Sift.ordinary ≤ 0.2945))]
      rfl

/-- The logarithm is positive on the full late interval. -/
theorem width_pos (hn : threshold ≤ N) (hr : r ∈ latePrimes N) :
    0 < log ((1 - log r / log N - 0.00001) / 0.589) := by
  apply log_pos
  rw [one_lt_div (by norm_num : (0 : ℝ) < 0.589)]
  linarith only [(I17.late_range hn hr).2]

theorem late_lower (hn : threshold ≤ N) :
    2.6 ≤ ∑ r ∈ latePrimes N, Band.value N r / (r : ℝ) *
      log ((1 - log r / log N - 0.00001) / 0.589) :=
  le_trans (by norm_num) (late_lower_strong hn)

end Article169.L03
