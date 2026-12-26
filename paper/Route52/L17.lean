import Article169

/-! A Selberg level tailored to the smaller factor in each high pair.
The extra divisor A lets the same estimate absorb a logarithmic debit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.L17
open Finset Real OffDiagonal

variable {N r : ℕ} {A : ℝ}

/-- Real level before rounding, with A between one and log N. -/
def radius (N r : ℕ) (A : ℝ) : ℝ :=
  Real.sqrt ((N : ℝ) / ((r : ℝ) * log N ^ 5 * A))

def D (N r : ℕ) (A : ℝ) := ⌊radius N r A⌋₊

/-- The main term uses the exact row length and the enlarged support. -/
def price (N : ℕ) (A : ℝ) : ℝ :=
  ∑ r ∈ U15.rows N, ((N / r - r : ℕ) : ℝ) / Selberg.G N r (D N r A)

private theorem npos (hn : threshold ≤ N) : 0 < (N : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))

private theorem large (hn : threshold ≤ N) : 1 ≤ log N := by
  linarith only [Sector.at_tower hn]

private theorem small_log (hn : threshold ≤ N) :
    log (log N) ≤ log N / 4000 := by
  have hl := zero_lt_one.trans_le (large hn)
  have h := log_le_sub_one_of_pos (show 0 < log N / 10000 by positivity)
  rw [log_div hl.ne' (by norm_num)] at h
  linarith only [h, log_le_sub_one_of_pos (show (0 : ℝ) < 10000 by norm_num),
    Sector.at_tower hn]

private theorem rpos (hr : r ∈ U15.rows N) : 0 < (r : ℝ) := by
  exact_mod_cast (U15.row_prime hr).pos

private theorem log_radius (hn : threshold ≤ N) (hr : r ∈ U15.rows N) (ha : 1 ≤ A) :
    log (radius N r A) = (log N - log r - 5 * log (log N) - log A) / 2 := by
  have hp := rpos hr
  have hl := zero_lt_one.trans_le (large hn)
  have hN := npos hn
  have ha' := zero_lt_one.trans_le ha
  unfold radius
  rw [log_sqrt (by positivity), log_div hN.ne' (by positivity),
    log_mul (by positivity) ha'.ne', log_mul hp.ne' (by positivity), log_pow, Nat.cast_ofNat]
  ring

/-- Even the shortest rows at least double the old level. -/
theorem twice (hn : threshold ≤ N) (hr : r ∈ U15.rows N) (ha : 1 ≤ A)
    (ha' : A ≤ log N) : 2 * Level.cap N ≤ D N r A := by
  have hp := rpos hr
  have hl := zero_lt_one.trans_le (large hn)
  have hN := npos hn
  have hA := zero_lt_one.trans_le ha
  have hs : (r : ℝ) ^ 2 < N := by exact_mod_cast (mem_filter.mp hr).2
  have hlog := log_lt_log (by positivity) hs
  rw [log_pow, Nat.cast_ofNat] at hlog
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (Level.cap_le N) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply (log_le_log_iff (by positivity) (by unfold radius; positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_rpow hN, log_radius hn hr ha]
  linarith only [hlog, log_le_log hA ha', small_log hn, Sector.at_tower hn, log_two_lt_d9]

theorem pos (hn : threshold ≤ N) (hr : r ∈ U15.rows N) (ha : 1 ≤ A)
    (ha' : A ≤ log N) : 1 ≤ D N r A := by
  have := twice hn hr ha ha'
  have := Level.pos hn
  omega

/-- The logarithmic cost of rounding the row level is at most log 2. -/
theorem log_D (hn : threshold ≤ N) (hr : r ∈ U15.rows N) (ha : 1 ≤ A)
    (ha' : A ≤ log N) :
    let x := (log N - log r - 5 * log (log N) - log A) / 2
    x - log 2 ≤ log (D N r A) ∧ log (D N r A) ≤ x := by
  dsimp only
  rw [← log_radius hn hr ha]
  have hd : (1 : ℝ) ≤ D N r A := by exact_mod_cast pos hn hr ha ha'
  have hle : (D N r A : ℝ) ≤ radius N r A := Nat.floor_le (Real.sqrt_nonneg _)
  have hd' := zero_lt_one.trans_le hd
  refine ⟨?_, log_le_log hd' hle⟩
  have hlt : radius N r A < (D N r A : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl := log_le_log (hd'.trans_le hle)
    (show radius N r A ≤ 2 * D N r A by linarith)
  rw [log_mul (by norm_num) hd'.ne'] at hl
  linarith

private theorem row_logs (hr : r ∈ U15.rows N) :
    0.41175 * log N < log r ∧ log r < log N / 2 := by
  have hp := rpos hr
  have hs : (r : ℝ) ^ 2 < N := by exact_mod_cast (mem_filter.mp hr).2
  have hlog := log_lt_log (by positivity) hs
  rw [log_pow, Nat.cast_ofNat] at hlog
  exact ⟨(mem_filter.mp (mem_filter.mp hr).1).2, by linarith only [hlog]⟩

/-- Only the prime interval between the high threshold and the square root is charged. -/
theorem row_log_mass (hn : threshold ≤ N) :
    (∑ r ∈ U15.rows N, log r / ((r : ℝ) - 1)) ≤ 0.0882501 * log N := by
  let b := Z15.bot N
  let t := Nat.sqrt N
  have hN := npos hn
  have hl := zero_lt_one.trans_le (large hn)
  have hb : 2 ≤ b := Z15.two_le_bot hn
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbot : 0.41175 * log N - 1 ≤ log b := by
    have hx := rpow_pos_of_pos hN (1647/4000 : ℝ)
    have h : (N : ℝ) ^ (1647/4000 : ℝ) ≤ 2 * b := by
      have h1 : (2 : ℝ) ≤ b := by exact_mod_cast hb
      have h2 : (N : ℝ) ^ (1647/4000 : ℝ) < b + 1 := Nat.lt_floor_add_one _
      linarith only [h1,h2]
    have hh := log_le_log hx h
    rw [log_rpow hN, log_mul (by norm_num) hb0.ne'] at hh
    linarith only [hh,log_two_lt_d9]
  have sub : U15.rows N ⊆ t.primesLE \ b.primesLE := by
    intro p hp
    have hpt : p ≤ t := Nat.le_sqrt.mpr (by
      simpa only [sq] using (mem_filter.mp hp).2.le)
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpt,U15.row_prime hp⟩,fun h => ?_⟩
    have hlog := log_le_log (rpos hp) (show (p : ℝ) ≤ b by
      exact_mod_cast Nat.le_of_mem_primesLE h)
    change log p ≤ log (Z15.bot N) at hlog
    linarith only [hlog,(row_logs hp).1,Z15.log_bot_upper hn]
  by_cases hbt : b ≤ t
  · have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have ht := log_le_log (by positivity) (show (t : ℝ) * t ≤ N by exact_mod_cast Nat.sqrt_le N)
    rw [log_mul ht0.ne' ht0.ne'] at ht
    calc
      _ ≤ ∑ r ∈ t.primesLE \ b.primesLE, log r / ((r : ℝ) - 1) := by
        refine sum_le_sum_of_subset_of_nonneg sub fun r hr _ => ?_
        have h1 : (1 : ℝ) ≤ r := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hr).1).one_lt.le
        exact div_nonneg (log_nonneg h1) (sub_nonneg.mpr h1)
      _ ≤ _ := by
        rw [sum_sdiff_eq_sub (Nat.primesLE_mono hbt)]
        change Window.B t - Window.B b ≤ _
        linarith only [(Window.bracket (hb.trans hbt)).2, (Window.bracket hb).1,
          hbot, ht, Sector.at_tower hn]
  · rw [sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono (le_of_not_ge hbt))] at sub
    rw [subset_empty.mp sub,sum_empty]
    positivity

theorem row_mass (hn : threshold ≤ N) :
    (∑ r ∈ U15.rows N, 1 / (r : ℝ)) ≤ 0.215 := by
  have hl := zero_lt_one.trans_le (large hn)
  apply le_of_mul_le_mul_left _ (show 0 < 0.41175 * log N by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ r ∈ U15.rows N, log r / ((r : ℝ) - 1) := by
      refine sum_le_sum fun r hr => ?_
      have h1 : (1 : ℝ) < r := by exact_mod_cast (U15.row_prime hr).one_lt
      rw [← mul_div_assoc, mul_one]
      exact (div_le_div_of_nonneg_right (row_logs hr).1.le (rpos hr).le).trans
        (div_le_div_of_nonneg_left (log_nonneg h1.le) (sub_pos.mpr h1)
          (sub_le_self _ zero_le_one))
    _ ≤ _ := by linarith only [row_log_mass hn, hl]

/-- Scale for the aggregate endpoint loss. -/
def budget (N : ℕ) (A : ℝ) : ℝ := (N : ℝ) / (log N ^ 3 * A)

private theorem level_sq (hn : threshold ≤ N) (hr : r ∈ U15.rows N) (ha : 1 ≤ A) :
    ((D N r A : ℝ) * log N) ^ 2 ≤ budget N A * (1 / (r : ℝ)) := by
  have hp := rpos hr
  have hl := zero_lt_one.trans_le (large hn)
  have hA := zero_lt_one.trans_le ha
  have hle : (D N r A : ℝ) ≤ radius N r A := Nat.floor_le (Real.sqrt_nonneg _)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2)
    (sq_nonneg _)).trans (le_of_eq ?_)
  unfold radius budget
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- One row, including the exceptional prime and the whole Selberg endpoint. -/
theorem row_upper (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (ha : 1 ≤ A) (ha' : A ≤ log N) :
    ((Q16.Q N r).card : ℝ) ≤ ((N / r - r : ℕ) : ℝ) / Selberg.G N r (D N r A) +
      0.09 * budget N A * (1 / (r : ℝ)) := by
  have hd := pos hn hr ha ha'
  have hd1 : (1 : ℝ) ≤ D N r A := by exact_mod_cast hd
  have hl := large hn
  have h := X05.row_bound (mem_filter.mp hr).1 (Selberg.plan he hd r)
  rw [Selberg.exact_main] at h
  have herr := Y09.endpoint_le (D := D N r A) (Selberg.plan he hd r)
    (by norm_num : (0 : ℝ) ≤ 1) (fun _ hs => Selberg.weight_le he hs)
    (fun _ hs => (Y15.mem_family.mp hs).2)
  rw [one_mul] at herr
  have hlog : 1 + log (D N r A) ≤ 0.295 * log N := by
    have hlogD := (log_D hn hr ha ha').2
    linarith only [hlogD, (row_logs hr).1, log_nonneg hl, log_nonneg ha, Sector.at_tower hn]
  have hx := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (D N r A) : (0 : ℝ) ≤ _)
  have hp : 0 ≤ 1 + log (D N r A) := add_nonneg zero_le_one (log_nonneg hd1)
  have hu := herr.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp) hx 2)
  have hbig : (100 : ℝ) ≤ D N r A * log N :=
    (show (100 : ℝ) ≤ log N by linarith only [Sector.at_tower hn]).trans
      (le_mul_of_one_le_left (zero_le_one.trans hl) hd1)
  have hsq := pow_le_pow_left₀ (by norm_num) hbig 2
  linarith only [h, hu, hsq, level_sq hn hr ha]

/-- The saving in row mass allows a fifth power of the logarithm in the cutoff. -/
theorem count_upper (hn : threshold ≤ N) (he : Even N) (ha : 1 ≤ A) (ha' : A ≤ log N) :
    (count N : ℝ) ≤ price N A + 0.01935 * budget N A := by
  have h := sum_le_sum (fun r hr => row_upper hn he hr ha ha')
  rw [sum_add_distrib, ← mul_sum] at h
  rw [U15.count_eq, Nat.cast_sum]
  have hb : 0 ≤ budget N A := by
    have hl := large hn
    unfold budget
    positivity
  refine h.trans (add_le_add le_rfl ?_)
  linarith only [mul_le_mul_of_nonneg_left (row_mass hn) hb]

private theorem diagonal_le (hn : threshold ≤ N) (ha : 1 ≤ A) (ha' : A ≤ log N) :
    ((Q06.diagonal N).card : ℝ) ≤ 0.00065 * budget N A := by
  have hN := npos hn
  have hl := zero_lt_one.trans_le (large hn)
  have hA := zero_lt_one.trans_le ha
  have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by positivity) hN.le).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le N
  have hc : ((Q06.diagonal N).card : ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast Q06.card_le_sqrt N
  have hu : 2000 * Real.sqrt N ≤ budget N A := by
    unfold budget
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity), log_sqrt hN.le,
      log_div hN.ne' (by positivity), log_mul (by positivity) hA.ne', log_pow, Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 2000 by norm_num),
      log_le_log hA ha', small_log hn, Sector.at_tower hn]
  linarith only [hc, hs, hu, Real.sqrt_nonneg (N : ℝ)]

/-- Pairs include the diagonal, with the smaller prime in the first coordinate. -/
theorem pairs_upper (hn : threshold ≤ N) (he : Even N) (ha : 1 ≤ A) (ha' : A ≤ log N) :
    ((Q02.pairs N).card : ℝ) ≤ price N A + 0.02 * budget N A := by
  rw [← Q02.exact_pairs]
  have h : (Sector.highB N : ℝ) ≤ (count N : ℝ) + (Q06.diagonal N).card := by
    exact_mod_cast OffDiagonal.bound N
  linarith only [h, count_upper hn he ha ha', diagonal_le hn ha ha']

/-- Replacing each prime logarithm by log N counts each high pair at most once. -/
theorem debit_le_pairs (N : ℕ) :
    18 * (∑ p ∈ Cut.dead N, log p) ≤ 18 * log N * (Q02.pairs N).card := by
  have hcard : ((Cut.dead N).card : ℝ) ≤ (Q02.pairs N).card := by
    rw [← Q02.exact_pairs]
    exact_mod_cast R56.dead_card_le N
  have hl : 0 ≤ log N := by
    rcases Nat.eq_zero_or_pos N with h|h
    · simp [h]
    exact log_nonneg (by exact_mod_cast h)
  have hsum : (∑ p ∈ Cut.dead N, log p) ≤ ∑ _p ∈ Cut.dead N, log N := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hlt, hpr⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (mem_range.mp hlt).le)
  rw [sum_const, nsmul_eq_mul] at hsum
  linarith only [hsum, mul_le_mul_of_nonneg_right hcard hl]

private theorem huge (hn : threshold ≤ N) : (10 : ℝ)^100 ≤ log N := by
  linarith only [K15.huge hn]

/-- For unweighted pairs the cutoff is the floor of sqrt(N / (r log^5 N)). -/
theorem pairs_le (hn : threshold ≤ N) (he : Even N) :
    ((Q02.pairs N).card : ℝ) ≤ price N 1 + H N / 10^100 := by
  refine (pairs_upper hn he le_rfl (large hn)).trans (add_le_add le_rfl ?_)
  have hl := zero_lt_one.trans_le (large hn)
  have hN := npos hn
  unfold budget H
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (Sector.cn N).le hl.le, huge hn]

/-- The enlarged support also controls the off-diagonal count alone. -/
theorem upper (hn : threshold ≤ N) (he : Even N) :
    (count N : ℝ) ≤ price N 1 + H N / 10^100 := by
  have h := (OffDiagonal.sandwich hn).1
  rw [Q02.exact_pairs] at h
  exact (Nat.cast_le.mpr h).trans (pairs_le hn he)

/-- The absolute remainder includes the factor 18 log N and the diagonal. -/
theorem weighted_pairs (hn : threshold ≤ N) (he : Even N) (ha : 10^100 ≤ A)
    (ha' : A ≤ log N) :
    18 * log N * (Q02.pairs N).card ≤ 18 * log N * price N A + H N / 10^100 := by
  have hA : 1 ≤ A := (by norm_num : (1 : ℝ) ≤ 10^100).trans ha
  have hl := zero_lt_one.trans_le (large hn)
  refine (mul_le_mul_of_nonneg_left
    (pairs_upper hn he hA ha') (by positivity : 0 ≤ 18 * log N)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  have hN := npos hn
  have hp := zero_lt_one.trans_le hA
  unfold budget H
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (Sector.cn N).le hp.le, ha]

theorem debit_upper (hn : threshold ≤ N) (he : Even N) (ha : 10^100 ≤ A)
    (ha' : A ≤ log N) :
    18 * (∑ p ∈ Cut.dead N, log p) ≤ 18 * log N * price N A + H N / 10^100 :=
  (debit_le_pairs N).trans (weighted_pairs hn he ha ha')

/-- The weighted debit needs only a fixed multiple of the fifth logarithmic power. -/
theorem debit_le (hn : threshold ≤ N) (he : Even N) :
    18 * (∑ p ∈ Cut.dead N, log p) ≤
      18 * log N * price N (10^100) + H N / 10^100 :=
  debit_upper hn he le_rfl (huge hn)

/-- The pure sixth-power cutoff is also admissible for the weighted sum. -/
theorem debit_log (hn : threshold ≤ N) (he : Even N) :
    18 * (∑ p ∈ Cut.dead N, log p) ≤
      18 * log N * price N (log N) + H N / 10^100 :=
  debit_upper hn he (huge hn) le_rfl

/-- The level tracks half the logarithm of the cofactor, uniformly in the row. -/
theorem log_scale (hn : threshold ≤ N) (hr : r ∈ U15.rows N) (ha : 1 ≤ A)
    (ha' : A ≤ log N) :
    (1 - log r / log N) / 2 - 1 / 10^100 ≤ log (D N r A) / log N ∧
    log (D N r A) / log N ≤ (1 - log r / log N) / 2 := by
  have hl := zero_lt_one.trans_le (large hn)
  have hA := zero_lt_one.trans_le ha
  have h := log_le_sub_one_of_pos (show 0 < log N / 10^110 by positivity)
  rw [log_div hl.ne' (by positivity), log_pow, Nat.cast_ofNat] at h
  obtain ⟨lo,hi⟩ := log_D hn hr ha ha'
  constructor
  · field_simp
    linarith only [h, log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num),
      K15.huge hn, log_two_lt_d9, log_le_log hA ha', lo]
  · field_simp
    linarith only [hi, log_nonneg (large hn), log_nonneg ha]

theorem D_lt (hn : threshold ≤ N) (hr : r ∈ U15.rows N) (ha : 1 ≤ A)
    (ha' : A ≤ log N) : D N r A < r := by
  have hd : (1 : ℝ) ≤ D N r A := by exact_mod_cast pos hn hr ha ha'
  have h : log (D N r A) < log r := by
    linarith only [(log_D hn hr ha ha').2, (row_logs hr).1, large hn,
      log_nonneg (large hn), log_nonneg ha]
  exact_mod_cast (log_lt_log_iff (zero_lt_one.trans_le hd) (rpos hr)).mp h

/-- Every positive-length row gains at least one new singleton modulus. -/
theorem better (hn : threshold ≤ N) (he : Even N) (ha : 1 ≤ A) (ha' : A ≤ log N) :
    price N A < Selberg.price N (Level.cap N) := by
  have hd := K14.two_le_D hn
  have ht := Level.twice hn
  obtain ⟨r,hr,hlen,_⟩ := (J15.price_lt_iff he (by omega : 1 ≤ K14.D N)
    (by omega : K14.D N ≤ Level.cap N)).mp (Level.better hn he)
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (Level.cap N) (by omega)
  have hpd := hu.trans (twice hn hr ha ha')
  refine sum_lt_sum (fun s hs => J15.row_le he (Level.pos hn)
    (le_trans (by omega : Level.cap N ≤ 2 * Level.cap N) (twice hn hs ha ha')) s) ?_
  exact ⟨r,hr,J15.row_lt_of_prime he (Level.pos hn) hlen hp
    (hpd.trans_lt (D_lt hn hr ha ha')) hl hpd⟩

/-- Independent row plans on these supports cannot lower the main term further. -/
theorem optimum (he : Even N) (v : ∀ r, Quadratic.Plan r)
    (hv : ∀ r ∈ U15.rows N, (v r).family ⊆ Y15.family r (D N r A)) :
    price N A ≤ ∑ r ∈ U15.rows N, X05.main N (v r) :=
  sum_le_sum fun r hr => J06.main_lower he (v r) (hv r hr)

private theorem retained (he : Even N) {d z : ℕ} (hd : 2 ≤ d) (hz : 3 ≤ z)
    (hx : 10^12 ≤ log d) (hu : log z ≤ 0.307 * log d + 1) :
    K13.A N z * 0.612 ≤ Selberg.G N z d := by
  have hp : 0 < log d := by linarith only [hx]
  have hz0 : 0 ≤ log z := log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have hgap : 0.62999 * log d ≤ log d - K13.L N z + 0.244 * log d := by
    linarith only [M68.first N (show 2 ≤ z by omega), hu, hx]
  have hpos := lt_of_lt_of_le (by positivity) hgap
  have ha : 0 ≤ K13.A N z := prod_nonneg fun p h =>
    inv_nonneg.mpr (sub_nonneg.mpr (Y15.a_mem_Ioo he (mem_filter.mp h).2).2.le)
  refine le_trans ?_ (F15.cantelli he hd (by positivity : 0 < 0.244 * log d) hpos
    (B := (log z)^2 + 50 * log z) ?_)
  · apply mul_le_mul_of_nonneg_left _ ha
    rw [le_sub_comm, div_le_iff₀ (pow_pos hpos 2)]
    have hz' : log z + 25 ≤ 0.30701 * log d := by linarith only [hu, hx]
    linarith only [pow_le_pow_left₀ (by positivity) hz' 2,
      pow_le_pow_left₀ (by positivity) hgap 2, sq_nonneg (log d)]
  · rw [F14.variance he]
    exact mul_le_mul_of_nonneg_left (F13.variance_bound N hz) ha

/-- A dimension-two lower bound at any sufficiently large level below the row prime.
The auxiliary primes go up to the ceiling of d raised to 0.307. -/
theorem mass_lower (hn : threshold ≤ N) (he : Even N) {d : ℕ}
    (hd : 2 ≤ d) (hdr : d ≤ r) (hlog : 0.24 * log N ≤ log d) :
    (log d)^2 ≤ 11.95 * CN N * Selberg.G N r d := by
  have hl := zero_lt_one.trans_le (large hn)
  have hx : 10^12 ≤ log d := by linarith only [hlog, Sector.at_tower hn]
  let b := 0.307 * log d / log N
  have hb : 0.01 ≤ b := (le_div_iff₀ hl).mpr (by linarith only [hlog, hl])
  let z := Cut.z N b
  have hz : 3 ≤ z := R51.three_le_z hn hb
  have hb' : b * log N = 0.307 * log d := div_mul_cancel₀ _ hl.ne'
  have hbound := R51.log_z hn hb
  rw [hb'] at hbound
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hzr : z ≤ r := by
    apply le_trans _ hdr
    have h : log z ≤ log d := by linarith only [hbound.2, hx]
    exact_mod_cast (log_le_log_iff hz0 hd0).mp h
  have hsub : Y15.family z d ⊆ Y15.family r d := by
    intro s hs
    refine Y15.mem_family.mpr ⟨?_,(Y15.mem_family.mp hs).2⟩
    intro p hp
    obtain ⟨hlt,hpr⟩ := mem_filter.mp (Y15.allowed hs hp)
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hlt).trans_le hzr),hpr⟩
  have hg : K13.A N z * 0.612 ≤ Selberg.G N r d := by
    refine (retained he hd hz hx hbound.2).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hsub fun s hs _ =>
      (Y05.g_pos (Y15.a_bounds he r d s hs)).le
  let v := Q11.density ((primes z).erase 2)
  have hv : 0 ≤ v := Q11.density_nonneg _ fun p h => (mem_filter.mp (mem_of_mem_erase h)).2
  have hv' : v * log z ≤ 0.774 :=
    F16.density_bound hn hz (by linarith only [hlog,hbound.1,hl])
  have hvd : v * (0.307 * log d) ≤ 0.774 :=
    (mul_le_mul_of_nonneg_left hbound.1 hv).trans hv'
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hprod : 0.8713 ≤ CN N * K13.A N z * v^2 := G13.product_lower_strong hN he hz
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have ha : 0 ≤ K13.A N z := prod_nonneg fun p h =>
    inv_nonneg.mpr (sub_nonneg.mpr (Y15.a_mem_Ioo he (mem_filter.mp h).2).2.le)
  have hp : 0 < log d := by linarith only [hx]
  have hv2 := pow_le_pow_left₀ (by positivity) hvd 2
  linarith only [mul_le_mul_of_nonneg_right hprod (sq_nonneg (log d)),
    mul_le_mul_of_nonneg_left hv2 (mul_nonneg hcn.le ha),
    mul_le_mul_of_nonneg_left hg hcn.le, mul_nonneg hcn.le ha]

private theorem scaled (hn : threshold ≤ N) (hr : r ∈ U15.rows N) (ha : 1 ≤ A)
    (ha' : A ≤ log N) :
    0.24 * log N ≤ log (D N r A) ∧
    0.03124 * (log N)^3 ≤ log r * (log (D N r A))^2 := by
  have hl := zero_lt_one.trans_le (large hn)
  obtain ⟨lo,hi⟩ := row_logs hr
  have hx : 0 < log r := by linarith only [lo,hl]
  have hc := (log_scale hn hr ha ha').1
  field_simp at hc
  have hd : 0.49999 * (log N - log r) ≤ log (D N r A) := by
    linarith only [hc,hi,hl]
  refine ⟨by linarith only [hd,hl,hi], ?_⟩
  have h₁ := sub_nonneg.mpr hi.le
  have h₂ : 0 ≤ log r - log N / 4 := by linarith only [lo,hl]
  have hbase : (log N)^3 / 8 ≤ log r * (log N - log r)^2 := by
    linarith only [mul_nonneg h₁ (add_nonneg (mul_nonneg hx.le h₁) (mul_nonneg hl.le h₂))]
  have hpow := pow_le_pow_left₀ (by linarith only [hi,hl]) hd 2
  linarith only [hbase, mul_le_mul_of_nonneg_left hpow hx.le, pow_nonneg hl.le 3]

private theorem length_le (N r : ℕ) :
    ((N / r - r : ℕ) : ℝ) ≤ (N : ℝ) / r :=
  (Nat.cast_le.mpr (Nat.sub_le _ _)).trans Nat.cast_div_le

/-- The actual logarithm of each support controls its row price. -/
theorem price_scaled (hn : threshold ≤ N) (he : Even N) (ha : 1 ≤ A) (ha' : A ≤ log N) :
    price N A ≤ 11.95 * H N *
      ∑ r ∈ U15.rows N, (log N / log (D N r A))^2 / r := by
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hd : 2 ≤ D N r A := by
    have := twice hn hr ha ha'
    have := Level.pos hn
    omega
  have hd0 := log_pos (show (1:ℝ) < D N r A by exact_mod_cast (show 1 < D N r A from hd))
  have hg := Selberg.G_pos he (pos hn hr ha ha') r
  have h := mass_lower hn he hd (D_lt hn hr ha ha').le (scaled hn hr ha ha').1
  have hp := rpos hr
  have hl := zero_lt_one.trans_le (large hn)
  have hN := npos hn
  refine (div_le_div_of_nonneg_right (length_le N r) hg.le).trans ?_
  unfold H
  field_simp
  linarith only [h]

/-- A uniform price bound after summing the smaller-prime logarithm. -/
theorem price_upper (hn : threshold ≤ N) (he : Even N) (ha : 1 ≤ A) (ha' : A ≤ log N) :
    price N A ≤ 33.76 * H N := by
  have hl := zero_lt_one.trans_le (large hn)
  have hh := P13.hpos (above hn)
  refine (price_scaled hn he ha ha').trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ r ∈ U15.rows N, (382.53 * H N / log N) * (log r / ((r:ℝ)-1)) := by
      refine sum_le_sum fun r hr => ?_
      have hp := rpos hr
      have h1 : (1:ℝ) < r := by exact_mod_cast (U15.row_prime hr).one_lt
      obtain ⟨hd,hpow⟩ := scaled hn hr ha ha'
      have hd0 : 0 < log (D N r A) := by linarith only [hd,hl]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (log_nonneg h1.le) (sub_pos.mpr h1)
          (sub_le_self _ zero_le_one)) (by positivity : 0 ≤ 382.53 * H N / log N))
      field_simp
      linarith only [hpow, pow_nonneg hl.le 3]
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (row_log_mass hn) (by positivity)).trans ?_
      field_simp
      norm_num

/-- A bound for the high sector with no row sums remaining. -/
theorem high_upper (hn : threshold ≤ N) (he : Even N) :
    (Sector.highB N : ℝ) ≤ 33.76 * H N + H N / 10^100 := by
  rw [Q02.exact_pairs]
  exact (pairs_le hn he).trans (add_le_add (price_upper hn he le_rfl (large hn)) le_rfl)

theorem debit_explicit (hn : threshold ≤ N) (he : Even N) :
    18 * (∑ p ∈ Cut.dead N, log p) ≤ 607.68 * log N * H N + H N / 10^100 := by
  have hl := zero_lt_one.trans_le (large hn)
  have hp := price_upper hn he (by norm_num : (1 : ℝ) ≤ 10^100) (huge hn)
  linarith only [debit_le hn he, mul_le_mul_of_nonneg_left hp hl.le]

end Article169.L17
