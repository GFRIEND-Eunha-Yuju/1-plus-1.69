import Article169

/-! Mark a charged prime and sieve its complementary factor in the original group bounds. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open scoped Classical

namespace Article169.J10a
open Finset Tables Angle Pricing Sift

variable {N i p r m : ℕ}

/-- Eligible marks in one half-open price interval. -/
def band (N i : ℕ) := F11.eligible N (U20.band N i)

theorem band_prime (hr : r ∈ band N i) : r.Prime :=
  (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).2

/-- The finer price grid lies entirely in ledger level 15. -/
theorem band_level (hi : i < 20) (hr : r ∈ U20.band N i) : level N r = 15 := by
  obtain ⟨_, hl, hu⟩ := mem_filter.mp hr
  have hgrid : ∀ k : Fin 20, 483039600 ≤ cuts.getD k.val 0 ∧
      cuts.getD (k.val + 1) 0 ≤ 515872275 := by decide +kernel
  have ha : (483039600 : ℝ) ≤ cuts.getD i 0 := by exact_mod_cast (hgrid ⟨i, hi⟩).1
  have hb : (cuts.getD (i+1) 0 : ℝ) ≤ 515872275 := by exact_mod_cast (hgrid ⟨i, hi⟩).2
  have hlo : 15 ≤ level N r := by
    apply (V18.le_level_iff (by decide : 1 ≤ 15) (by decide)).mpr
    change (((1051 : ℚ) / 4000 : ℚ) : ℝ) ≤ _
    push_cast
    linarith only [ha, hl]
  have hhi : ¬16 ≤ level N r := by
    intro h
    have he := (V18.le_level_iff (by decide : 1 ≤ 16) (by decide)).mp h
    change (((589 : ℚ) / 2000 : ℚ) : ℝ) ≤ _ at he
    push_cast at he
    linarith only [hb, hu, he]
  omega

theorem mem_band_iff (hi : i < 20) :
    r ∈ band N i ↔ r ∈ primes N ∧ ¬r ∣ N ∧ level N r = 15 ∧
      U18.endpoint i ≤ Real.log r / Real.log N ∧
      Real.log r / Real.log N < U18.endpoint (i+1) := by
  constructor
  · intro h
    obtain ⟨hr, hd⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp hr).1, hd, band_level hi hr, (mem_filter.mp hr).2⟩
  · rintro ⟨hr, hd, _, hb⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr, hb⟩, hd⟩

private theorem live_pool (hp : p ∈ live N) : p ∈ pool N := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hr.1, (Exceptions.conditions hc hr).2.2.1⟩

/-- For a live prime, restriction to the eligible band loses no mark. -/
theorem segment_eq (hp : p ∈ live N) (i : ℕ) :
    U18.segment N (N-p) i = (band N i).filter (fun r => r ∣ N-p) := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  obtain ⟨hpr, hl, _, _, hs⟩ := Exceptions.conditions hc hr
  ext r
  constructor
  · intro h
    obtain ⟨hm, hb⟩ := mem_filter.mp h
    obtain ⟨hprime, hd, hz⟩ := Nat.mem_primeFactors.mp hm
    have hlt := (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd).trans_lt
      (Nat.sub_lt (hpr.pos.trans hl) hpr.pos)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hlt, hprime⟩, hb⟩,
      F11.not_dvd_of_hit (live_pool hp) hprime hd⟩, hd⟩
  · intro h
    obtain ⟨hb, hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨band_prime hb, hd, hs.ne_zero⟩,
      (mem_filter.mp (mem_filter.mp hb).1).2⟩

/-- Multiplication by a marked prime turns precisely the prime tails into semiprimes. -/
theorem two_mul_iff (hr : r.Prime) (hm : 2 ≤ m) : Two (r*m) ↔ m.Prime := by
  constructor
  · rintro (hp | ⟨a, b, ha, hb, _, he⟩)
    · exact False.elim (Nat.not_prime_mul hr.ne_one (by omega) hp)
    have hd : r ∣ a*b := he ▸ dvd_mul_right r m
    rcases hr.dvd_mul.mp hd with hd | hd
    · have eq := ((Nat.dvd_prime ha).mp hd).resolve_left hr.ne_one
      rw [← eq] at he
      rwa [Nat.eq_of_mul_eq_mul_left hr.pos he]
    · have eq := ((Nat.dvd_prime hb).mp hd).resolve_left hr.ne_one
      rw [← eq, mul_comm a] at he
      rwa [Nat.eq_of_mul_eq_mul_left hr.pos he]
  · intro hp
    rcases le_total r m with h | h
    · exact Or.inr ⟨r, m, hr, hp, h, rfl⟩
    · exact Or.inr ⟨m, r, hp, hr, h, mul_comm r m⟩

/-- Before sieving the cofactor, retain cleanness and exclude the prime tail. -/
def base (N r : ℕ) :=
  (Icc 2 ((N-2)/r)).filter fun m => N-r*m ∈ Exceptions.clean N ∧ ¬m.Prime

/-- The small-prime test acts on the cofactor alone. -/
def cofactors (N r : ℕ) :=
  (base N r).filter fun m => ∀ q ∈ small N ordinary, ¬q ∣ m

private theorem avoids_small (hi : i < 20) (hr : r ∈ band N i) :
    ∀ q ∈ small N ordinary, ¬q ∣ r := by
  intro q hq hd
  have he := ((Nat.dvd_prime (band_prime hr)).mp hd).resolve_left
    (is_prime N ordinary q hq).ne_one
  subst q
  have hl := (V18.le_level_iff (by decide : 1 ≤ 15) (by decide)).mp
    (band_level hi (mem_filter.mp hr).1).ge
  change (((1051 : ℚ) / 4000 : ℚ) : ℝ) ≤ _ at hl
  push_cast at hl
  exact (mem_filter.mp hq).2.1.not_ge (le_trans (by norm_num [ordinary]) hl)

/-- The cofactor conditions are exact, including the two endpoints of its range. -/
theorem mem_cofactors_iff (hi : i < 20) (hr : r ∈ band N i) :
    m ∈ cofactors N r ↔ N-r*m ∈ live N := by
  have hpr := band_prime hr
  constructor
  · intro h
    obtain ⟨hb, hs⟩ := mem_filter.mp h
    obtain ⟨hm, hc, hn⟩ := mem_filter.mp hb
    have hm2 := (mem_Icc.mp hm).1
    have hle : r*m ≤ N := by
      rw [mul_comm]
      exact ((Nat.le_div_iff_mul_le hpr.pos).mp (mem_Icc.mp hm).2).trans (Nat.sub_le _ _)
    have he := Nat.sub_sub_self hle
    have hgt : 1 < r*m := hm2.trans (Nat.le_mul_of_pos_left m hpr.pos)
    have hp := (mem_sdiff.mp hc).1
    have hpool : N-r*m ∈ pool N := by
      refine mem_filter.mpr ⟨hp, he.symm ▸ hgt, fun hd => (mem_sdiff.mp hc).2 ?_⟩
      exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2, hd, by omega⟩)
    refine mem_filter.mpr ⟨hc, (root_iff hpool ordinary).mpr ?_, ?_⟩
    · rw [he]
      intro q hq hd
      exact ((is_prime N ordinary q hq).dvd_mul.mp hd).elim
        (avoids_small hi hr q hq) (hs q hq)
    · rw [he, two_mul_iff hpr hm2]
      exact hn
  · intro h
    obtain ⟨hc, hs, ht⟩ := mem_filter.mp h
    obtain ⟨hp, hl, _, _, _⟩ := Exceptions.conditions hc hs
    have hp2 := hp.two_le
    have he := Nat.sub_sub_self (show r*m ≤ N by omega)
    have ha := (root_iff (live_pool h) ordinary).mp hs
    rw [he] at ht ha
    have hm : 2 ≤ m := by
      by_contra! hm
      interval_cases m
      · simp at hl
      · exact ht (Or.inl (by simpa using hpr))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm, ?_⟩, hc,
      mt (two_mul_iff hpr hm).mpr ht⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le hpr.pos, mul_comm]
      omega
    · exact fun q hq hd => ha q hq (dvd_trans hd (dvd_mul_left _ _))

/-- Replacing a live prime by its cofactor is a bijection onto the sifted set. -/
theorem image_fiber (hi : i < 20) (hr : r ∈ band N i) :
    (U20.fiber N r).image (fun p => (N-p)/r) = cofactors N r := by
  ext m
  rw [mem_cofactors_iff hi hr]
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    obtain ⟨hl, hd⟩ := mem_filter.mp hp
    have hlt := mem_range.mp (mem_filter.mp (mem_filter.mp (live_pool hl)).1).1
    rwa [Nat.mul_div_cancel' hd, Nat.sub_sub_self hlt.le]
  · intro h
    have hp := (mem_filter.mp (mem_filter.mp (live_pool h)).1).2
    have hpos := hp.pos
    have he := Nat.sub_sub_self (show r*m ≤ N by omega)
    exact mem_image.mpr ⟨N-r*m, mem_filter.mpr ⟨h, by rw [he]; exact dvd_mul_right _ _⟩,
      by rw [he, Nat.mul_div_cancel_left _ (band_prime hr).pos]⟩

/-- Transpose a signed weight in the live prime, its mark, and the complementary factor. -/
theorem marked_sum (N : ℕ) (hi : i < 20) (w : ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ live N, ∑ r ∈ U18.segment N (N-p) i, w p r ((N-p)/r)) =
      ∑ r ∈ band N i, ∑ m ∈ cofactors N r, w (N-r*m) r m := by
  calc
    _ = ∑ p ∈ live N, ∑ r ∈ band N i, if r ∣ N-p then w p r ((N-p)/r) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [segment_eq hp, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      rw [← sum_filter, ← image_fiber hi hr, sum_image (U20.complement_inj N r)]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hl, hd⟩ := mem_filter.mp hp
      have hlt := mem_range.mp (mem_filter.mp (mem_filter.mp (live_pool hl)).1).1
      rw [Nat.mul_div_cancel' hd, Nat.sub_sub_self hlt.le]

/-- In each slot the tariff multiplies the weighted count of marked cofactors. -/
theorem weighted_charge (N : ℕ) (hi : i < 20) (w : ℕ → ℝ) :
    (∑ p ∈ live N, w p * charge N i (N-p)) =
      (∑ r ∈ band N i, ∑ m ∈ cofactors N r, w (N-r*m)) * V19.tariff i := by
  rw [← marked_sum N hi (fun p _ _ => w p), sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_const, nsmul_eq_mul, U18.charge_eq, V19.tariff]
  ring

/-- Count incidences, so a live prime with several marks in a slot is counted repeatedly. -/
def count (N i : ℕ) : ℝ := ∑ r ∈ band N i, ((cofactors N r).card : ℝ)

theorem charge_eq_count (N : ℕ) (hi : i < 20) :
    (∑ p ∈ live N, charge N i (N-p)) = count N i * V19.tariff i := by
  simpa only [one_mul, sum_const, nsmul_eq_mul, mul_one, count] using
    weighted_charge N hi (fun _ => 1)

/-- The tariff grid is a subinterval of the late sieve range. -/
theorem band_late (hn : threshold ≤ N) (hi : i < 20) (hr : r ∈ band N i) :
    r ∈ Thin.latePrimes N := by
  have hp := band_prime hr
  refine F18.mem_late.mpr ⟨hp, ?_, (F18.low_iff (above hn) hp).mp ?_⟩
  · by_contra! h
    have hm : r ∈ small N ordinary := by
      rw [R55.small_eq hn]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h, hp⟩, (mem_filter.mp hr).2⟩
    exact avoids_small hi hr r hm (dvd_refl _)
  · rw [band_level hi (mem_filter.mp hr).1]
    decide

/-- The two forms are the rough tail and the shifted prime. -/
def tails (N r : ℕ) :=
  (Icc 1 ((N-2)/r)).filter fun m =>
    (N-r*m).Prime ∧ ∀ q ∈ primes (Cut.low N), ¬q ∣ m

theorem cofactors_subset (hn : threshold ≤ N) (hi : i < 20) (hr : r ∈ band N i) :
    cofactors N r ⊆ tails N r := by
  intro m hm
  have hl := (mem_cofactors_iff hi hr).mp hm
  obtain ⟨hp, hs⟩ := mem_filter.mp (R55.live_subset hn hl)
  obtain ⟨ha, hb⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1
  have he := Nat.sub_sub_self (show r*m ≤ N by
    rw [mul_comm]
    exact ((Nat.le_div_iff_mul_le (band_prime hr).pos).mp hb).trans (Nat.sub_le _ _))
  rw [he] at hs
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hb⟩, (mem_filter.mp (mem_filter.mp hp).1).2,
    fun q hq hd => hs q hq (dvd_trans hd (dvd_mul_left _ _))⟩

/-- Keep the saving from prime tails and all other failures of the live conditions. -/
def discarded (N i : ℕ) : ℝ :=
  ∑ r ∈ band N i, ((tails N r \ cofactors N r).card : ℝ)

theorem count_add_discarded (hn : threshold ≤ N) (hi : i < 20) :
    count N i + discarded N i = ∑ r ∈ band N i, ((tails N r).card : ℝ) := by
  rw [count, discarded, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [add_comm, ← Nat.cast_add, card_sdiff_add_card_eq_card (cofactors_subset hn hi hr)]

open Quadratic
variable {D : ℕ}

private theorem test_one (hr : r ∈ Thin.latePrimes N) (hm : m ∈ tails N r)
    (hu : m < N/r) (v : Plan (Cut.low N)) :
    test N r m v.family v.weight = 1 := by
  obtain ⟨hpr, hl, _⟩ := F18.mem_late.mp hr
  obtain ⟨_, hp, hs⟩ := mem_filter.mp hm
  have he := (Nat.le_div_iff_mul_le hpr.pos).mp (show m+1 ≤ N/r from hu)
  rw [mul_comm, Nat.mul_succ] at he
  rw [test, sum_eq_single_of_mem ∅ v.empty]
  · simp [hit, v.unit]
  intro u hmem hne
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hne
  have ha := v.allowed u hmem hq
  obtain ⟨hlt, hq'⟩ := mem_filter.mp ha
  have hlt' := mem_range.mp hlt
  refine ite_eq_right fun h => ?_
  rcases h q hq with hd | hd
  · exact hs q ha hd
  · exact (show q < N-r*m by omega).ne ((Nat.prime_dvd_prime_iff_eq hq' hp).mp hd.dvd')

/-- Only the last integer can give a shifted prime smaller than the slope. -/
theorem tails_le (he : Even N) (hd : 1 ≤ D) (hr : r ∈ Thin.latePrimes N) :
    ((tails N r).card : ℝ) ≤ ((N/r-1 : ℕ) : ℝ) / Selberg.G N (Cut.low N) D +
      (Selberg.norm N D (Cut.low N) ^ 2 + 1) := by
  let u := (tails N r).filter fun m => m < N/r
  let v := Selberg.plan he hd (Cut.low N)
  have sub : tails N r ⊆ u ∪ {N/r} := by
    intro m hm
    by_cases h : m < N/r
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, h⟩)
    have hl := (mem_Icc.mp (mem_filter.mp hm).1).2
    exact mem_union_right _ (mem_singleton.mpr
      (le_antisymm (hl.trans (Nat.div_le_div_right (Nat.sub_le _ _))) (not_lt.mp h)))
  have hc : (tails N r).card ≤ u.card + 1 :=
    (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_singleton]))
  have hu : (u.card : ℝ) ≤ ∑ m ∈ Ioc 0 (N/r-1), test N r m v.family v.weight ^ 2 := by
    calc
      _ = ∑ m ∈ u, test N r m v.family v.weight ^ 2 := by
        symm
        rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun m hm => by
          rw [test_one hr (mem_filter.mp hm).1 (mem_filter.mp hm).2, one_pow])]
        simp
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro m hm
        obtain ⟨ht, hl⟩ := mem_filter.mp hm
        exact mem_Ioc.mpr ⟨(mem_Icc.mp (mem_filter.mp ht).1).1, Nat.le_sub_one_of_lt hl⟩
  have hs : ∀ q ∈ primes (Cut.low N), ¬q ∣ r := by
    intro q hq hdv
    obtain ⟨hp, hl, _⟩ := F18.mem_late.mp hr
    exact ((mem_range.mp (mem_filter.mp hq).1).trans_le hl).ne
      ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp hq).2 hp).mp hdv)
  rw [← add_assoc]
  refine le_trans (by exact_mod_cast hc :
    ((tails N r).card : ℝ) ≤ (u.card : ℝ) + 1) (add_le_add ?_ le_rfl)
  exact hu.trans (sub_le_iff_le_add'.mp (le_of_abs_le
    (G18.test_Ioc_error r he hd (Cut.low N) 0 (N/r-1) hs)))

open Real

/-- Total error for any one band, including the last integer of each row. -/
theorem band_error (hn : threshold ≤ N) (he : Even N) (hi : i < 20) (hd : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (0.3527 : ℝ)) :
    ((band N i).card : ℝ) * (Selberg.norm N D (Cut.low N) ^ 2 + 1) ≤ H N / 10^150 := by
  have hl := Sector.at_tower hn
  have hL : 0 < log N := by linarith only [hl]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  have hpos := zero_lt_one.trans_le hN
  have hcard : ((band N i).card : ℝ) ≤ (N:ℝ) ^ (0.2945:ℝ) := by
    have sub : band N i ⊆ Ioc 0 (Thin.highStart N - 1) := fun r hr =>
      mem_Ioc.mpr ⟨(band_prime hr).pos, Nat.le_sub_one_of_lt
        (F18.mem_late.mp (band_late hn hi hr)).2.2⟩
    have hc : (band N i).card ≤ Thin.highStart N - 1 := by simpa using card_le_card sub
    have hz : 0 < Thin.highStart N := Nat.ceil_pos.mpr (rpow_pos_of_pos hpos _)
    exact (Nat.lt_ceil.mp (show (band N i).card < Thin.highStart N by omega)).le
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hnorm : Selberg.norm N D (Cut.low N) ≤ (N:ℝ)^(0.3527:ℝ) * (1 + log N) := by
    have hdN := hu.trans ((rpow_le_rpow_of_exponent_le hN
      (by norm_num : (0.3527:ℝ) ≤ 1)).trans_eq (rpow_one _))
    refine le_trans ?_ (mul_le_mul hu
      (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hD) hdN))
      (add_nonneg zero_le_one (log_nonneg hD)) (by positivity))
    refine le_trans ?_ (Y09.aggregate (D := D) (T := Y15.family (Cut.low N) D)
      (fun _ hs _ h => Y15.all_prime hs h) (fun _ hs => (Y15.mem_family.mp hs).2))
    exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (Selberg.weight_le he hs)
  have h1 := one_le_mul_of_one_le_of_one_le (hD.trans hu) (le_add_of_nonneg_right hL.le)
  refine le_trans (mul_le_mul hcard
    (add_le_add (pow_le_pow_left₀ (by unfold Selberg.norm; positivity) hnorm 2)
      (one_le_pow₀ h1 (n := 2))) (by positivity) (by positivity)) ?_
  rw [← two_mul]
  refine le_trans ?_ (Sector.tiny_bound hn)
  unfold Sector.tiny
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_rpow hpos,
    log_mul (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity), log_rpow hpos, log_div hpos.ne' (by positivity),
    log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hl, Sector.log_cut hl, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- The reciprocal mark mass times a common two-form Selberg density. -/
def estimate (N i D : ℕ) : ℝ :=
  (N : ℝ) / Selberg.G N (Cut.low N) D * (∑ r ∈ band N i, 1 / (r : ℝ)) +
    H N / 10^150 - discarded N i

theorem count_le (hn : threshold ≤ N) (he : Even N) (hi : i < 20) (hd : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (0.3527 : ℝ)) :
    count N i ≤ estimate N i D := by
  rw [estimate, le_sub_iff_add_le, count_add_discarded hn hi]
  refine (sum_le_sum (fun r hr => tails_le he hd (band_late hn hi hr))).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
  refine add_le_add (sum_le_sum fun r hr => ?_) (band_error hn he hi hd hu)
  have hp : (0:ℝ) < r := by exact_mod_cast (band_prime hr).pos
  rw [mul_one_div, div_right_comm]
  apply div_le_div_of_nonneg_right _ (Selberg.G_pos he hd _).le
  rw [le_div_iff₀ hp]
  exact_mod_cast (Nat.mul_le_mul_right r (Nat.sub_le (N/r) 1)).trans (Nat.div_mul_le_self N r)

theorem charge_le (hn : threshold ≤ N) (he : Even N) (hi : i < 19) (hd : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (0.3527 : ℝ)) :
    (∑ p ∈ live N, charge N i (N-p)) ≤ estimate N i D * V19.tariff i := by
  rw [charge_eq_count N (by omega : i < 20)]
  exact mul_le_mul_of_nonneg_right (count_le hn he (by omega) hd hu)
    (by unfold V19.tariff; positivity)

/-- The discarded part can be tested without reference to the live set. -/
theorem discarded_eq (hn : threshold ≤ N) (i : ℕ) :
    discarded N i = ∑ r ∈ band N i, (((tails N r).filter fun m =>
      m = 1 ∨ m.Prime ∨ N-r*m ∉ Exceptions.clean N).card : ℝ) := by
  refine sum_congr rfl fun r _ => ?_
  suffices h : tails N r \ cofactors N r = (tails N r).filter (fun m =>
      m = 1 ∨ m.Prime ∨ N-r*m ∉ Exceptions.clean N) by rw [h]
  ext m
  rw [mem_sdiff, mem_filter]
  refine and_congr_right fun hm => ?_
  obtain ⟨h, _, hs⟩ := mem_filter.mp hm
  obtain ⟨ha, hb⟩ := mem_Icc.mp h
  have hh : ∀ q ∈ small N ordinary, ¬q ∣ m := by
    rw [R55.small_eq hn]
    exact fun q hq => hs q (mem_filter.mp hq).1
  rw [cofactors, mem_filter, and_iff_left hh, base, mem_filter, mem_Icc, and_iff_left hb]
  have ht : 2 ≤ m ↔ m ≠ 1 := by omega
  rw [ht]
  constructor
  · intro h
    by_cases h1 : m = 1
    · exact Or.inl h1
    by_cases hp : m.Prime
    · exact Or.inr (Or.inl hp)
    exact Or.inr (Or.inr (fun hc => h ⟨h1, hc, hp⟩))
  · rintro (h1 | hp | hc) ⟨h2, hl, hnpr⟩
    · exact h2 h1
    · exact hnpr hp
    · exact hc hl

theorem discarded_nonneg (N i : ℕ) : 0 ≤ discarded N i := by
  unfold discarded
  positivity

theorem tariff_pos (hi : i < 19) : 0 < V19.tariff i := by
  have h : ∀ j : Fin 19, 0 < penalties.getD j.val 0 := by decide +kernel
  exact div_pos (by exact_mod_cast h ⟨i, hi⟩) (by norm_num)

/-- Divide the allowance by the actual tariff of this slot. -/
def allowance (N i : ℕ) (e : ℝ) : ℝ :=
  ((markerPrices.getD i 0 : ℝ) / markerScale + (16/25*e) / V19.tariff i) * H N

theorem charge_iff (N : ℕ) (hi : i < 19) (e : ℝ) :
    (∑ p ∈ live N, charge N i (N-p)) ≤ (Angle.a i + 16/25*e) * H N ↔
      count N i ≤ allowance N i e := by
  have ht := tariff_pos hi
  have hzip : ∀ j : Fin 19, (penalties.zipWith (· * ·) markerPrices).getD j.val 0 =
      penalties.getD j.val 0 * markerPrices.getD j.val 0 := by decide +kernel
  have ha : Angle.a i = (markerPrices.getD i 0 : ℝ) / markerScale * V19.tariff i := by
    rw [Angle.a, hzip ⟨i, hi⟩, Nat.cast_mul, V19.tariff, div_mul_div_comm,
      mul_comm (penalties.getD i 0 : ℝ)]
  have h : (Angle.a i + 16/25*e) * H N = allowance N i e * V19.tariff i := by
    rw [allowance, mul_right_comm _ (H N), add_mul _ _ (V19.tariff i),
      div_mul_cancel₀ _ ht.ne', ha]
  rw [charge_eq_count N (by omega : i < 20), h]
  exact ⟨fun hh => le_of_mul_le_mul_right hh ht, fun hh => mul_le_mul_of_nonneg_right hh ht.le⟩

/-- The first clause is unchanged. The second is an unweighted cofactor budget. -/
theorem groups_iff (N : ℕ) (e : ℝ) :
    Joint.Groups N e ↔
      (∀ j : ℕ, 3 ≤ j → j < 12 → reduced N (charge N) j ≤ (Angle.p j + 16/25*e) * H N) ∧
      (∀ i : ℕ, i < 19 → count N i ≤ allowance N i e) := by
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun hi => charge_iff N hi e

/-- One common radius suffices for the nineteen nonzero marker slots. -/
theorem groups_of_estimate (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hu : (D : ℝ) ≤ (N : ℝ) ^ (0.3527 : ℝ)) {e : ℝ}
    (hr : ∀ j : ℕ, 3 ≤ j → j < 12 → reduced N (charge N) j ≤ (Angle.p j + 16/25*e) * H N)
    (hb : ∀ i : ℕ, i < 19 → estimate N i D ≤ allowance N i e) :
    Joint.Groups N e :=
  (groups_iff N e).mpr ⟨hr, fun i hi =>
    (count_le hn he (by omega : i < 20) hd hu).trans (hb i hi)⟩

/-- A fixed choice valid simultaneously on all nineteen slots, even without the saving. -/
theorem charge_le_uniform (hn : threshold ≤ N) (he : Even N) :
    ∀ i : ℕ, i < 19 → (∑ p ∈ live N, charge N i (N-p)) ≤
      ((N : ℝ) / Selberg.G N (Cut.low N) ⌊(N : ℝ) ^ (0.3527 : ℝ)⌋₊ *
        (∑ r ∈ band N i, 1 / (r : ℝ)) + H N / 10^150) * V19.tariff i := by
  intro i hi
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  have hx := one_le_rpow hN (show (0:ℝ) ≤ 0.3527 by norm_num)
  refine (charge_le hn he hi (Nat.floor_pos.mpr hx) (Nat.floor_le (zero_le_one.trans hx))).trans ?_
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (discarded_nonneg N i)) (tariff_pos hi).le

end Article169.J10a
