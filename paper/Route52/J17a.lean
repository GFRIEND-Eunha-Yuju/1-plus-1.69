import External51
import Route52.Barrier52

/-! The old signed main term cannot pay its marked switching majorant.
Only the first short interval of late primes can enlarge the old common
radius. Its actual debit loss is bounded by a thin tail of the Selberg mass. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000
open scoped Classical
namespace Article169.J17a
open Finset Real Separated Reserve51 Tables V20

variable {N q d : ℕ}

/-- Eligible primes for which the old adaptive test loses part of the common debit. -/
def missed (N : ℕ) := (G19.late N).filter fun q => radius N < adaptive N q

def bill (N q : ℕ) : ℝ := debit (level N q) * Z13.a q

/-- Total positive loss, before allowing for gains at larger prime labels. -/
def delta (N : ℕ) : ℝ :=
  ∑ q ∈ missed N, bill N q * (unitMass N (radius N) - unitMass N (adaptive N q))

private theorem npos (hn : threshold ≤ N) : 0 < (N : ℝ) := by
  exact_mod_cast zero_lt_one.trans (show 1 < N from above hn)

private theorem low_log (hn : threshold ≤ N) :
    (100 / 1149 : ℝ) * log N ≤ log (Cut.low N) :=
  (R51.log_z hn (b := Sift.ordinary) (by norm_num [Sift.ordinary])).1

private theorem bill_nonneg (hq : q ∈ G19.late N) : 0 ≤ bill N q :=
  mul_nonneg (debit_bounds _).1 (div_nonneg zero_le_one (sub_nonneg.mpr
    (by exact_mod_cast (F18.mem_late.mp (mem_filter.mp hq).1).1.one_le)))

theorem adaptive_le_testD (hn : threshold ≤ N) (q : ℕ) :
    adaptive N q ≤ Wider51.testD N q := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.floor_mono
    (rpow_le_rpow_of_exponent_le hN (by norm_num : (0.499 : ℝ) ≤ 0.4999))))

theorem adaptive_le_radius (hn : threshold ≤ N) (hq : Cut.z N 0.089 ≤ q) :
    adaptive N q ≤ radius N := by
  have hN := npos hn
  have hlo : (N : ℝ) ^ (0.089 : ℝ) ≤ q := (Nat.le_ceil _).trans (Nat.cast_le.mpr hq)
  have hu : (q : ℝ) * (adaptive N q : ℝ)^2 ≤ (N : ℝ) ^ (0.499 : ℝ) := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast I05.adaptive_level N q
  apply Nat.le_floor
  refine le_of_sq_le_sq ?_ (by positivity)
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hN (0.089 : ℝ))
  refine (mul_le_mul_of_nonneg_right hlo (sq_nonneg _)).trans (hu.trans_eq ?_)
  rw [sq, ← rpow_add hN, ← rpow_add hN]
  norm_num

/-- The endpoint 0.089 comes from the exact difference 0.499 - 2 * 0.205. -/
theorem missed_subset (hn : threshold ≤ N) :
    missed N ⊆ primes (Cut.z N 0.089) \ primes (Cut.low N) := by
  intro q h
  obtain ⟨hq, hlt⟩ := mem_filter.mp h
  have hlate := (mem_filter.mp hq).1
  have hq' : q < Cut.z N 0.089 := lt_of_not_ge fun he => hlt.not_ge (adaptive_le_radius hn he)
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hq', (F18.mem_late.mp hlate).1⟩,
    (mem_sdiff.mp hlate).2⟩

theorem missed_mass (hn : threshold ≤ N) : (∑ q ∈ missed N, Z13.a q) < 0.02236 := by
  refine lt_of_le_of_lt ?_ (G10.prefix_lt hn (b := 0.089) (by norm_num [Sift.ordinary]) ?_)
  · refine sum_le_sum_of_subset_of_nonneg (missed_subset hn) fun p hp _ => ?_
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by
      exact_mod_cast (mem_filter.mp (mem_sdiff.mp hp).1).2.one_le))
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
      (sum_le_exp_of_nonneg (by norm_num) 4) (by norm_num))
    norm_num [sum_range_succ, Nat.factorial]

theorem missed_bills (hn : threshold ≤ N) : (∑ q ∈ missed N, bill N q) < 0.33161 := by
  have h : (∑ q ∈ missed N, bill N q) ≤ 14.8301887 * ∑ q ∈ missed N, Z13.a q := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (debit_bounds _).2 ?_
    have hp := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  linarith only [h, missed_mass hn]

private theorem log_radius_lower (hn : threshold ≤ N) :
    0.205 * log N - 1 ≤ log (radius N) := by
  have hN := npos hn
  have hr : (1 : ℝ) ≤ radius N := by exact_mod_cast I05.radius_pos hn
  have hf : (N : ℝ) ^ (0.205 : ℝ) < (radius N : ℝ) + 1 := Nat.lt_floor_add_one _
  have h := log_lt_log (rpow_pos_of_pos hN _) (hf.trans_le
    (show (radius N : ℝ) + 1 ≤ 2 * radius N by linarith only [hr]))
  rw [log_rpow hN, log_mul (by norm_num) (zero_lt_one.trans_le hr).ne'] at h
  linarith only [h, log_two_lt_d9]

/-- Width of the extra support, in units of the logarithm of the early cutoff. -/
theorem width (hn : threshold ≤ N) (hq : q ∈ Thin.latePrimes N) :
    log (adaptive N q) - log (radius N) ≤ 0.01132 * log (Cut.low N) := by
  obtain ⟨hp,hlo,_⟩ := F18.mem_late.mp hq
  have hN := npos hn
  have hp' : (0 : ℝ) < q := by exact_mod_cast hp.pos
  have hz : (0 : ℝ) < Cut.low N := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3)
      (R51.three_le_z hn (b:=Sift.ordinary) (by norm_num [Sift.ordinary]))
  have hd : (0 : ℝ) < adaptive N q := by
    exact_mod_cast (show 0 < adaptive N q from I05.adaptive_pos hn hq)
  have hu : (q : ℝ) * (adaptive N q : ℝ)^2 ≤ (N : ℝ) ^ (0.499 : ℝ) := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast I05.adaptive_level N q
  have h := log_le_log (by positivity) hu
  rw [log_mul hp'.ne' (by positivity), log_pow, Nat.cast_ofNat, log_rpow hN] at h
  linarith only [h, log_le_log hz (Nat.cast_le.mpr hlo), low_log hn,
    log_radius_lower hn, Sector.at_tower hn]

private theorem g_nonneg {s : Finset ℕ} (hs : s ∈ G19.support N d) :
    0 ≤ Y05.g Z13.a s := by
  refine prod_nonneg fun p hp => ?_
  have hprime := Y15.all_prime (mem_filter.mp hs).1 hp
  have htwo : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  have hden : (1 : ℝ) ≤ p - 1 := by linarith only [htwo]
  have hpos := zero_lt_one.trans_le hden
  exact div_nonneg (div_nonneg zero_le_one hpos.le)
    (sub_nonneg.mpr ((div_le_one hpos).mpr hden))

/-- Removing the thin top shell costs less than 0.137 percent of the denominator. -/
theorem mass_comparison (hn : threshold ≤ N) (he : Even N) (hr : radius N ≤ d)
    (hw : log d - log (radius N) ≤ 0.01132 * log (Cut.low N)) :
    0.998633 * Z13.G (G19.support N d) ≤ Z13.G (G19.support N (radius N)) := by
  have hl : 10^10 ≤ log (Cut.low N) := by
    linarith only [low_log hn, Sector.at_tower hn]
  have hd := (I05.radius_pos hn).trans hr
  have hrp : (0 : ℝ) < radius N := by
    exact_mod_cast (show 0 < radius N from I05.radius_pos hn)
  have hrd := log_le_log hrp (Nat.cast_le.mpr hr)
  have ht := I11.tail_bound he hd (by linarith only [hl])
    ((I11.radius_scale hn).2.trans hrd) (x := 0.01132) (by norm_num) (by norm_num)
  have hs : G19.support N d \ G19.support N (radius N) ⊆
      (G19.support N d).filter (fun s =>
        log d - log (Sift.modulus s) < 0.01132 * log (Cut.low N)) := by
    intro s h
    obtain ⟨hsd,hsr⟩ := mem_sdiff.mp h
    have hlt : radius N < Sift.modulus s := by
      apply lt_of_not_ge
      exact fun hle => hsr (mem_filter.mpr ⟨Y15.mem_family.mpr
        ⟨Y15.allowed (mem_filter.mp hsd).1, hle⟩, (mem_filter.mp hsd).2⟩)
    have hlog := log_lt_log hrp (Nat.cast_lt.mpr hlt)
    exact mem_filter.mpr ⟨hsd, by linarith only [hw,hlog]⟩
  have hsum : Z13.G (G19.support N d) - Z13.G (G19.support N (radius N)) ≤
      (0.119 * 0.01132 + 0.15 * 0.01132^2 + 15 / log (Cut.low N)) *
      Z13.G (G19.support N d) := by
    unfold Z13.G Z13.mass
    rw [← sum_sdiff_eq_sub (L16.support_mono N hr)]
    exact (sum_le_sum_of_subset_of_nonneg hs fun s h _ => g_nonneg (mem_filter.mp h).1).trans ht
  have hb : 15 / log (Cut.low N) ≤ 0.00000001 :=
    (div_le_iff₀ (by linarith only [hl])).mpr (by linarith only [hl])
  have hg := (I11.mass_positive he hd).le
  linarith only [hsum, hg, mul_le_mul_of_nonneg_right hb hg]

theorem missed_unit (hn : threshold ≤ N) (he : Even N) (hq : q ∈ missed N) :
    0.998633 * unitMass N (radius N) ≤ unitMass N (adaptive N q) := by
  obtain ⟨h,hr⟩ := mem_filter.mp hq
  have hl := (mem_filter.mp h).1
  have hmass := mass_comparison hn he hr.le (width hn hl)
  unfold unitMass
  rw [← mul_div_assoc, div_le_div_iff₀ (I11.mass_positive he (I05.radius_pos hn))
    (I11.mass_positive he (I05.adaptive_pos hn hl))]
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)

theorem delta_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ delta N := by
  refine sum_nonneg fun q hq => ?_
  obtain ⟨h,hr⟩ := mem_filter.mp hq
  exact mul_nonneg (bill_nonneg h) (sub_nonneg.mpr
    (L16.unitMass_anti he (I05.radius_pos hn) hr.le))

/-- The missed interval costs at most 0.000454 common mass units. -/
theorem delta_le (hn : threshold ≤ N) (he : Even N) :
    delta N ≤ 0.000454 * unitMass N (radius N) := by
  calc
    _ ≤ ∑ q ∈ missed N, bill N q * (0.001367 * unitMass N (radius N)) := by
      refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_
        (bill_nonneg (mem_filter.mp hq).1)
      linarith only [missed_unit hn he hq]
    _ ≤ _ := by
      rw [← sum_mul]
      have hp := mass_pos hn he
      linarith only [hp, mul_lt_mul_of_pos_right (missed_bills hn) hp]

/-- Retain all gains from primes outside the short interval as a one-sided estimate. -/
theorem debit_sum_le (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, bill N q) * unitMass N (radius N) -
      (∑ q ∈ G19.late N, bill N q * unitMass N (adaptive N q)) ≤ delta N := by
  rw [sum_mul, ← sum_sub_distrib, delta, missed, sum_filter]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_sub]
  split
  · exact le_rfl
  · rename_i h
    exact mul_nonpos_of_nonneg_of_nonpos (bill_nonneg hq) (sub_nonpos.mpr
      (L16.unitMass_anti he (I05.adaptive_pos hn (mem_filter.mp hq).1) (le_of_not_gt h)))

/-- A tariff refund priced at the original adaptive denominator. -/
def gap (N : ℕ) : ℝ :=
  ∑ q ∈ G19.late N, (Band.tariff N q - debit (level N q)) * Z13.a q *
    unitMass N (adaptive N q)

theorem main_add_gap (N : ℕ) :
    Diagonal51.mainTerm N + gap N =
      18 * unitMass N (radius N) * (1 - deficit N (radius N)) -
        ∑ q ∈ G19.late N, bill N q * unitMass N (adaptive N q) := by
  unfold Diagonal51.mainTerm gap bill unitMass
  simp only [sub_mul, sum_sub_distrib]
  simp only [← mul_div_assoc]
  abel

theorem coefficient_lt (hn : threshold ≤ N) :
    18 - (∑ q ∈ G19.late N, bill N q) + 0.000454 < 4.996 := by
  have h : 18 - (∑ q ∈ G19.late N, bill N q) <
      G19.coefficient N (Band.tariff N) + 0.9262627895554 :=
    Pay52.debit_coefficient_lt hn
  linarith only [h, L12.coefficient_upper hn]

/-- Finite old-level obstruction before the distribution error and switching. -/
theorem main_add_gap_le (hn : threshold ≤ N) (he : Even N) :
    Diagonal51.mainTerm N + gap N ≤
      (4.996 - 18 * deficit N (radius N)) * unitMass N (radius N) := by
  rw [main_add_gap]
  linarith only [debit_sum_le hn he, delta_le hn he,
    mul_lt_mul_of_pos_right (coefficient_lt hn) (mass_pos hn he)]

open Filter

/-- The wider distribution estimate also bounds the refund at the old radii. -/
theorem rebate_upper : ∀ᶠ N : ℕ in atTop, Even N →
    Diagonal51.rebate N ≤ gap N + (1/10^140 + 1/10^150) * H N := by
  filter_upwards [Rebate52.rebate_upper, eventually_ge_atTop threshold] with N hr hn he
  refine (hr he).trans (add_le_add ?_ le_rfl)
  refine sum_le_sum fun q hq => ?_
  have hl := (mem_filter.mp hq).1
  obtain ⟨hp,hlo,_⟩ := F18.mem_late.mp hl
  rw [Band.tariff, ite_eq_right hlo.not_gt]
  refine mul_le_mul_of_nonneg_left
    (L16.unitMass_anti he (I05.adaptive_pos hn hl) (adaptive_le_testD hn q)) ?_
  exact mul_nonneg (sub_nonneg.mpr (le_max_right _ _))
    (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le)))

theorem main_add_rebate_le : ∀ᶠ N : ℕ in atTop, Even N →
    Diagonal51.mainTerm N + Diagonal51.rebate N ≤
      (4.996 - 18 * deficit N (radius N)) * unitMass N (radius N) +
        (1/10^140 + 1/10^150) * H N := by
  filter_upwards [rebate_upper, eventually_ge_atTop threshold] with N hr hn he
  linarith only [hr he, main_add_gap_le hn he]

private theorem cut_le (hn : threshold ≤ N) : Cut.low N - 1 ≤ radius N := by
  have hz : 3 ≤ Cut.low N := R51.three_le_z hn (by norm_num [Sift.ordinary])
  have hz' : (1 : ℝ) ≤ Cut.low N := by exact_mod_cast (show 1 ≤ Cut.low N by omega)
  have hd : (0 : ℝ) < radius N := by
    exact_mod_cast (show 0 < radius N from I05.radius_pos hn)
  have h : log (Cut.low N) ≤ log (radius N) := by
    linarith only [log_nonneg hz', (I11.radius_scale hn).2]
  have he : Cut.low N ≤ radius N := by
    exact_mod_cast (log_le_log_iff (zero_lt_one.trans_le hz') hd).mp h
  exact (Nat.sub_le _ _).trans he

/-- The full dependence on the odd prime factors of N enters through CN / C2. -/
theorem unit_bound (hn : threshold ≤ N) (he : Even N) :
    unitMass N (radius N) ≤ 22.98 * (CN N / C2) * ((N : ℝ) / log N) := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < C2 := by linarith only [P13.c2]
  have hg := I11.mass_positive he (I05.radius_pos hn)
  have hm : C2 * log N ≤ 22.98 * CN N * Z13.G (G19.support N (radius N)) := by
    linarith only [L08.G_lower he (cut_le hn), mul_le_mul_of_nonneg_left (low_log hn) hc.le]
  have hx : Weighted.x N ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 2)
  refine (div_le_div_of_nonneg_right hx hg.le).trans ?_
  have hN := npos hn
  field_simp
  linarith only [hm]

/-- Uniform estimate for the old main term and the full rebate. -/
theorem paid : ∀ᶠ N : ℕ in atTop, Even N →
    Diagonal51.mainTerm N + Diagonal51.rebate N ≤
      114.80808 * (CN N / C2) * ((N : ℝ) / log N) + Assembly51.tolerance N := by
  filter_upwards [main_add_rebate_le, eventually_ge_atTop threshold] with N h hn he
  refine (h he).trans (add_le_add ?_ (Barrier52.allowance hn))
  have hp := mass_pos hn he
  linarith only [unit_bound hn he, mul_nonneg (I11.deficit_nonneg he (radius N)) hp.le]

/-- The marked price alone forces a loss for any family of row radii
whose logarithmic scale has the stated upper bound on the segment. -/
theorem price_log_lower (hn : threshold ≤ N) (he : Even N) (d : ℕ → ℕ → ℕ)
    (hd : ∀ r q, 1 ≤ d r q) {a c m : ℝ} (ha : a ≤ 1) (hc : 0 < c)
    (hu : ∀ r ∈ Thin.latePrimes N, ∀ q ∈ RowsFloor52.segment N r,
      (d r q : ℝ) ≤ (N : ℝ) ^ a)
    (hpoly : 12.798 * (8/225) * a^2 + 1/10^8 ≤ c)
    (hm : m * c ≤ 2.7368 * 0.99999) :
    m * ((N : ℝ) / log N) ≤ log N * Radii52.price N d := by
  have h := Radii52.price_mul_lower hn he d hd hc.le fun r hr q hq =>
    Radii52.denominator hn he ha (hu r hr q hq) (hd r q) hpoly r
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  rw [← mul_div_assoc, div_le_iff₀ hl]
  apply le_of_mul_le_mul_right _ hc
  linarith only [h, mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg N : (0:ℝ) ≤ _)]

/-- Use the unrounded polynomial coefficient at the original marked radius. -/
theorem charge (hn : threshold ≤ N) (he : Even N) :
    278.32616 * ((N : ℝ) / log N) ≤ log N * Assembly51.switched N := by
  let d := ⌊(N : ℝ) ^ (0.147 : ℝ)⌋₊
  have hp : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hd : 1 ≤ d := Nat.floor_pos.mpr (one_le_rpow hp (by norm_num))
  have hu : (d : ℝ) ≤ (N : ℝ) ^ (0.147 : ℝ) := Nat.floor_le (by positivity)
  have h : 278.32616 * ((N : ℝ) / log N) ≤ log N * Assembly51.triple1 N :=
    price_log_lower hn he (fun _ _ => d) (fun _ _ => hd) (c := 0.00983296936)
      (by norm_num) (by norm_num) (fun _ _ _ _ => hu) (by norm_num) (by norm_num)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (log_nonneg hp))
  unfold Assembly51.switched
  linarith only [Barrier52.unmarked_nonneg hn he, Barrier52.quad_nonneg hn he]

/-- A quantitative necessary condition on the singular series for the old margin. -/
theorem net_upper : ∀ᶠ N : ℕ in atTop, Even N →
    Assembly51.net N + (278.32616 - 114.80808 * (CN N / C2)) * ((N : ℝ) / log N) ≤
      Assembly51.tolerance N := by
  filter_upwards [paid, eventually_ge_atTop threshold] with N h hn he
  unfold Assembly51.net
  linarith only [h he, charge hn he]

theorem necessary : ∀ᶠ N : ℕ in atTop, Even N →
    Assembly51.tolerance N ≤ Assembly51.net N → 2.424 * C2 < CN N := by
  filter_upwards [net_upper, eventually_ge_atTop threshold] with N h hn he hnet
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hp := div_pos (npos hn) hl
  have hc : 0 < C2 := by linarith only [P13.c2]
  by_contra! hb
  have hc' := (div_le_iff₀ hc).mpr hb
  have hd : 0 < 278.32616 - 114.80808 * (CN N / C2) := by linarith only [hc']
  linarith only [h he,hnet,mul_pos hd hp]

private theorem cn_two_pow (k : ℕ) : CN (2^k) = C2 := by
  by_cases hk : k = 0
  · simp [hk, CN]
  rw [CN, Nat.primeFactors_pow 2 hk, Nat.prime_two.primeFactors]
  rw [show ({2} : Finset ℕ).filter (fun p => 2 < p) = ∅ by decide, prod_empty, mul_one]

/-- On powers of two the complete old margin misses by 163.51808 N / log N
even before a positive target is imposed. -/
theorem deficit_two_pow : ∀ᶠ k : ℕ in atTop,
    Assembly51.net (2^k) + 163.51808 * ((↑(2^k:ℕ):ℝ) / log (2^k:ℕ)) ≤
      Assembly51.tolerance (2^k) := by
  filter_upwards [Barrier52.grows.eventually net_upper, eventually_ge_atTop 1] with k h hk
  have hc : 0 < C2 := by linarith only [P13.c2]
  have hb := h (Barrier52.even_power hk)
  rw [cn_two_pow, div_self hc.ne'] at hb
  linarith only [hb]

theorem negative : ∀ᶠ k : ℕ in atTop,
    Assembly51.net (2^k) < Assembly51.tolerance (2^k) := by
  filter_upwards [deficit_two_pow, Barrier52.grows.eventually (eventually_ge_atTop threshold)]
    with k h hn
  have hl : 0 < log (2^k : ℕ) := by linarith only [K15.huge hn]
  linarith only [h, div_pos (npos hn) hl]

/-- This rules out the old sufficient margin, without asserting an upper bound
on the number of representations or on the pooled score. -/
theorem not_margin : ¬ External51.Margin := by
  intro h
  obtain ⟨k,hk,hn,hbad,hgood⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((Barrier52.grows.eventually (eventually_ge_atTop threshold)).and
      (negative.and (Barrier52.grows.eventually h)))).exists
  have hl : 0 < log (2^k : ℕ) := by linarith only [K15.huge hn]
  have hp := mul_pos hl (mul_pos target51_pos (P13.hpos (above hn)))
  linarith only [hbad,hgood (Barrier52.even_power hk),hp]

/-! A finite version uses only the original distribution slice.
It also accounts for the signed progression error in the old criterion. -/

/-- Regrouping the tariff refund does not require a larger modulus cap. -/
theorem gap_error (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    |lateForm N (adaptive N) (L09.gapWeights N (adaptive N)) (Weighted.logAP N) -
      gap N| ≤ (1/10^140 + 1/10^150) * H N := by
  let v := L09.gapWeights N (adaptive N)
  have hgap : lateForm N (adaptive N) v (density N) = gap N := by
    rw [L09.gap_density he (fun _ hq => I05.adaptive_pos hn (mem_filter.mp hq).1)]
    refine sum_congr rfl fun q hq => ?_
    have h := (F18.mem_late.mp (mem_filter.mp hq).1).2.1
    rw [Band.tariff, ite_eq_right h.not_gt, mul_div_assoc]
    rfl
  have hd : ∀ q ∈ Thin.latePrimes N, q * adaptive N q ^ 2 ≤ limit N :=
    fun q _ => I05.adaptive_level N q
  have hc : ∀ b ∈ Icc 1 (limit N), |lateC N (adaptive N) v b| ≤ 54 * Weighted.tau b ^ 3 := by
    intro b h
    have hu := I04.lateC_le (N := N) (d := adaptive N) (v := v) (b := b) (mem_Icc.mp h).1
      (fun q _ s _ => L09.gapWeights_le he _ q s)
    exact hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (by unfold Weighted.tau; positivity))
  change |lateForm N (adaptive N) v (Weighted.logAP N) - gap N| ≤ _
  rw [← hgap, I07.lateForm_eq hd, I07.lateForm_eq hd, ← sum_sub_distrib]
  simp only [← mul_sub]
  have h₁ := abs_le.mp (I18.signed_transfer hn hc)
  have h₂ := abs_le.mp (I19.of_bv hn hc hb)
  exact abs_le.mpr ⟨by linarith only [h₁.2,h₂.1], by linarith only [h₁.1,h₂.2]⟩

/-- Keep the high-sector debit on the left, even when bounding the refund. -/
theorem rebate_of_bv (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    Diagonal51.rebate N + 18 * (∑ p ∈ Cut.dead N, log p) ≤
      gap N + (1/10^140 + 1/10^150) * H N := by
  rw [Diagonal51.rebate, sub_add_cancel]
  refine (L09.gap_sum_of_levels (d := adaptive N) hn he
    (fun _ hq => I05.adaptive_pos hn hq)).trans ?_
  rw [add_comm]
  exact sub_le_iff_le_add.mp (abs_le.mp (gap_error hn he hb)).2

/-- Both the unsigned and signed expressions obey this bound on the old slice. -/
theorem net_of_bv (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    Assembly51.net N + |Diagonal51.error N| + 18 * (∑ p ∈ Cut.dead N, log p) +
        (278.32616 - 114.80808 * (CN N / C2)) * ((N : ℝ) / log N) ≤
      Assembly51.tolerance N - H N / 10^140 := by
  have hl : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hh := P13.hpos (above hn)
  have hp := mass_pos hn he
  have hcost : (1/10^140 + 1/10^150) * H N + 2 * H N / 10^140 ≤
      Assembly51.tolerance N := by
    unfold Assembly51.tolerance
    linarith only [hh, mul_le_mul_of_nonneg_right hl hh.le]
  unfold Assembly51.net
  linarith only [main_add_gap_le hn he, rebate_of_bv hn he hb, unit_bound hn he,
    mul_nonneg (I11.deficit_nonneg he (radius N)) hp.le,
    Distribution51.signed_error hn he hb, charge hn he, hcost]

private theorem high_nonneg (N : ℕ) : 0 ≤ ∑ p ∈ Cut.dead N, log p := by
  refine sum_nonneg fun p hp => ?_
  have hpool := (mem_filter.mp hp).1
  exact log_nonneg (by exact_mod_cast (mem_filter.mp (mem_filter.mp hpool).1).2.one_le)

/-- Even adding the true signed error cannot restore the old sufficient inequality. -/
theorem signed_obstruction (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N)
    (hc : CN N ≤ 2.424 * C2) :
    Assembly51.net N + Diagonal51.error N + 0.03137 * ((N : ℝ) / log N) <
      Assembly51.tolerance N - H N / 10^140 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have h2 : 0 < C2 := by linarith only [P13.c2]
  have hm : 0.03137 < 278.32616 - 114.80808 * (CN N / C2) := by
    linarith only [(div_le_iff₀ h2).mpr hc]
  linarith only [net_of_bv hn he hb, high_nonneg N, le_abs_self (Diagonal51.error N),
    mul_lt_mul_of_pos_right hm (div_pos (npos hn) hl)]

/-- At the tower threshold the original distribution and margin hypotheses
are already incompatible, without using any ineffective threshold. -/
theorem threshold_incompatible : ¬ (I19.BVSlice threshold ∧
    log threshold * (target51 * H threshold) + Assembly51.tolerance threshold ≤
      Assembly51.net threshold) := by
  rintro ⟨hb,hm⟩
  have hc : 0 < C2 := by linarith only [P13.c2]
  have hl : 0 < log threshold := by linarith only [tower_facts.2.2.1]
  have hp := P13.hpos (above (le_refl threshold))
  have hu := net_of_bv le_rfl tower_facts.1 hb
  rw [tower_facts.2.2.2, mul_div_cancel_left₀ _ hc.ne'] at hu
  linarith only [hu, hm, hp, div_pos (npos (le_refl threshold)) hl,
    high_nonneg threshold, abs_nonneg (Diagonal51.error threshold),
    mul_pos hl (mul_pos target51_pos hp)]

/-- The signed sufficient bound fails on the very same cofinal family. -/
theorem signed_two_pow : ∀ᶠ k : ℕ in atTop,
    Assembly51.net (2^k) + Diagonal51.error (2^k) <
      Assembly51.tolerance (2^k) - H (2^k) / 10^140 := by
  filter_upwards [Barrier52.grows.eventually External51.distribution,
    Barrier52.grows.eventually (eventually_ge_atTop threshold), eventually_ge_atTop 1]
    with k hb hn hk
  have hc : CN (2^k) ≤ 2.424 * C2 := by
    rw [cn_two_pow]
    linarith only [P13.c2]
  have hl : 0 < log (2^k : ℕ) := by linarith only [K15.huge hn]
  linarith only [signed_obstruction hn (Barrier52.even_power hk) hb hc, div_pos (npos hn) hl]

/-- The hypothesis of the signed sufficient criterion cannot hold even eventually. -/
theorem not_signed_margin : ¬ (∀ᶠ N : ℕ in atTop, Even N →
    log N * (target51 * H N) + (Assembly51.tolerance N - H N / 10^140) ≤
      Assembly51.net N + Diagonal51.error N) := by
  intro h
  obtain ⟨k,hk,hn,hbad,hgood⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((Barrier52.grows.eventually (eventually_ge_atTop threshold)).and
      (signed_two_pow.and (Barrier52.grows.eventually h)))).exists
  have hl : 0 < log (2^k : ℕ) := by linarith only [K15.huge hn]
  have hp := mul_pos hl (mul_pos target51_pos (P13.hpos (above hn)))
  linarith only [hbad,hgood (Barrier52.even_power hk),hp]

/-- Even without the other switches, no such family of enlarged radii
pays for the marked majorant on all sufficiently large powers of two. -/
theorem uniform_obstruction : ∀ᶠ k : ℕ in atTop,
    ∀ d : ℕ → ℕ → ℕ, (∀ r q, 1 ≤ d r q) →
    (∀ r ∈ Thin.latePrimes (2^k), ∀ q ∈ RowsFloor52.segment (2^k) r,
       (d r q : ℝ) ≤ (↑(2^k : ℕ) : ℝ) ^ (0.22888 : ℝ)) →
    Diagonal51.mainTerm (2^k) + Diagonal51.rebate (2^k) -
      log (2^k : ℕ) * Radii52.price (2^k) d +
      0.000216 * ((↑(2^k:ℕ) : ℝ) / log (2^k:ℕ)) ≤ Assembly51.tolerance (2^k) := by
  filter_upwards [Barrier52.grows.eventually paid,
    Barrier52.grows.eventually (eventually_ge_atTop threshold), eventually_ge_atTop 1]
    with k h hn hk
  intro d hd hu
  have he := Barrier52.even_power hk
  have hc : 0 < C2 := by linarith only [P13.c2]
  have hb := h he
  rw [cn_two_pow, div_self hc.ne'] at hb
  have hp := price_log_lower hn he d hd (a:=0.22888) (c:=0.023837760194176)
    (m:=114.808296) (by norm_num) (by norm_num) hu (by norm_num) (by norm_num)
  linarith only [hb, hp]

/-- On the obstructed range the tolerance is negligible even in absolute units. -/
private theorem tolerance_small (hn : threshold ≤ N) (hc : CN N ≤ 2.424 * C2) :
    Assembly51.tolerance N ≤ (1/10^90) * ((N : ℝ) / log N) := by
  have h2 : C2 ≤ 1 := by
    simpa only [prod_empty] using Moment.finite_ge_c2 ∅ (by simp)
  have hl : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hl0 := zero_lt_one.trans_le hl
  have hh := P13.hpos (above hn)
  have hx := div_pos (npos hn) hl0
  have hu : log N * H N ≤ 3 * ((N : ℝ) / log N) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (show CN N ≤ 3 by linarith only [hc,h2]) hx.le)
    unfold H
    field_simp
  unfold Assembly51.tolerance
  linarith only [hh, hx, hu, mul_le_mul_of_nonneg_right hl hh.le]

/-- The obstruction persists for the actual sieve score plus the full singleton
refund, even if the high-sector debit is removed. -/
theorem actual_obstruction (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N)
    (hc : CN N ≤ 2.424 * C2) :
    Diagonal51.actual N + (∑ p ∈ Sift.pool N, log p * G09.gap N p) -
        log N * Assembly51.switched N +
        (278.32615 - 114.80808 * (CN N / C2)) * ((N : ℝ) / log N) < 0 := by
  have hu := net_of_bv hn he hb
  unfold Assembly51.net Diagonal51.rebate at hu
  have hl : 0 < log N := by linarith only [K15.huge hn]
  linarith only [hu, tolerance_small hn hc, div_pos (npos hn) hl,
    (abs_le.mp (Diagonal51.approximation hn he)).1, le_abs_self (Diagonal51.error N)]

theorem actual_two_pow : ∀ᶠ k : ℕ in atTop,
    Diagonal51.actual (2^k) + (∑ p ∈ Sift.pool (2^k), log p * G09.gap (2^k) p) -
        log (2^k : ℕ) * Assembly51.switched (2^k) +
        163.51807 * ((↑(2^k : ℕ) : ℝ) / log (2^k : ℕ)) < 0 := by
  filter_upwards [Barrier52.grows.eventually External51.distribution,
    Barrier52.grows.eventually (eventually_ge_atTop threshold), eventually_ge_atTop 1]
    with k hb hn hk
  have hc : 0 < C2 := by linarith only [P13.c2]
  have h := actual_obstruction hn (Barrier52.even_power hk) hb
    (by rw [cn_two_pow]; linarith only [hc])
  rw [cn_two_pow, div_self hc.ne'] at h
  linarith only [h]

end Article169.J17a
