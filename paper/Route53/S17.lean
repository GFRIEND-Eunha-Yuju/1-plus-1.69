import Route53.Core53
import PreGen52

/-! The two root rows and the logarithmic range of the presieved lower weights. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.S17
open Core53 Finset Real Sift Tables

variable {N : ℕ} {a c D : ℝ}

/-- Modulus one imposes no additional condition on the pool. -/
theorem sift_eq (N : ℕ) (c : ℝ) :
    Book52.sift N c = V04.restricted N c (fun _ => 1) 1 := by
  rw [← V04.sift_mark, Book52.sift]
  congr 1
  funext p
  simp [V04.mark]

theorem root_eq (N : ℕ) (r : Row) (hk : r.key = []) (hs : r.sign = 1) :
    Book52.obs N r = V04.restricted N ordinary (fun _ => 1) 1 := by
  have hw : weight N r = fun _ => 1 := by
    funext p
    simp [weight, incidence, hk, hs, Q07.query_empty_count]
  rw [Book52.obs, hw]
  exact sift_eq N ordinary

/-- The switch has a negative sign at the ordinary cutoff. -/
theorem switch_eq (N : ℕ) (r : Row) (hk : r.key = [2001]) (hs : r.sign = 1) :
    Book52.obs N r = V04.restricted N shifted (fun _ => 1) 1 -
      V04.restricted N ordinary (fun _ => 1) 1 := by
  rw [Book52.obs, J13a.switch_sumAP N r hk hs, ← sift_eq, ← sift_eq]
  rfl

theorem obsSum_empty (N : ℕ) :
    obsSum N [] = V04.restricted N ordinary (fun _ => 1) 1 := by
  have h : choices N [] = {∅} := by
    ext t
    rw [choices, mem_filter, mem_singleton]
    constructor
    · intro ht
      simpa [labels] using congrArg List.length ht.2
    · rintro rfl
      simp [labels]
  simp [obsSum, h, modulus]

private theorem cast_one (hn : 1 < N) : (1 : ℝ) < N := by exact_mod_cast hn

theorem log_z (hn : 1 < N) (c : ℝ) : log (z N c) = c * log N :=
  log_rpow (zero_lt_one.trans (cast_one hn)) c

/-- The strict real cutoff on the actual eligible primes. -/
theorem filter_z (hn : 1 < N) (hac : a ≤ c) :
    (small N c).filter (fun p : ℕ => (p : ℝ) < z N a) = small N a := by
  have hN := cast_one hn
  have hz : 0 < z N a := rpow_pos_of_pos (zero_lt_one.trans hN) _
  have cmp (p : ℕ) (hp : p.Prime) :
      (p : ℝ) < z N a ↔ log p / log N < a := by
    rw [div_lt_iff₀ (log_pos hN), ← log_z hn,
      log_lt_log_iff (by exact_mod_cast hp.pos : (0:ℝ) < p) hz]
  ext p
  rw [mem_filter]
  constructor
  · rintro ⟨h,hl⟩
    obtain ⟨hp,_,hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hp,(cmp p (is_prime _ _ _ h)).mp hl,hd⟩
  · exact fun h => ⟨U09.small_mono N hac h,
      (cmp p (is_prime _ _ _ h)).mpr (mem_filter.mp h).2.1⟩

private theorem tower_gap {s t u : ℕ} (hs : s = E 2 t) (ht : t + 2 < u) :
    s ^ 100 < E 2 u := by
  rw [hs, E_step 1 t, E_step 1 u, ← pow_mul, E_one, E_one]
  apply Nat.pow_lt_pow_right (by decide)
  rw [show (10:ℕ)^t * 100 = 10^(t+2) from (pow_add 10 t 2).symm]
  exact Nat.pow_lt_pow_right (by decide) ht

private theorem start_pow : Mertens52.start ^ 100 < threshold :=
  (tower_gap (s:=Mertens52.start) (t:=10000) (u:=14000) rfl (by decide)).trans
    (P20.steps 14000 (by decide) (by decide : 2 < 7))

private theorem start_four : 4 ≤ Mertens52.start := Tower52.four

attribute [local irreducible] Mertens52.start Mertens52.eps

private theorem start_pos : (0:ℝ) < Mertens52.start :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) start_four)

/-- The fixed presieve lies below every cutoff with exponent at least 0.01. -/
theorem start_lt_z (hn : threshold ≤ N) (hc : 0.01 ≤ c) :
    (Mertens52.start : ℝ) < z N c := by
  have hpow := start_pow.trans_le hn
  have hs := start_pos
  have hl := log_lt_log (by positivity) (show (Mertens52.start : ℝ)^100 < N by
    exact_mod_cast hpow)
  rw [log_pow, Nat.cast_ofNat] at hl
  have hp := cast_one (above hn)
  have hz : 0 < z N c := rpow_pos_of_pos (zero_lt_one.trans hp) _
  rw [← log_lt_log_iff hs hz, log_z (above hn)]
  linarith only [hl, mul_le_mul_of_nonneg_right hc (log_pos hp).le]

theorem start_size_lt (hn : threshold ≤ N) (hc : 0.01 ≤ c) :
    V04.size N Mertens52.start < c := by
  rw [V04.size, div_lt_iff₀ (log_pos (cast_one (above hn))), ← log_z (above hn)]
  exact log_lt_log start_pos (start_lt_z hn hc)

/-- The presieving split is exact on the eligible set, including its left endpoint. -/
theorem start_band (hn : threshold ≤ N) (hc : 0.01 ≤ c) :
    V04.band N (V04.size N Mertens52.start) c =
      (small N c).filter (fun p => ¬ p < Mertens52.start) := by
  have hN := cast_one (above hn)
  have h := filter_z (above hn) (start_size_lt hn hc).le
  have hz : z N (V04.size N Mertens52.start) = Mertens52.start := by
    rw [z, V04.size, rpow_def_of_pos (zero_lt_one.trans hN),
      mul_comm, div_mul_cancel₀ _ (log_pos hN).ne', exp_log start_pos]
  rw [hz] at h
  rw [V04.band, ← h]
  ext p
  simp only [mem_sdiff, mem_filter, Nat.cast_lt]
  exact ⟨fun h => ⟨h.1,fun hlt => h.2 ⟨h.1,hlt⟩⟩, fun h => ⟨h.1,fun hx => h.2 hx.2⟩⟩

/-- Exact first-divisor subtraction down to the fixed presieve. -/
theorem sift_start (hn : threshold ≤ N) (hc : 0.01 ≤ c) :
    Book52.sift N c = V04.restricted N (V04.size N Mertens52.start) (fun _ => 1) 1 -
      ∑ p ∈ (small N c).filter (fun p => ¬ p < Mertens52.start),
        V04.restricted N (V04.size N p) (fun _ => 1) p := by
  rw [← start_band hn hc, ← sift_eq, Book52.sift, Book52.sift,
    V04.buchstab_between _ (start_size_lt hn hc).le]
  exact congrArg (_ - ·) (sum_congr rfl fun p hp =>
    (V04.firstLoss_eq_sift _ (mem_sdiff.mp hp).1).trans (V04.sift_mark _ _ _ _))

/-- All-level Mertens control after removing the actual presieve prefix. -/
theorem mertens_small (hn : threshold ≤ N) (hc : 0.01 ≤ c) :
    GoldbachBelowTwo.Sieve.AllLevelsMertensCond GoldbachBelowTwo.Lower170.Decomp.gShift
      (V04.band N (V04.size N Mertens52.start) c) (1 + Mertens52.eps) := by
  rw [start_band hn hc]
  exact PreGen52.condition (is_prime N c)

/-- The full eligible products at two power cutoffs share the same prefix. -/
theorem density_compare (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hac : a ≤ c) :
    Q11.density (small N a) * a ≤
      (1 + Mertens52.eps) * (Q11.density (small N c) * c) := by
  have hN := cast_one (above hn)
  have hz : z N a ≤ z N c := rpow_le_rpow_of_exponent_le hN.le hac
  have h := Mertens52.large (is_prime N c)
    (show (4:ℝ) ≤ Mertens52.start by exact_mod_cast start_four)
    Mertens52.eps_nonneg Mertens52.threshold_product (start_lt_z hn ha).le hz
  unfold Density52.sectionV at h
  rw [filter_z (above hn) hac, filter_z (above hn) le_rfl, log_z (above hn), log_z (above hn)] at h
  apply le_of_mul_le_mul_right _ (log_pos hN)
  simpa only [mul_assoc] using h

/-- Exact lower-weight branch, with equality included. -/
theorem sq_le_iff (hn : 1 < N) (hD : 0 < D) :
    z N c ^ 2 ≤ D ↔ 2 * c ≤ log D / log N := by
  have hp : 0 < z N c := rpow_pos_of_pos (zero_lt_one.trans (cast_one hn)) _
  rw [← log_le_log_iff (pow_pos hp 2) hD, log_pow, Nat.cast_ofNat, log_z hn,
    le_div_iff₀ (log_pos (cast_one hn)), mul_assoc]

theorem sq_le_ratio (hn : 1 < N) (hc : 0 < c) (hD : 0 < D) :
    z N c ^ 2 ≤ D ↔ 2 ≤ log D / log (z N c) := by
  have hp := log_pos (cast_one hn)
  rw [sq_le_iff hn hD, log_z hn, le_div_iff₀ hp, le_div_iff₀ (mul_pos hc hp), mul_assoc]

/-- Multiplication by a positive mark consumes its logarithmic size. -/
theorem mul_sq_iff (hn : 1 < N) {d : ℝ} (hd : 0 < d) :
    d * z N c ^ 2 ≤ (N : ℝ) ^ a ↔ log d / log N ≤ a - 2 * c := by
  have hN := zero_lt_one.trans (cast_one hn)
  have hp : 0 < z N c := rpow_pos_of_pos hN _
  rw [← log_le_log_iff (mul_pos hd (pow_pos hp 2)) (rpow_pos_of_pos hN _),
    log_mul hd.ne' (by positivity), log_pow, Nat.cast_ofNat, log_z hn, log_rpow hN,
    div_le_iff₀ (log_pos (cast_one hn)), sub_mul, mul_assoc, le_sub_iff_add_le]

/-- For a marked row the admissibility test is additive over its labels. -/
theorem levelD_iff (hn : 1 < N) {s : Finset ℕ} (hs : ∀ p ∈ s, 0 < p) :
    z N c ^ 2 ≤ GoldbachBelowTwo.Lower170.Wire.levelD a N s ↔
      (∑ p ∈ s, V04.size N p) ≤ a - 2 * c := by
  have hp : ∀ p ∈ s, (0:ℝ) < p := fun p h => by exact_mod_cast hs p h
  rw [GoldbachBelowTwo.Lower170.Wire.levelD, le_div_iff₀ (prod_pos hp), mul_comm,
    mul_sq_iff hn (prod_pos hp), log_prod (fun p h => (hp p h).ne'), sum_div]
  rfl

private theorem sq_power (hn : 1 < N) (c : ℝ) :
    z N c ^ 2 = (N : ℝ) ^ (2 * c) := by
  rw [z, sq, ← rpow_add (zero_lt_one.trans (cast_one hn)), two_mul]

/-- Exact remaining powers at the common distribution exponent. -/
theorem root_levels (hn : 1 < N) :
    z N ordinary ^ 2 * (N : ℝ) ^ (373351/1149000 : ℝ) = (N : ℝ) ^ (0.499 : ℝ) ∧
    z N shifted ^ 2 * (N : ℝ) ^ (0.289 : ℝ) = (N : ℝ) ^ (0.499 : ℝ) := by
  have hp := zero_lt_one.trans (cast_one hn)
  rw [sq_power hn, sq_power hn, ← rpow_add hp, ← rpow_add hp]
  norm_num [ordinary, shifted]

theorem root_comparison (hn : 1 < N) :
    z N ordinary ^ 2 < z N shifted ^ 2 ∧
    z N shifted ^ 2 < (N : ℝ) ^ (0.499 : ℝ) ∧
    z N ordinary ^ 2 * z N shifted ^ 2 < (N : ℝ) ^ (0.499 : ℝ) ∧
    z N ordinary ^ 2 / z N shifted ^ 2 < (N : ℝ) ^ (0.499 : ℝ) := by
  have hp := zero_lt_one.trans (cast_one hn)
  rw [sq_power hn, sq_power hn, ← rpow_add hp, ← rpow_sub hp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact rpow_lt_rpow_of_exponent_lt (cast_one hn) (by norm_num [ordinary, shifted])

end Article169.S17
