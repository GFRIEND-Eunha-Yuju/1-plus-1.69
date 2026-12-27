import R70A09

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.R71A05

variable {N r : ℕ}

open Finset Real Filter Sift U15 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire
open ArithmeticFunction hiding log id
open private Article169.BG06.large Article169.BG06.scale from Route57.G06
open private Article169.R66A16.covered from R66A16
open private Article169.R64A08.logpos Article169.R64A08.logbounds from R64A08
open private Article169.Ux18.theta_lower from Route54.U18

def highBand (N : ℕ) : Finset ℕ :=
  ((⌊0.99999 * √(N:ℝ)⌋₊).primesLE) \ ((⌊0.4 * √(N:ℝ)⌋₊).primesLE)

private theorem highBand_mass (hn : threshold ≤ N) :
    0.125 * √(N:ℝ) ≤ ∑ r ∈ highBand N, log r := by
  have hs : 10^21 ≤ √(N:ℝ) := le_sqrt_of_sq_le
    (by linarith only [K15.huge hn,log_le_self (Nat.cast_nonneg N)])
  have ht := Article169.Ux18.theta_lower
    (show 10^20 ≤ 0.99999 * √(N:ℝ) by linarith only [hs])
  have hu := Chebyshev.theta_le_log4_mul_x (show 0 ≤ 0.4 * √(N:ℝ) by positivity)
  have h4 : log 4 ≤ 1.387 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  rw [Chebyshev.theta_eq_sum_primesLE] at ht hu
  rw [highBand,sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono
    (show 0.4 * √(N:ℝ) ≤ 0.99999 * √(N:ℝ) by linarith only [hs])))]
  linarith only [ht,hu,mul_le_mul_of_nonneg_right h4
    (sqrt_nonneg (N:ℝ)),hs]

private theorem highBand_spec (hn : threshold ≤ N) (hr : r ∈ highBand N) :
    r ∈ R66A16.longRows N ∧ 0.4 * √(N:ℝ) ≤ r ∧
    log r ≤ 0.5 * log N ∧ log ((N:ℝ)/r) ≤ 0.50001 * log N := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hrx,hp⟩ := Nat.mem_primesLE.mp h₁
  have hN := zero_lt_one.trans (Article169.BG06.large hn)
  have hL := log_pos (Article169.BG06.large hn)
  have h0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hp.pos
  have hs := sqrt_pos.mpr hN
  have hlo : 0.4 * √(N:ℝ) ≤ r := le_of_not_gt fun h =>
    h₂ (Nat.mem_primesLE.mpr ⟨Nat.le_floor h.le,hp⟩)
  have hhi : (r:ℝ) < √(N:ℝ) :=
    ((Nat.le_floor_iff (by positivity)).mp hrx).trans_lt (by linarith only [hs])
  have hx := log_lt_log h0 hhi
  have hy := log_le_log hs (show √(N:ℝ) ≤ 100000 * (r:ℝ) by
    nlinarith only [hlo,hs])
  rw [log_mul (by norm_num) h0.ne',log_sqrt hN.le] at hy
  rw [log_sqrt hN.le] at hx
  have hz : 0.49999 * log N < log r := by
    linarith only [K15.huge hn,hy,log_le_self (by norm_num : (0:ℝ) ≤ 100000)]
  have hsq : r^2 < N := by
    have h := pow_lt_pow_left₀ hhi h0.le (by decide : 2 ≠ 0)
    rw [sq_sqrt hN.le] at h
    exact_mod_cast h
  have hlt : r < N := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans_lt hsq
  have hs' : r ∈ rows N := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hlt,hp⟩,by linarith only [hL,hz]⟩,hsq⟩
  have hj := (lt_div_iff₀ hL).mpr hz
  have hlong : r ∈ R66A16.longRows N := mem_filter.mpr ⟨mem_filter.mpr
    ⟨hs',not_le.mpr (by linarith only [hj])⟩,
    lt_trans (by norm_num [R66A16.edge,b170]) hj⟩
  refine ⟨hlong,hlo,by linarith only [hx],?_⟩
  rw [log_div hN.ne' h0.ne']
  linarith only [hz]

private theorem highBand_log_card (hn : threshold ≤ N) :
    0.25 * √(N:ℝ) / log N ≤ (highBand N).card := by
  have hL := log_pos (Article169.BG06.large hn)
  have hlog (r : ℕ) (hr : r ∈ highBand N) :
      log r ≤ 0.5 * log N := (highBand_spec hn hr).2.2.1
  have hh := sum_le_sum hlog
  rw [show (∑ _r ∈ highBand N, (0.5 * log N : ℝ)) =
      0.5 * log N * (highBand N).card by
    simp [mul_comm]] at hh
  have hm := highBand_mass hn
  rw [div_le_iff₀ hL]
  linarith only [hm,hh]

theorem high_factor_rows (hn : threshold ≤ N) :
    highBand N ⊆ R66A16.longRows N :=
  fun r hr => (highBand_spec hn hr).1

theorem high_factor_gain (hn : threshold ≤ N) :
    3.1 * (H N / log N) ≤
      ∑ r ∈ highBand N, R70A09.gain N r := by
  have hL := log_pos (Article169.BG06.large hn)
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hrow (r : ℕ) (hr : r ∈ highBand N) :
      (r:ℝ) * (8 * CN N / (0.50001 * log N)^2) ≤
        R70A09.gain N r := by
    have hh := highBand_spec hn hr
    have hp := (Article169.R64A08.logpos hn
      ((mem_filter.mp (mem_filter.mp hh.1).1).1)).trans_le
      (Article169.R64A08.logbounds hn
        ((mem_filter.mp (mem_filter.mp hh.1).1).1)).2
    rw [← mul_div_assoc,← mul_assoc,mul_comm (r:ℝ)]
    exact le_trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp)
        (pow_le_pow_left₀ hp.le hh.2.2.2 2))
      (R70A09.gain_floor hn
        ((mem_filter.mp (mem_filter.mp hh.1).1).1))
  have hs := sum_le_sum hrow
  have hs' : (8 * CN N / (0.50001 * log N)^2) *
      (∑ r ∈ highBand N, (r:ℝ)) ≤
      ∑ r ∈ highBand N, R70A09.gain N r := by
    rw [mul_sum]
    simpa [mul_comm] using hs
  have hmin (r : ℕ) (hr : r ∈ highBand N) :
      0.4 * √(N:ℝ) ≤ (r:ℝ) := (highBand_spec hn hr).2.1
  have hsummin := sum_le_sum hmin
  rw [show (∑ _r ∈ highBand N, (0.4 * √(N:ℝ) : ℝ)) =
      0.4 * √(N:ℝ) * (highBand N).card by
    simp [mul_comm]] at hsummin
  have hcard := highBand_log_card hn
  have hsumr : 0.1 * (N:ℝ) / log N ≤
      ∑ r ∈ highBand N, (r:ℝ) := by
    have hsqrt : (√(N:ℝ))^2 = (N:ℝ) :=
      sq_sqrt (Nat.cast_nonneg N)
    have hnonneg : 0 ≤ √(N:ℝ) := sqrt_nonneg _
    have hprod := mul_le_mul_of_nonneg_left hcard (show 0 ≤
      0.4 * √(N:ℝ) by positivity)
    have hprod' := hprod
    field_simp [hL.ne'] at hprod'
    have hprod'' : 0.1 * (N:ℝ) ≤
        0.4 * √(N:ℝ) * (highBand N).card * log N := by
      nlinarith only [hprod',hsqrt]
    exact ((div_le_iff₀ hL).mpr hprod'').trans hsummin
  unfold H
  field_simp
  have hden : 0 < (0.50001 * log N)^2 := by positivity
  have hnum : 0 ≤ (N:ℝ) * CN N := by positivity
  have hs'' := hs'
  field_simp [hL.ne'] at hs''
  have hsumr' := hsumr
  field_simp [hL.ne'] at hsumr'
  have hmul := mul_le_mul_of_nonneg_left hsumr'
    (by positivity : 0 ≤ 8 * CN N)
  have hmul2 := mul_le_mul_of_nonneg_right hs'' hL.le
  nlinarith only [hmul,hmul2,hnum,hL.le,hc]

theorem high_factor_credit (hn : threshold ≤ N) :
    3.1 * (H N / log N) ≤ R70A09.credit N := by
  have hs : (∑ r ∈ highBand N, R70A09.gain N r) ≤
      ∑ r ∈ R66A16.longRows N, R70A09.gain N r :=
    sum_le_sum_of_subset_of_nonneg (high_factor_rows hn)
      (fun r hr _ =>
        have hrow : r ∈ rows N :=
          (mem_filter.mp (mem_filter.mp hr).1).1
        (R70A09.cut_floor hn hrow).1.le.trans
          (R70A09.gain_floor hn hrow))
  exact (high_factor_gain hn).trans (hs.trans (R70A09.long_gain hn))

#print axioms high_factor_rows
#print axioms high_factor_gain
#print axioms high_factor_credit
end Article169.R71A05
