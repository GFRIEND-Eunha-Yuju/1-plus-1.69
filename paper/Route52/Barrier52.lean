import Route52.Pay52
import Route52.Radii52
import Route52.L08
import Route52.L12

/-! A counterexample family to the proposed sufficient condition.
The obstruction is a bound on the sieve expressions, not on D. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2700000
open scoped Classical
namespace Article169.Barrier52
open Finset Filter Real Assembly51 Thin
variable {N k : ℕ}

theorem unmarked_nonneg (hn : threshold ≤ N) (he : Even N) :
    0 ≤ triple0 N := by
  have hd : 1 ≤ ⌊I13.cutoff N⌋₊ := Nat.floor_pos.mpr (I13.cutoff_pos hn)
  exact sum_nonneg fun r _ => sum_nonneg fun q _ =>
    mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Selberg.G_pos he hd r).le)

theorem quad_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ quad1 N := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.le_of_lt (show 1 < N from above hn)
  have hd : 1 ≤ ⌊(N:ℝ)^(0.1472499999995:ℝ)⌋₊ :=
    Nat.floor_pos.mpr (one_le_rpow hN (by norm_num))
  exact sum_nonneg fun r _ => sum_nonneg fun q _ => sum_nonneg fun s _ =>
    mul_nonneg (G01.value_bounds N r).1 (div_nonneg (Nat.cast_nonneg _)
      (Selberg.G_pos he hd r).le)

theorem charge (hn : threshold ≤ N) (he : Even N) :
    277 * ((N:ℝ) / log N) ≤ log N * switched N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have h : 277 * (N:ℝ) / (log N)^2 ≤ switched N := by
    unfold switched
    linarith only [Radii52.marked hn he,unmarked_nonneg hn he,quad_nonneg hn he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hl.le)
  field_simp

theorem cut_le (hn : threshold ≤ N) : Cut.low N - 1 ≤ Wider51.cutD N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt (show 1 < N from above hn)
  have hz : 1 ≤ Cut.low N := le_trans (by decide) (R51.three_le_z hn (by norm_num [Sift.ordinary]))
  refine Nat.le_floor (le_trans ?_ (rpow_le_rpow_of_exponent_le hN
    (show Sift.ordinary ≤ Wider51.exponent by norm_num [Wider51.exponent,Sift.ordinary])))
  rw [Nat.cast_sub hz,Nat.cast_one]
  unfold Cut.low Cut.z
  linarith only [Nat.ceil_lt_add_one (show (0:ℝ) ≤ (N:ℝ)^Sift.ordinary by positivity)]

theorem unit_bound (k : ℕ) (hn : threshold ≤ 2^k) :
    Reserve51.unitMass (2^k) (Wider51.cutD (2^k)) ≤ 23 * ((↑(2^k:ℕ):ℝ) / log (2^k:ℕ)) := by
  let n : ℕ := 2^k
  have hl : 0 < log n := by linarith only [K15.huge hn]
  have hm : log n ≤ 23 * Z13.G (G19.support n (Wider51.cutD n)) := by
    have h := (R51.log_z hn (b:=Sift.ordinary) (by norm_num [Sift.ordinary])).1
    change Sift.ordinary * log n ≤ log (Cut.low n) at h
    unfold Sift.ordinary at h
    linarith only [hl,h,L08.G_two_pow k (cut_le hn)]
  have hg : 0 < Z13.G (G19.support n (Wider51.cutD n)) := by linarith only [hl,hm]
  have hx : Weighted.x n ≤ (n:ℝ) := Nat.cast_le.mpr (Nat.sub_le n 2)
  unfold Reserve51.unitMass
  rw [← mul_div_assoc,div_le_div_iff₀ hg hl]
  linarith only [mul_le_mul_of_nonneg_right hx hl.le, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]

theorem scale_upper (k : ℕ) (hn : threshold ≤ 2^k) (he : Even (2^k:ℕ)) :
    (G19.coefficient (2^k) (Band.tariff (2^k)) + 0.927) *
      Reserve51.unitMass (2^k) (Wider51.cutD (2^k)) ≤
        115 * ((↑(2^k:ℕ):ℝ) / log (2^k:ℕ)) := by
  have hz : 0 ≤ Reserve51.unitMass (2^k) (Wider51.cutD (2^k)) :=
    div_nonneg (Nat.cast_nonneg _) (I11.mass_positive he (Wider51.first_pos hn)).le
  have hcoef : G19.coefficient (2^k) (Band.tariff (2^k)) + 0.927 ≤ 5 :=
    by linarith only [L12.coefficient_upper hn]
  linarith only [mul_le_mul_of_nonneg_right hcoef hz,unit_bound k hn]

theorem allowance (hn : threshold ≤ N) :
    (1/10^140 + 1/10^150) * H N ≤ tolerance N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hp := P13.hpos (above hn)
  unfold tolerance
  linarith only [hp,mul_pos hl hp]

theorem grows : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

theorem even_power (hk : 1 ≤ k) : Even (2^k:ℕ) :=
  even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))

theorem paid : ∀ᶠ k : ℕ in atTop,
    Wider51.mainTerm (2^k) + Diagonal51.rebate (2^k) ≤
      115 * ((↑(2^k:ℕ):ℝ) / log (2^k:ℕ)) + tolerance (2^k) := by
  filter_upwards [grows.eventually Pay52.mainTerm_add_rebate_le,
    grows.eventually (eventually_ge_atTop threshold), eventually_ge_atTop 1] with k h hn hk
  exact (h (even_power hk)).trans (add_le_add (scale_upper k hn (even_power hk)) (allowance hn))

theorem deficit : ∀ᶠ k : ℕ in atTop,
    Wider51.net (2^k) + 162 * ((↑(2^k:ℕ):ℝ) / log (2^k:ℕ)) ≤ tolerance (2^k) := by
  filter_upwards [paid,grows.eventually (eventually_ge_atTop threshold),eventually_ge_atTop 1]
    with k h hn hk
  unfold Wider51.net
  linarith only [h,charge hn (even_power hk)]

theorem negative : ∀ᶠ k : ℕ in atTop, Wider51.net (2^k) < tolerance (2^k) := by
  filter_upwards [deficit,grows.eventually (eventually_ge_atTop threshold)] with k h hn
  have hl : 0 < log (2^k:ℕ) := by linarith only [K15.huge hn]
  have hp : 0 < ((↑(2^k:ℕ):ℝ) / log (2^k:ℕ)) := by positivity
  linarith only [h,hp]

theorem not_surplus : ¬ Wider51.Surplus := by
  intro h
  obtain ⟨k,hk,hn,hg⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (negative.and (grows.eventually h))).exists
  exact (hg (even_power hk)).not_ge hn.le

theorem not_margin : ¬ Wider51.Margin :=
  fun h => not_surplus (Wider51.surplus_of_margin h)

end Article169.Barrier52
