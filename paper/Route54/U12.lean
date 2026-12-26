import Route54.T12
import Route54.T15

/-! A larger Selberg level for the shared angular and off-diagonal count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.Ux12
open Finset Real Sift Selberg Y15 Tables Angle Pricing Thin
variable {N : ℕ}

private abbrev slope : ℝ := 0.153375
private abbrev radius (N : ℕ) := Cut.z N 0.49999
private abbrev sieveCut (N : ℕ) := Cut.z N slope

/-- The spare logarithmic level covers both endpoint losses. -/
private theorem endpoint (hn : threshold ≤ N) (he : Even N) (z : ℕ) :
    Selberg.norm N (radius N) z ^ 2 ≤ H N / 10^100 := by
  let D := radius N
  have hd : 3 ≤ D := R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.49999)
  have hu : log D ≤ 0.49999 * log N + 1 := (R51.log_z hn (by norm_num : (0.01:ℝ) ≤ 0.49999)).2
  have hL := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hL]
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hd' : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have h : Selberg.norm N D z ≤ (D:ℝ) * (1 + log N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add_right (show log D ≤ log N by linarith only [hu,hL]) 1) hd'.le)
    refine le_trans ?_ (Y09.aggregate (D := D) (T := family z D)
      (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
    exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (weight_le he hs)
  refine (pow_le_pow_left₀ (by unfold Selberg.norm; positivity) h 2).trans ?_
  rw [H, div_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Sector.cn N).le hN.le)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul hd'.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_mul (by norm_num) hN.ne']
  norm_num only [Nat.cast_ofNat]
  have h₀ := log_le_sub_one_of_pos (show 0 < ((65:ℝ)/100)⁻¹ by norm_num)
  rw [log_inv] at h₀
  linarith only [hu, hL, h₀, Sector.log_cut hL, log_le_log hp (show log N ≤ 1 + log N by linarith),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

/-- Retain the initial density product of F16 with tighter rounding. -/
private theorem density (hn : threshold ≤ N) :
    Q11.density ((primes (sieveCut N)).erase 2) * log N * slope ≤ 0.77355 := by
  let z := sieveCut N
  have hz : 3 ≤ z := R51.three_le_z hn (by norm_num [slope] : 0.01 ≤ slope)
  have hl : slope * log N ≤ log z := (R51.log_z hn (by norm_num [slope] : 0.01 ≤ slope)).1
  let m := z - 1
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by unfold m; omega)
  have hzm : (z : ℝ) ≤ 2 * m := by exact_mod_cast (show z ≤ 2 * m by unfold m; omega)
  have hlog := log_le_log (by exact_mod_cast (show 0 < z by omega) : (0 : ℝ) < z) hzm
  rw [log_mul (by norm_num) hm.ne'] at hlog
  have hml : 0.999999 * log N * slope ≤ log m := by
    unfold slope at hl ⊢
    linarith only [hl, Sector.at_tower hn, hlog, log_two_lt_d9]
  have h2000 : 2000 ≤ m := by
    unfold slope at hml
    exact_mod_cast (show (2000 : ℝ) ≤ m by
      linarith only [Sector.at_tower hn, hml, log_le_sub_one_of_pos hm])
  have hd := Q11.density_nonneg (m.primesLE.erase 2) fun _ h =>
    Nat.prime_of_mem_primesLE (mem_of_mem_erase h)
  rw [show primes (sieveCut N) = m.primesLE from Nat.primesBelow_eq_primesLE_sub_one z]
  linarith only [F16.weighted h2000, mul_le_mul_of_nonneg_left
    (hml.trans (sub_le_iff_le_add.mp (F16.lower h2000))) hd]

private theorem retained (hn : threshold ≤ N) (he : Even N) :
    K13.A N (sieveCut N) * 0.6135108 ≤ G N (sieveCut N) (radius N) := by
  let z := sieveCut N
  let D := radius N
  have hz : 3 ≤ z := R51.three_le_z hn (by norm_num [slope] : 0.01 ≤ slope)
  have hD : 2 ≤ D := le_trans (by decide) (R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.49999))
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hu : log z ≤ 0.153375 * log N + 1 := (R51.log_z hn (by norm_num : (0.01:ℝ) ≤ 0.153375)).2
  have hD' : 0.49999 * log N ≤ log D := (R51.log_z hn (by norm_num : (0.01:ℝ) ≤ 0.49999)).1
  let t := log D - K13.L N z + 0.121734 * log N
  have hgap : 0.3149739999 * log N ≤ t := by
    unfold t
    linarith only [hD',hl,hu,M68.first N (show 2 ≤ z by omega)]
  have hpos := (show 0 < 0.3149739999 * log N by positivity).trans_le hgap
  have hz0 : 0 ≤ log z := log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have htop : log z + 25 ≤ 0.1533750001 * log N := by linarith only [hl,hu]
  have hret : 0.6135108 ≤ 1 - ((log z)^2 + 50 * log z + (0.121734*log N)^2) / t^2 := by
    rw [le_sub_comm,div_le_iff₀ (pow_pos hpos 2)]
    linarith only [pow_le_pow_left₀ (by positivity) htop 2,
      pow_le_pow_left₀ (by positivity) hgap 2, sq_nonneg (log N)]
  have hA : 0 < K13.A N z := prod_pos fun p h =>
    inv_pos.mpr (sub_pos.mpr (a_mem_Ioo he (mem_filter.mp h).2).2)
  refine (mul_le_mul_of_nonneg_left hret hA.le).trans
    (F15.cantelli he hD (by positivity : 0 < 0.121734 * log N) hpos ?_)
  rw [F14.variance he]
  exact mul_le_mul_of_nonneg_left (F13.variance_bound N hz) hA.le

/-- The base at exponent 0.16 lies inside the slightly wider counted set. -/
theorem wide (hn : threshold ≤ N) (he : Even N) :
    ((K05.base N (Cut.high N)).card:ℝ) ≤ 47.58554 * H N := by
  let z := sieveCut N
  have hb : 0.01 ≤ slope := by norm_num [slope]
  have hz : 3 ≤ z := R51.three_le_z hn hb
  have hN : 0 < N := lt_trans (by decide) (above hn)
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have ha : 0 < K13.A N z := prod_pos fun p h =>
    inv_pos.mpr (sub_pos.mpr (a_mem_Ioo he (mem_filter.mp h).2).2)
  have hd : 1 ≤ radius N := le_trans (by decide) (R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.49999))
  let v := Q11.density ((primes z).erase 2)
  have hv : 0 ≤ v := Q11.density_nonneg _ fun _ h => (mem_filter.mp (mem_of_mem_erase h)).2
  have hf : v * log N * 0.153375 ≤ 0.77355 := density hn
  have hprod : 0.8713056 ≤ CN N * K13.A N z * v^2 := by
    refine le_trans ?_ (G13.product_ge_square hN he hz)
    linarith only [pow_le_pow_left₀ (by norm_num) G13.c2_lower 2]
  have hg : K13.A N z * 0.6135108 ≤ G N z (radius N) := retained hn he
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hm : (log N)^2 ≤ 47.585539 * CN N * G N z (radius N) := by
    linarith only [mul_le_mul_of_nonneg_right hprod (sq_nonneg (log N)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf 2) (mul_pos hcn ha).le,
      mul_le_mul_of_nonneg_left hg hcn.le, sq_nonneg (log N)]
  have hsub : K05.base N (Cut.high N) ⊆ K05.base N z := by
    have hz' : z ≤ Cut.high N := Nat.ceil_mono (rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ N by exact_mod_cast hN) (by norm_num [slope] : slope ≤ 0.16))
    intro p hp
    obtain ⟨hs,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hs,fun q hq => h q (mem_filter.mpr
      ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hq).1).trans_le hz'),(mem_filter.mp hq).2⟩)⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  exact (R54.base_upper hn he hd (R51.z_le hn hb (by norm_num [slope])) hm
    (endpoint hn he z)).trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

/-- Count the off-diagonal sector once, inside the same upper sieve. -/
theorem active24 (hn : threshold ≤ N) (he : Even N) :
    Top.total N + 18 * (OffDiagonal.count N : ℝ) ≤ 1908.858 * H N := by
  have hc : (∑ r ∈ latePrimes N, S14.count N r) ≤ 128.297 * H N := by
    refine (sum_le_sum fun _ hr => S14.row_upper hn he hr).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (T12.price_mass hn) (P13.hpos (above hn)).le)
    rw [sum_mul]
    exact sum_le_sum fun _ _ => (div_mul_eq_mul_div _ _ _).ge
  have hb : (OffDiagonal.count N : ℝ) ≤ Sector.highB N :=
    Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  linarith only [T12.aggregate hn,hc,hb,R56.highB_le hn,wide hn he,P13.hpos (above hn)]

theorem active24_sum (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 3 8, reduced N (charge N) i) +
      (∑ i ∈ range 19, ∑ q ∈ live N, charge N i (N-q)) +
      18 * (OffDiagonal.count N : ℝ) ≤ 1908.858 * H N := by
  rw [V19.payment_eq_three]
  have h := Five.total_eq N
  unfold Five.total Five.fees at h
  rw [sub_left_inj] at h
  rw [h]
  exact active24 hn he

/-- T15 pays only the additional 5.25 units beyond the shared charge of 18. -/
theorem active24_extra (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 3 8, reduced N (charge N) i) +
      (∑ i ∈ range 19, ∑ q ∈ live N, charge N i (N-q)) +
      23.25 * (OffDiagonal.count N : ℝ) ≤ 1964.044 * H N := by
  linarith only [active24_sum hn he, T15.count_upper hn he, P13.hpos (above hn)]

end Article169.Ux12
