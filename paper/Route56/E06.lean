import Route55.L12
import Route55.D07
import Route55.D10
import Route55.Band55

/-! A separate upper sieve for the high semiprime exclusion. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4500000
open scoped Classical

namespace Article169.BE06
open Finset Real Filter Sift Kernel53 GoldbachBelowTwo.Sieve

attribute [local irreducible] Mertens52.eps
variable {N : ℕ}

/-- Both factors of a high complement exceed the cutoff. The pool is unchanged. -/
theorem dead_subset_base (hn : threshold ≤ N) {c : ℝ} (hc : c ≤ 0.41175) :
    Cut.dead N ⊆ K05.base N (Cut.z N c) := by
  intro p hp
  obtain ⟨hpool, r, s, hr, hs, hrs, heq, _, hlog⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hpool, ?_⟩
  intro q hq hd
  obtain ⟨hlt, hpr⟩ := mem_filter.mp hq
  rw [heq] at hd
  have hrq : r ≤ q := by
    rcases hpr.dvd_mul.mp hd with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hpr hr).mp h).symm.le
    · exact hrs.trans ((Nat.prime_dvd_prime_iff_eq hpr hs).mp h).symm.le
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hu := log_lt_log (by exact_mod_cast hpr.pos : (0 : ℝ) < q)
    (show (q : ℝ) < (N : ℝ)^c from Nat.lt_ceil.mp (mem_range.mp hlt))
  rw [log_rpow (zero_lt_one.trans hN)] at hu
  exact (hu.trans_le (mul_le_mul_of_nonneg_right hc (log_pos hN).le)).not_ge
    (hlog.trans_le (log_le_log (by exact_mod_cast hr.pos) (by exact_mod_cast hrq))).le

/-- The exclusion sieve uses its own cutoff and does not change the signed rows. -/
theorem highB_restricted (hn : threshold ≤ N) :
    (Sector.highB N : ℝ) ≤ V04.restricted N 0.2499 (fun _ => 1) 1 + H N / 10^100 := by
  refine (R56.highB_le hn).trans (add_le_add ?_ le_rfl)
  have hs := dead_subset_base hn (by norm_num : (0.2499 : ℝ) ≤ 0.41175)
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [K05.base, ← sum_boole, ← V04.sift_mark, expand _ _ _ (is_prime _ _)]
  refine sum_le_sum fun p _ => ?_
  simp only [V04.mark, one_dvd, ite_true, mul_one, indicator]
  split
  · rename_i h
    rw [ite_eq_left]
    intro q hq
    exact h q (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (S10.small_lt_z hn hq)),
      is_prime _ _ _ hq⟩)
  · split <;> norm_num

def radius (N : ℕ) := (N : ℝ) ^ (0.499899 : ℝ)

theorem level_eq (hn : threshold ≤ N) :
    Kernel53.level N 0.2499 (radius N) = radius N := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact max_eq_right (rpow_le_rpow_of_exponent_le hN (by norm_num : (0.2499 : ℝ) ≤ 0.499899))

/-- At this level the upper function is in its explicit reciprocal range. -/
theorem factor_le (hn : threshold ≤ N) :
    Kernel53.factor true N 0.2499 (radius N) ≤ 3.562588 / (0.499899 / 0.2499) + 1 / 10^10 := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hlog := log_pos hN
  have hs : log (Kernel53.level N 0.2499 (radius N)) / log (Core53.z N 0.2499) =
      0.499899 / 0.2499 := by
    rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp, mul_div_mul_right _ _ hlog.ne']
  simp only [Kernel53.factor, ite_true, hs]
  rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num), S12.preGen_error]
  exact add_le_add (div_le_div_of_nonneg_right BD07.constant_upper (by norm_num))
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995)))

theorem price_le (hn : threshold ≤ N) (he : Even N) :
    Ideal53.price true N 1 0.2499 (radius N) (T09.X N) ≤ 8.00262019 * H N := by
  have hl := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hd := (le_div_iff₀ hl).mpr
    (BD10.density_upper hn he (by norm_num : (0.01 : ℝ) ≤ 0.2499) (by norm_num))
  have hp := (positive_density he 0.2499).le
  let F : ℝ := 3.562588 / (0.499899 / 0.2499) + 1 / 10^10
  have hf : 0 ≤ F := by unfold F; norm_num
  rw [Ideal53.price, Nat.totient_one, Nat.cast_one, div_one]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (factor_le hn) hp)
    (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul (BL01.mass_le hn) (mul_le_mul_of_nonneg_right hd hf)
    (mul_nonneg hp hf) (by positivity)).trans ?_
  calc
    _ = (1.000001 * (1.12291902 / 0.2499) * F) * H N := by unfold H; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold F; norm_num) (P13.hpos (above hn)).le

/-- The signed test pays the same absolute discrepancy as the other unweighted rows. -/
theorem restricted_le (hn : threshold ≤ N) (he : Even N) :
    V04.restricted N 0.2499 (fun _ => 1) 1 ≤ 8.00262019 * H N + 3.9 * BL12.error N := by
  have hc : (0 : ℝ) < 0.2499 := by norm_num
  have hw : ((1 : ℕ) : ℝ) * Kernel53.level N 0.2499 (radius N) ≤
      (N : ℝ) ^ (0.499899 : ℝ) := by
    rw [Nat.cast_one, one_mul, level_eq hn, radius]
  have hs : Ideal53.separated N 1 0.2499 := fun _ _ => Nat.coprime_one_left _
  have ht := (abs_le.mp (T04.test_bound hn he hc (by decide : 0 < (1 : ℕ))
    (Nat.coprime_one_left _) hs (Ux17.width_le hn hw) true (realAP N) (T09.X N))).2
  have ho : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩, Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow (by exact_mod_cast (show 1 < N from above hn).le) (by norm_num)
  have herr : |Ux17.E N 1| ≤ BL12.error N :=
    single_le_sum (f := fun m => |Ux17.E N m|) (fun _ _ => abs_nonneg _) ho
  have hbase : T04.beta true N 0.2499 (radius N) * Ux17.E N 1 ≤ 2.9 * BL12.error N := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (Ux06.beta_abs hn hc true _) herr (abs_nonneg _) (by norm_num)
  change test true N 1 0.2499 (radius N) (realAP N) -
    Ideal53.price true N 1 0.2499 (radius N) (T09.X N) -
    T04.beta true N 0.2499 (radius N) * Ux17.E N 1 ≤ BL12.error N at ht
  refine (Test53.tests hn he hc 1 (radius N)).2.trans ?_
  linarith only [ht, hbase, price_le hn he]

theorem highB_upper (hn : threshold ≤ N) (he : Even N) :
    (Sector.highB N : ℝ) ≤ 8.0026202 * H N + 3.9 * BL12.error N := by
  linarith only [highB_restricted hn, restricted_le hn he, P13.hpos (above hn)]

theorem count_error (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N : ℝ) ≤ 8.0026202 * H N + 3.9 * BL12.error N :=
  (Nat.cast_le.mpr (OffDiagonal.sandwich hn).1).trans (highB_upper hn he)

/-- A coarse discrepancy allowance already suffices for the first target. -/
theorem count_82 (hn : threshold ≤ N) (he : Even N)
    (herr : BL12.error N ≤ H N / 20) :
    (OffDiagonal.count N : ℝ) ≤ 8.2 * H N := by
  linarith only [count_error hn he, herr, P13.hpos (above hn)]

/-- The prefix estimate already used by the signed lower bound suffices here. -/
theorem count_sharp (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (OffDiagonal.count N : ℝ) ≤ 8.002621 * H N := by
  have herr : BL12.error N ≤ H N / 10^139 := Band55.small_error hn hb
  linarith only [count_error hn he, herr, P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (OffDiagonal.count N : ℝ) ≤ 8.01 * H N := by
  linarith only [count_sharp hn he hb, P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) ≤ 8.002621 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact count_sharp hn he hb

end Article169.BE06
