import Large80

/-! All positive quadratic grid points have almost the full logarithm.
The comparison includes the floor in the mesh and the terminal clipping. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Grid80
open Real Finset Wider51 A78N12
variable {N m k : ℕ}

theorem tall (hn : threshold ≤ N) : 10^40 ≤ log N := by
  have h1 : 10^40 ≤ E 6 14000 := by
    refine le_trans ?_ ((P20.steps 14000 (by decide)).monotone (show 1 ≤ 6 by decide))
    change 10^40 ≤ E (0+1) 14000
    rw [E_step]
    exact Nat.pow_le_pow_right (by decide) (show 40 ≤ 14000 by decide)
  exact (show (10:ℝ)^40 ≤ E 6 14000 by exact_mod_cast h1).trans (Level79.tower hn)

theorem logs (hn : threshold ≤ N) : 100 * log (log N) ≤ 0.0001 * log N :=
  Level79.log_level hn (by norm_num) (by linarith only [tall hn])

theorem positive_node (hn : threshold ≤ N) (hk : 1 ≤ k) :
    0.99999 * log N ≤ log (node N k) := by
  have h := tall hn
  have h0 : 0 < log N := by linarith
  have hn4 : 4 ≤ N := tower_facts.2.1.trans hn
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he : 1 ≤ (N:ℝ) ^ (0.99999:ℝ) :=
    one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have hm : 2 * (N:ℝ) ^ (0.99999:ℝ) ≤ mesh N ^ 2 := by
    unfold mesh
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity),log_rpow hn0, log_pow,
      log_div (by positivity) (by positivity),log_sqrt hn0.le,
      log_mul (by norm_num) h0.ne',Nat.cast_ofNat]
    linarith only [h,logs hn,log_two_lt_d9,log_le_sub_one_of_pos (show (0:ℝ)<4096 by norm_num)]
  have hmin : (N:ℝ) ^ (0.99999:ℝ) ≤ (node N k:ℝ) := by
    rw [node,Nat.cast_min,le_min_iff]
    constructor
    · rw [Nat.cast_sub (by omega : 2 ≤ N),Nat.cast_ofNat]
      have h2 : 2 * (N:ℝ) ^ (0.99999:ℝ) ≤ N := by
        apply (log_le_log_iff (by positivity) hn0).mp
        rw [log_mul (by norm_num) (by positivity), log_rpow hn0]
        linarith only [h,log_two_lt_d9]
      linarith only [h2, show (4:ℝ) ≤ N by exact_mod_cast hn4]
    · have hm0 : 0 ≤ mesh N := by unfold mesh; positivity
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hm' := pow_le_pow_left₀ hm0 (le_mul_of_one_le_left hm0 hk') 2
      linarith only [Nat.lt_floor_add_one (((k:ℝ)*mesh N)^2),hm,hm',he]
  have hl := log_le_log (by positivity) hmin
  rwa [log_rpow hn0] at hl

theorem compare (hn : threshold ≤ N) (hm : m ≤ N) (hl : 0.99999 * log N ≤ log m) :
    2 ≤ (m:ℝ) ∧ 10^30 ≤ log m ∧ capN N ≤ Large80.level m := by
  have h0 : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le (above hn))
  have h := tall hn
  have hlm : 10^30 ≤ log m := by linarith
  have hm0 : 0 < (m:ℝ) := by
    by_contra! h'
    rw [le_antisymm h' (Nat.cast_nonneg _),log_zero] at hlm
    norm_num at hlm
  have hm1 : 2 ≤ (m:ℝ) := (log_le_log_iff (by norm_num) hm0).mp
    (by linarith only [hlm,log_two_lt_d9])
  refine ⟨hm1,hlm,Nat.floor_mono ?_⟩
  have ml : 0 < log m := by linarith
  have hm2 := log_le_log ml (log_le_log hm0 (Nat.cast_le.mpr hm))
  unfold Large80.bound
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow h0,log_div (by positivity) (by positivity),log_sqrt hm0.le,
    log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [h,hl,hm2,logs hn,log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]

theorem high (hn : threshold ≤ N) (hm : m ≤ N) (hl : 0.99999 * log N ≤ log m) :
    0.00000005 * (m:ℝ) / log m ^ 2 ≤ 0.000000051 * N / log N ^ 2 := by
  have h0 : 0 < log N := by linarith only [tall hn]
  have hm0 : 0 < log m := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hk := pow_le_pow_left₀ (by positivity) hl 2
  have hm' : (m:ℝ) ≤ N := Nat.cast_le.mpr hm
  linarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_right hm' (sq_nonneg (log N)),
    mul_nonneg (Nat.cast_nonneg N) (sq_nonneg (log N))]

#print axioms positive_node
#print axioms compare
end Article169.Grid80
