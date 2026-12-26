import Route54.Pool54
import Route53.Ideal53

/-! Discrete Abel summation removes the logarithm without losing the modulus range. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4200000
open scoped Classical
namespace Article169.Abel54
open Finset Real Weighted F20 Wider51 Prefix54 Pool54 Kernel53
variable {N q m : ℕ} {c : ℕ → ℝ}

def invLog (N m : ℕ) : ℝ := if m ≤ N-2 then 1 / log m else 0
def diff (N m : ℕ) := invLog N m - invLog N (m+1)
def cuts (N : ℕ) := Ico 2 (N-2+1)
def mass (N : ℕ) := ∑ m ∈ cuts N, diff N m * m

theorem cut_bounds (hm : m ∈ cuts N) : 2 ≤ m ∧ m ≤ N-2 := by
  simpa [cuts,Nat.lt_succ_iff] using hm

theorem pos (hm : m ∈ cuts N) : 0 ≤ diff N m := by
  obtain ⟨hm₁,hm₂⟩ := cut_bounds hm
  have hp : 0 < log m := log_pos (by exact_mod_cast (show 1 < m from hm₁))
  unfold diff invLog
  rw [ite_eq_left hm₂,sub_nonneg]
  split
  · exact one_div_le_one_div_of_le hp (log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.le_succ _)))
  · positivity

theorem telescope (hm : m ≤ N-2) : ∑ i ∈ Ico m (N-2+1), diff N i = 1 / log m := by
  have h := Finset.sum_Ico_sub (invLog N) (show m ≤ N-2+1 by omega)
  rw [sum_sub_distrib] at h
  have hb : invLog N (N-2+1) = 0 := ite_eq_right (by omega)
  have ha : invLog N m = 1 / log m := ite_eq_left hm
  unfold diff
  rw [sum_sub_distrib]
  linarith only [h,ha,hb]

theorem small_mass (N : ℕ) : ∑ i ∈ cuts N, diff N i ≤ 2 := by
  by_cases h : 2 ≤ N-2
  · rw [cuts,telescope h,Nat.cast_ofNat]
    exact (div_le_iff₀ (by linarith only [Real.log_two_gt_d9] : 0 < log 2)).mpr
      (by linarith only [Real.log_two_gt_d9])
  · rw [cuts, Ico_eq_empty_of_le (by omega),sum_empty]
    norm_num

theorem count (N q : ℕ) : realAP N q = ∑ m ∈ cuts N, diff N m * poolLog N m q := by
  simp only [realAP,Sift.ap,poolLog,sum_filter,mul_sum]
  rw [sum_comm (s := cuts N)]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpp,hgap,_⟩ := mem_filter.mp hp
  have hl := (mem_filter.mp hpp).2.two_le
  have hu : p ≤ N-2 := by omega
  have hs : (cuts N).filter (fun m => p ≤ m) = Ico p (N-2+1) := by
    ext m
    simp only [cuts,mem_filter,mem_Ico]
    omega
  simp only [mul_ite,mul_zero]
  rw [← sum_filter,hs]
  split
  · rw [← sum_mul, telescope hu, one_div, inv_mul_cancel₀
      (log_pos (by exact_mod_cast (show 1 < p from hl))).ne']
  · simp

theorem deviation (N q : ℕ) :
    realAP N q - mass N / q.totient =
      ∑ m ∈ cuts N, diff N m * (poolLog N m q - (m:ℝ) / q.totient) := by
  simp only [count,mass,sum_div,← sum_sub_distrib,mul_sub,mul_div_assoc]

theorem weighted (hn : threshold ≤ N)
    (hc : ∀ q ∈ Icc 1 (capN N), |c q| ≤ 54 * tau q ^ 3)
    (hb : Prefix54.Uniform N) :
    (∑ q ∈ Wider51.slice N, |c q| * |realAP N q - mass N / q.totient|) ≤
      2 * (H N / 10^140 + H N / 10^150) := by
  have hh := P13.hpos (above hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (small_mass N)
    (by positivity : 0 ≤ H N /10^140 + H N /10^150))
  have h := sum_le_sum (s := cuts N) fun m hm => mul_le_mul_of_nonneg_left
    (Pool54.estimate (cut_bounds hm).2 hn hc hb) (pos hm)
  rw [← sum_mul] at h
  refine le_trans ?_ h
  simp only [mul_sum]
  rw [sum_comm (s := cuts N)]
  refine sum_le_sum fun q _ => ?_
  rw [deviation]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [abs_mul, abs_of_nonneg (pos hm),mul_left_comm]

open Filter

theorem eventual : ∀ᶠ N : ℕ in atTop, ∀ c : ℕ → ℝ,
    (∀ q ∈ Icc 1 (capN N), |c q| ≤ 54 * tau q ^ 3) →
    (∑ q ∈ Wider51.slice N, |c q| * |realAP N q - mass N / q.totient|) ≤ H N /10^139 := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual] with N hn hb c hc
  linarith only [weighted hn hc hb,P13.hpos (above hn)]

end Article169.Abel54
