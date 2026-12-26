import Route52.L02
import Route52.L03
import Route52.L19

/-! The switched angle majorant has a cost even before prime-counting
errors are added. Only a subinterval of each marked triple row is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000
open scoped Classical
namespace Article169.RowsFloor52
open Finset Real Thin
variable {N r q D : ℕ}

def width (N r : ℕ) := (1 - log r / log N - 0.00001)/2
def segment (N r : ℕ) := primes (Cut.z N (width N r)) \ primes (highStart N)
def volume (N : ℕ) := ∑ r ∈ latePrimes N,
  Band.value N r / (r:ℝ) * ∑ q ∈ segment N r, 1/(q:ℝ)

theorem size (hn : threshold ≤ N) (hr : r ∈ latePrimes N) (hq : q ∈ segment N r) :
    (r:ℝ)*(q:ℝ)^2 ≤ (N:ℝ)^(0.99999:ℝ) := by
  have hp := (F18.mem_late.mp hr).1
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q:ℝ) := by
    exact_mod_cast (mem_filter.mp (mem_sdiff.mp hq).1).2.pos
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_trans (by decide) (above hn)
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have h := log_lt_log hq0 (Nat.lt_ceil.mp (show q < Cut.z N (width N r)
    from mem_range.mp (mem_filter.mp (mem_sdiff.mp hq).1).1))
  rw [log_rpow hN,width,div_mul_eq_mul_div,sub_mul,sub_mul,div_mul_cancel₀ _ hL.ne'] at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hr0.ne' (by positivity),log_pow,log_rpow hN,Nat.cast_ofNat]
  linarith only [h]

theorem subset (hn : threshold ≤ N) (hr : r ∈ latePrimes N) :
    segment N r ⊆ G18.rows N r (highStart N) := by
  intro q hq
  obtain ⟨hm,hs⟩ := mem_sdiff.mp hq
  have hp := (mem_filter.mp hm).2
  refine L02.mem_rows hn hr hp ?_ (size hn hr hq)
  exact le_of_not_gt fun h => hs (mem_filter.mpr ⟨mem_range.mpr h,hp⟩)

theorem length (hn : threshold ≤ N) (hr : r ∈ latePrimes N) :
    log ((1 - log r / log N - 0.00001) / 0.589) - 8/(0.2945 * log N) ≤
      ∑ q ∈ segment N r, 1/(q:ℝ) := by
  have h : 0.2945 ≤ width N r := by
    unfold width
    linarith only [(I17.late_range hn hr).2]
  rw [show (1-log r/log N-0.00001) / 0.589 = width N r / 0.2945 by unfold width;ring]
  exact L19.power_lower (above hn) (by norm_num) h (R51.three_le_z hn (by norm_num))

theorem crude (hn : threshold ≤ N) :
    (∑ r ∈ latePrimes N, Band.value N r / (r:ℝ)) ≤ 22 := by
  refine le_trans ?_ (show 18 * (∑ q ∈ latePrimes N, 1 / ((q:ℝ)-1)) ≤ 22 from
    by linarith only [G10.late_mass_lt hn])
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hp : 1 < (r:ℝ) := by exact_mod_cast (F18.mem_late.mp hr).1.one_lt
  rw [mul_one_div]
  exact (div_le_div_of_nonneg_right (G01.value_bounds N r).2 (by positivity)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))

theorem volume_lower (hn : threshold ≤ N) : 2.7368 ≤ volume N := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hε : 22 * (8/(0.2945 * log N)) ≤ 0.0001 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [K15.huge hn]
  have h := sum_le_sum (s:=latePrimes N) fun r hr =>
    mul_le_mul_of_nonneg_left (length hn hr)
      (div_nonneg (G01.value_bounds N r).1 (Nat.cast_nonneg r))
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at h
  unfold volume
  linarith only [h,L03.late_lower_strong hn,hε, mul_le_mul_of_nonneg_right (crude hn)
    (by positivity : 0 ≤ 8/(0.2945 * log N))]

end Article169.RowsFloor52
