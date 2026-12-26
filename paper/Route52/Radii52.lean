import Route52.RowsFloor52
import Route52.Pairs52
import Route52.WeightCompare
import Route52.Double52

/-! Lower bounds for the charge in a last-prime Selberg majorant.
All lower bounds below concern the *majorant*, not the actual number
of prime triples. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Radii52
open Finset Real Thin RowsFloor52
variable {N r q D : ℕ}

def poly (D : ℕ) : ℝ := 12.798 * (8/225 * (log D)^2 + 16/15 * log D + 4)
def price (N : ℕ) (d : ℕ → ℕ → ℕ) := ∑ r ∈ latePrimes N,
  ∑ q ∈ G18.rows N r (highStart N), Band.value N r * G18.main N r q (d r q)

/-- Two independent comparisons give the same explicit leading coefficient. -/
theorem poly_bound (he : Even N) (r D : ℕ) : Selberg.G N r D ≤ poly D :=
  (WeightCompare.comparison he r D).trans
    (mul_le_mul_of_nonneg_left (Pairs52.model_le_sharp D) (by norm_num))

theorem convolution_bound (he : Even N) (r D : ℕ) : Selberg.G N r D ≤ poly D := by
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (L07.product_le r)
    (show (0:ℝ) ≤ 2*3*5/3 by norm_num)) (L06.convolution_nonneg D)
  unfold poly
  linarith only [h, L06.G_le he r D, Double52.convolution_le_sharp D]

theorem denominator (hn : threshold ≤ N) (he : Even N) {a C : ℝ}
    (ha : a ≤ 1) (hd : (D:ℝ) ≤ (N:ℝ)^a) (hpos : 1 ≤ D)
    (hc : 12.798 * (8/225) * a^2 + 1/10^8 ≤ C) (r : ℕ) :
    Selberg.G N r D ≤ C * (log N)^2 := by
  have hL := K15.huge hn
  have hp : 0 < log N := by linarith only [hL]
  have hU : log D ≤ a * log N := by
    have h := log_le_log (by exact_mod_cast (show (0:ℕ) < D from hpos)) hd
    rwa [log_rpow (by exact_mod_cast (lt_trans (by decide) (above hn) : 0 < N))] at h
  have htop : log D ≤ log N :=
    hU.trans (mul_le_of_le_one_left hp.le ha)
  have hs := pow_le_pow_left₀ (log_natCast_nonneg D) hU 2
  rw [mul_pow] at hs
  apply (poly_bound he r D).trans
  unfold poly
  linarith only [htop,hs,hL,mul_le_mul_of_nonneg_right hc (sq_nonneg (log N)),
    mul_le_mul_of_nonneg_right hL hp.le]

theorem price_mul_lower (hn : threshold ≤ N) (he : Even N)
    (d : ℕ → ℕ → ℕ) (hd : ∀ r q, 1 ≤ d r q) {c : ℝ} (hc : 0 ≤ c)
    (hm : ∀ r ∈ latePrimes N, ∀ q ∈ segment N r,
      Selberg.G N r (d r q) ≤ c * (log N)^2) :
    2.7368 * (0.99999 * N) ≤ price N d * (c * (log N)^2) := by
  refine (mul_le_mul_of_nonneg_right (volume_lower hn) (by positivity)).trans ?_
  rw [volume,price,sum_mul,sum_mul]
  refine sum_le_sum fun r hr => ?_
  have hv := (G01.value_bounds N r).1
  have hr0 := (F18.mem_late.mp hr).1.pos
  have hnr : 0 ≤ c * (log N)^2 := by positivity
  have hnn (q : ℕ) : 0 ≤ Band.value N r * G18.main N r q (d r q) := by
    exact mul_nonneg hv (div_nonneg (Nat.cast_nonneg _) (Selberg.G_pos he (hd r q) r).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
    (subset hn hr) (fun q _ _ => hnn q)) hnr)
  rw [mul_sum,sum_mul,sum_mul]
  refine sum_le_sum fun q hq => ?_
  have hq0 := (mem_filter.mp (mem_sdiff.mp hq).1).2.pos
  have hu := mul_le_mul_of_nonneg_left (L02.row_length_lower hn hr0 hq0 (size hn hr hq)) hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm r hr q hq) (hnn q))
  unfold G18.main
  rw [mul_assoc (Band.value N r) (_ / _), div_mul_cancel₀ _
    (Selberg.G_pos he (hd r q) r).ne']
  refine le_trans (le_of_eq ?_) hu
  ring

theorem price_lower (hn : threshold ≤ N) (he : Even N) (d : ℕ → ℕ → ℕ)
    (hd : ∀ r q, 1 ≤ d r q)
    (hu : ∀ r ∈ latePrimes N, ∀ q ∈ segment N r, (d r q:ℝ) ≤ (N:ℝ)^(0.225:ℝ)) :
    118 * (N:ℝ) / (log N)^2 ≤ price N d := by
  have h := price_mul_lower hn he d hd (c:=0.0231) (by norm_num) (fun r hr q hq =>
    denominator hn he (by norm_num) (hu r hr q hq) (hd r q) (by norm_num) r)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  rw [div_le_iff₀ (by positivity)]
  linarith only [h,Nat.cast_nonneg (α:=ℝ) N]

theorem marked (hn : threshold ≤ N) (he : Even N) :
    277 * (N:ℝ) / (log N)^2 ≤ Assembly51.triple1 N := by
  let d := ⌊(N:ℝ)^(0.147:ℝ)⌋₊
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.le_of_lt (show 1 < N from above hn)
  have hd : 1 ≤ d := Nat.floor_pos.mpr (one_le_rpow hp (by norm_num))
  have hu : (d:ℝ) ≤ (N:ℝ)^(0.147:ℝ) := Nat.floor_le (by positivity)
  have h := price_mul_lower hn he (fun _ _ => d) (fun _ _ => hd) (c:=0.00985)
    (by norm_num) (fun r _ _ _ => denominator hn he (by norm_num) hu hd (by norm_num) r)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  change _ ≤ price N (fun _ _ => d)
  rw [div_le_iff₀ (by positivity)]
  linarith only [h,Nat.cast_nonneg (α:=ℝ) N]

end Article169.Radii52
