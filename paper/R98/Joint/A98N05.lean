import A97N05

/-! Main-term comparison for a Buchstab cut on the smallest of three
primes. The remaining level after extracting exponent x is at most
1/2 - x. We use 1.25 as a deliberately favorable right-hand area.
These are inequalities of kernels, not lower bounds on actual counts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
open scoped Interval
namespace Article169.A98N05
open Real Set
open A95N05 (a)
variable {x t : ℝ}

def switched (x : ℝ) := 8 * log ((1-2*x)/x) / (x*(1-x))
def direct (x : ℝ) := (4*1.25) / (x*(1/2-x))

lemma log_cap (hx : a ≤ x) (ht : x ≤ 1/3) :
    log ((1-2*x)/x) ≤ 1.387 := by
  have hp := Geometric95.positive.trans_le hx
  have h : (1-2*x)/x ≤ 4 * (1.000025:ℝ) := by
    rw [div_le_iff₀ hp]
    unfold a at hx
    linarith only [hx]
  refine (log_le_log (div_pos (by linarith) hp) h).trans ?_
  rw [log_mul (by norm_num) (by norm_num),show (4:ℝ) = 2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.000025)]

theorem obstruction (hx : a ≤ x) (ht : x ≤ 1/3) :
    switched x + 8.95 ≤ direct x := by
  have hp := Geometric95.positive.trans_le hx
  have hd : 0 < (1:ℝ)/2-x := by linarith
  have hu : 0 < 1-x := by linarith
  have hr : 1/2-x ≤ 0.40001*(1-x) := by unfold a at hx; linarith
  have hl : (1/2-x)*log ((1-2*x)/x) ≤ 0.40001*(1-x)*1.387 :=
    (mul_le_mul_of_nonneg_left (log_cap hx ht) hd.le).trans
      (mul_le_mul_of_nonneg_right hr (by norm_num))
  have hs : x*(1/2-x) ≤ 1/16 := by linarith only [sq_nonneg (x-1/4)]
  unfold switched direct
  have hn : 0 < 1-2*x := by linarith
  field_simp [hn.ne']
  linarith only [hl,mul_le_mul_of_nonneg_right hs hu.le,hu]

#print axioms obstruction

/-- A switch to the direct bound cannot save anything if the level
exponent is at most 0.542 and the right-hand area is at least 1.25.
At level one half, area 1.110 already rules out a saving. -/
theorem break_even {D L : ℝ} (hx : a ≤ x) (ht : x ≤ 1/3) (hd : x < D)
    (h : (D ≤ 0.542 ∧ 1.25 ≤ L) ∨ (D ≤ 1/2 ∧ 1.110 ≤ L)) :
    switched x < (4*L)/(x*(D-x)) := by
  have hp := Geometric95.positive.trans_le hx
  have hu : 0 < 1-x := by linarith
  have hv := sub_pos.mpr hd
  have hl := mul_le_mul_of_nonneg_left (log_cap hx ht) hv.le
  have hq : 2 * (D-x)*log ((1-2*x)/x) < L*(1-x) := by
    unfold a at hx
    rcases h with ⟨hD,hL⟩|⟨hD,hL⟩
    · have hr : D-x ≤ 0.45041*(1-x) := by linarith only [hx,hD]
      linarith only [hl,hr,hu,mul_le_mul_of_nonneg_right hL hu.le]
    · have hr : D-x ≤ 0.40001*(1-x) := by linarith only [hx,hD]
      linarith only [hl,hr,hu,mul_le_mul_of_nonneg_right hL hu.le]
  unfold switched
  rw [div_lt_div_iff₀ (mul_pos hp hu) (mul_pos hp hv)]
  linarith only [mul_lt_mul_of_pos_left hq hp]

theorem area_lower :
    1.25 < log ((5:ℝ) * 0.41175 / (1-0.41175)) := by
  let z : ℝ := 5 * 0.41175 / (1-0.41175)
  have h := Real.sum_range_sub_log_div_le (x := (z-1)/(z+1)) (by norm_num [z]) 10
  rw [show (1+(z-1)/(z+1))/(1-(z-1)/(z+1)) = z by norm_num [z] ] at h
  change 1.25 < log z
  norm_num [Finset.sum_range_succ,z] at h ⊢
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

#print axioms break_even
#print axioms area_lower

open MeasureTheory

lemma integrable_s {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ 1/3) :
    IntervalIntegrable switched volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huv]
  intro x hx
  have hx0 := Geometric95.positive.trans_le (hu.trans hx.1)
  have hx1 := hx.2.trans hv
  have h1 : 0 < 1-2*x := by linarith
  have h2 : 0 < 1-x := by linarith
  unfold switched
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

lemma integrable_d (ha : a ≤ t) (ht : t ≤ 1/3) :
    IntervalIntegrable direct volume a t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ha]
  intro x hx
  have hx0 := Geometric95.positive.trans_le hx.1
  have hx1 := hx.2.trans ht
  have h1 : 0 < 1/2-x := by linarith
  unfold direct
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

def tail (t : ℝ) := ∫ x in t..(1/3:ℝ), switched x
def splitCost (t : ℝ) := (∫ x in a..t, direct x) + tail t

theorem shift_loss (ha : a ≤ t) (ht : t ≤ 1/3) :
    tail a + 8.95*(t-a) ≤ splitCost t := by
  have hs := integrable_s le_rfl ha ht
  have hc : IntervalIntegrable (fun _ : ℝ => (8.95:ℝ)) volume a t := intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on ha (hs.add hc) (integrable_d ha ht)
    (fun x hx => obstruction hx.1 (hx.2.trans ht))
  rw [intervalIntegral.integral_add hs hc,intervalIntegral.integral_const,smul_eq_mul] at h
  unfold splitCost tail
  rw [← intervalIntegral.integral_add_adjacent_intervals hs (integrable_s ha ht le_rfl)]
  linarith only [h]

theorem at_018 : tail a + 0.11933 < splitCost 0.18 := by
  have h := shift_loss (t:=0.18) (by norm_num [a]) (by norm_num)
  refine lt_of_lt_of_le ?_ h
  exact add_lt_add_right (by norm_num [a]) _

#print axioms shift_loss
#print axioms at_018
end Article169.A98N05
