import Route57.Base57

/-! A marked prime costs the product of a decreasing logarithmic weight and the
upper sieve factor. On each band the secant for the factor gives a concave
quadratic. Its tangent at the estimated logarithmic mean is nonnegative on
the entire band, so primes dividing the target may be restored before
applying a lower bound for the first logarithmic moment. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
open scoped Classical

namespace Article169.BG10
open Finset Real Tables Sift Base57
open Range52 (edge)
open BE15 (slope offset)
variable {N i q : ℕ} {a b : ℝ}

private def block (N : ℕ) (a b : ℝ) :=
  primes (Cut.z N b) \ primes (Cut.z N a)

/-- A lower moment on the full half-open prime interval, including rounding. -/
theorem moment_lower (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    b - a - 1/10^12 ≤ ∑ q ∈ primes (Cut.z N b) \ primes (Cut.z N a),
      V04.size N q / ((q:ℝ)-1) := by
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hz := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  have hu : b * log N ≤ log u + 1 := by
    have h : (Cut.z N b : ℝ) ≤ 2 * u := by
      exact_mod_cast (show Cut.z N b ≤ 2 * u by unfold u; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N b by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show u ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn (ha.trans hab)).1, log_two_lt_d9]
  have hlow : log l ≤ a * log N := by
    rw [← log_rpow (zero_lt_one.trans hN)]
    exact log_le_log (by exact_mod_cast (show 0 < l by omega))
      (Nat.lt_ceil.mp (show l < Cut.z N a by unfold l; omega)).le
  rw [show primes (Cut.z N b) = u.primesLE from Nat.primesBelow_eq_primesLE_sub_one _,
    show primes (Cut.z N a) = l.primesLE from Nat.primesBelow_eq_primesLE_sub_one _]
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [le_div_iff₀ (log_pos hN)]
    linarith only [hu, hlow, (Window.bracket (hl.trans hlu)).1, (Window.bracket hl).2,
      K15.huge hn]
  rw [Window.B, Window.B, ← sum_sdiff_eq_sub (Nat.primesLE_mono hlu), sum_div]
  exact sum_le_sum fun _ _ => (div_right_comm _ _ _).le

private def endpoint (i : ℕ) : ℚ := edges.getD i 0
private def span (i : ℕ) : ℚ := endpoint (i+1) - endpoint i
private def center (i : ℕ) : ℚ := span i / BL09.width i
private def height (i : ℕ) : ℚ := 0.2945 * offset i + slope i * (center i)^2
private def fall (i : ℕ) : ℚ := offset i + slope i * (2 * center i - 0.2945)
private def budget (i : ℕ) : ℚ :=
  height i * (BL09.width i + 3/10^12) - fall i * (span i - 1/10^12)

private theorem signs : ∀ i ∈ range 16, 0 ≤ slope i ∧ 0 ≤ height i ∧ 0 ≤ fall i ∧
    fall i * endpoint (i+1) ≤ height i := by
  decide +kernel

private theorem numeric : (∑ i ∈ range 16, (budget i : ℝ)) ≤ 0.15709665055 := by
  have h : (∑ i ∈ range 16, budget i) ≤ 15709665055 / 10^11 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)

private theorem inside (hn : threshold ≤ N) (hq : q ∈ block N a b) :
    0 ≤ (q:ℝ) - 1 ∧ V04.size N q ≤ b := by
  obtain ⟨h,hp⟩ := mem_filter.mp (mem_sdiff.mp hq).1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  refine ⟨sub_nonneg.mpr (by exact_mod_cast hp.one_le), ?_⟩
  rw [V04.size, div_le_iff₀ (log_pos hN), ← log_rpow (zero_lt_one.trans hN)]
  exact log_le_log (by exact_mod_cast hp.pos) (Nat.lt_ceil.mp (mem_range.mp h)).le

private theorem weight (hn : threshold ≤ N) (hq : q ∈ G19.late N) :
    pay N q = y - V04.size N q ∧ pay N q ≤ 1 := by
  obtain ⟨hp,_,_,hu⟩ := Prime55.facts hn hq
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hlo : 0 ≤ V04.size N q :=
    div_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (log_pos hN).le
  have hhi : V04.size N q ≤ y := by
    rw [V04.size, div_le_iff₀ (log_pos hN), ← log_rpow (zero_lt_one.trans hN)]
    exact log_le_log (by exact_mod_cast hp.pos) hu.le
  rw [pay, max_eq_right (sub_nonneg.mpr hhi)]
  exact ⟨rfl, by unfold y; linarith only [hlo]⟩

/-- The exact tangent error is the secant slope times a square. -/
private theorem tangent (hn : threshold ≤ N) (hi : i < 16) (hq : q ∈ J12a.band N i) :
    pay N q * BD19.multiplier N q ≤
      (height i:ℝ) - (fall i:ℝ) * V04.size N q := by
  have hs : (0:ℝ) ≤ slope i := by exact_mod_cast (signs i (mem_range.mpr hi)).1
  have h := mul_le_mul_of_nonneg_left (BE15.factor hn hi hq)
    (le_max_left _ _ : 0 ≤ pay N q)
  refine h.trans ?_
  change pay N q * ((offset i:ℝ) + (slope i:ℝ) * V04.size N q) ≤ _
  rw [(weight hn (mem_filter.mp hq).1).1]
  unfold height fall y
  push_cast
  linarith only [mul_nonneg hs (sq_nonneg (V04.size N q - (center i:ℝ)))]

private theorem band (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, pay N q * BD19.multiplier N q / ((q:ℝ)-1)) ≤
      (budget i : ℝ) := by
  obtain ⟨ha,hab⟩ := BL09.endpoints hi
  obtain ⟨_,hc,hd,hend⟩ := signs i (mem_range.mpr hi)
  have hc' : (0:ℝ) ≤ height i := by exact_mod_cast hc
  have hd' : (0:ℝ) ≤ fall i := by exact_mod_cast hd
  have hend' : (fall i:ℝ) * edge (i+1) ≤ (height i:ℝ) := by
    change (fall i:ℝ) * (endpoint (i+1):ℝ) ≤ _
    exact_mod_cast hend
  let S := block N (edge i) (edge (i+1))
  have hsub : J12a.band N i ⊆ S := BL09.band_subset hn hi
  have h0 : (∑ q ∈ S, 1 / ((q:ℝ)-1)) ≤ (BL09.width i:ℝ) + 3/10^12 := by
    refine (BL09.interval_sharp hn ha hab).trans ?_
    linarith only [BD11.band_lower hn hi, BL09.band_numeric hn hi]
  have h1 : (span i:ℝ) - 1/10^12 ≤ ∑ q ∈ S, V04.size N q / ((q:ℝ)-1) := by
    rw [span, Rat.cast_sub]
    exact moment_lower hn ha hab
  let f (q : ℕ) := (height i:ℝ) * (1/((q:ℝ)-1)) -
    (fall i:ℝ) * (V04.size N q / ((q:ℝ)-1))
  have fe (q : ℕ) : f q =
      ((height i:ℝ) - (fall i:ℝ) * V04.size N q) / ((q:ℝ)-1) := by
    unfold f
    ring
  calc
    _ ≤ ∑ q ∈ J12a.band N i, f q := by
      refine sum_le_sum fun q hq => ?_
      rw [fe]
      exact div_le_div_of_nonneg_right (tangent hn hi hq) (inside hn (hsub hq)).1
    _ ≤ ∑ q ∈ S, f q := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
      rw [fe]
      obtain ⟨hp,hx⟩ := inside hn hq
      exact div_nonneg (sub_nonneg.mpr
        ((mul_le_mul_of_nonneg_left hx hd').trans hend')) hp
    _ ≤ (budget i:ℝ) := by
      unfold f budget
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
      push_cast
      exact sub_le_sub (mul_le_mul_of_nonneg_left h0 hc') (mul_le_mul_of_nonneg_left h1 hd')

/-- The prime sum with each prime evaluated at its own sieve radius. -/
theorem prime_mass (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, pay N q * BD19.multiplier N q / ((q:ℝ)-1)) ≤ 0.15709665055 := by
  have hlev (q : ℕ) (hq : q ∈ G19.late N) : level N q < 16 :=
    (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
      (F18.mem_late.mp (mem_filter.mp hq).1).2.2
  refine le_trans ?_ ((sum_le_sum fun i hi => band hn (mem_range.mp hi)).trans numeric)
  simp only [J12a.band, sum_filter]
  rw [sum_comm (s := range 16)]
  exact le_of_eq (sum_congr rfl fun q hq => by simp [hlev q hq])

/-- A single progression error covers the logarithmic weights on all bands. -/
theorem marked_upper (hn : threshold ≤ N) (he : Even N) :
    marked N ≤ 0.15709665055 * (T09.X N * Q11.density (small N ordinary)) +
      3 * Charge55.totalErr N := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hmain := mul_le_mul_of_nonneg_right (prime_mass hn) hm
  rw [sum_mul] at hmain
  refine le_trans ?_ (add_le_add hmain (Charge55.error hn he (BD19.admissible hn)))
  rw [marked, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hp : 0 ≤ pay N q := le_max_left _ _
  refine (mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq (BL18.radius N)) hp).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) (mul_le_of_le_one_left (abs_nonneg _) (weight hn hq).2)
  unfold Charge55.scalar BD19.multiplier
  ring

/-- The marked charge with the explicit density and progression estimates. -/
theorem upper_sharp (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    marked N ≤ 2.026916426 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have h : T09.X N * Q11.density (small N ordinary) ≤ 1.000001 * 12.90234 * H N := by
    refine (mul_le_mul_of_nonneg_left (BD10.density hn he) (BL01.mass_nonneg N)).trans ?_
    refine (mul_le_mul_of_nonneg_right (BL01.mass_le hn) (by positivity)).trans_eq ?_
    unfold H
    ring
  linarith only [marked_upper hn he, h, Band55.small_error hn hb, P13.hpos (above hn)]

theorem upper (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    marked N ≤ 2.23 * H N :=
  (upper_sharp hn he hb).trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

end Article169.BG10
