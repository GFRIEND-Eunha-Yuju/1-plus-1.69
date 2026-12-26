import Route52.J12a
import Route52.L10
import Route52.Range52

/-! Reciprocal prime sums for the sixteen late singleton labels. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Article169.BL09
open Finset Real Tables
open Range52 (edge)

variable {N i : ℕ} {a b : ℝ}

/-- The half-open prime interval between two rounded powers has a uniform
reciprocal mass bound. The error includes both endpoint rounding and the
constant in the lower Mertens comparison. -/
theorem interval_sharp (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ primes (Cut.z N b) \ primes (Cut.z N a), 1 / ((p : ℝ) - 1)) ≤
      log (b / a) + 1 / 10^12 := by
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hz := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hle : Cut.z N a ≤ Cut.z N b :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)
  have hlu : l ≤ u := Nat.sub_le_sub_right hle 1
  have hlow : (a - 1/10^15) * log N ≤ log l - 5.78 := by
    have h : (Cut.z N a : ℝ) ≤ 2 * l := by
      exact_mod_cast (show Cut.z N a ≤ 2 * l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn ha).1, log_two_lt_d9, Sector.at_tower hn]
  have hhigh : log u ≤ b * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < Cut.z N b by unfold u; omega)).le
  have ha0 : 0 < a := by linarith only [ha]
  have hb := ha0.trans_le hab
  have hpos : 0 < a - 1/10^15 := by linarith only [ha]
  have hv : (a - 1/10^15) / b ≤ Window.V l u := by
    rw [div_le_iff₀ hb]
    apply le_of_mul_le_mul_right _ (log_pos hN)
    rw [mul_assoc]
    exact (hlow.trans (Window.comparison hl hlu).1).trans
      (mul_le_mul_of_nonneg_left hhigh (Window.V_nonneg l u))
  have hp : ∀ p ∈ u.primesLE \ l.primesLE, p.Prime :=
    fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
  rw [show primes (Cut.z N b) = u.primesLE from Nat.primesBelow_eq_primesLE_sub_one _,
    show primes (Cut.z N a) = l.primesLE from Nat.primesBelow_eq_primesLE_sub_one _]
  refine (Z10.mass_le_neg_log hp (div_pos hpos hb) hv).trans ?_
  have hh := log_le_sub_one_of_pos (div_pos ha0 hpos)
  have hc : a / (a - 1/10^15) - 1 ≤ 1/10^12 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    linarith only [ha]
  rw [log_div ha0.ne' hpos.ne'] at hh
  rw [log_div hpos.ne' hb.ne', log_div hb.ne' ha0.ne']
  linarith only [hh, hc]

theorem endpoints (hi : i < 16) : 0.01 ≤ edge i ∧ edge i ≤ edge (i+1) := by
  have h : ∀ j ∈ range 16, (1/100 : ℚ) ≤ edges.getD j 0 ∧
      edges.getD j 0 ≤ edges.getD (j+1) 0 := by decide +kernel
  obtain ⟨ha, hb⟩ := h i (mem_range.mpr hi)
  have h' := (Rat.cast_le (K := ℝ)).mpr ha
  push_cast at h'
  exact ⟨le_trans (by norm_num) h', (Rat.cast_le (K := ℝ)).mpr hb⟩

/-- The zeroth label starts at the ordinary cutoff. All upper endpoints
are excluded, including the one at the last late label. -/
theorem band_subset (hn : threshold ≤ N) (hi : i < 16) :
    J12a.band N i ⊆ primes (Cut.z N (edge (i+1))) \ primes (Cut.z N (edge i)) := by
  intro q hq
  obtain ⟨he, hlev⟩ := mem_filter.mp hq
  obtain ⟨hp, hl, _⟩ := F18.mem_late.mp (mem_filter.mp he).1
  have hlo : Cut.z N (edge i) ≤ q := by
    by_cases h : i = 0
    · rw [h, show edge 0 = Sift.ordinary by
        norm_num [Range52.edge, Tables.edges, List.getD, Sift.ordinary]]
      exact hl
    · exact (L10.edge_iff hn hp (by omega : 1 ≤ i) (by omega)).mp hlev.ge
  have hhi : q < Cut.z N (edge (i+1)) := by
    apply lt_of_not_ge
    intro h
    have := (L10.edge_iff hn hp (by omega : 1 ≤ i+1) (by omega)).mpr h
    omega
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hhi, hp⟩,
    fun e => hlo.not_gt (mem_range.mp (mem_filter.mp e).1)⟩

/-- Omitting primes dividing the target can only decrease the mass. -/
theorem band_sharp (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, 1 / ((q : ℝ) - 1)) ≤
      log (edge (i+1) / edge i) + 1 / 10^12 := by
  obtain ⟨ha, hb⟩ := endpoints hi
  refine le_trans ?_ (interval_sharp hn ha hb)
  refine sum_le_sum_of_subset_of_nonneg (band_subset hn hi) fun q hq _ => ?_
  have hp : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
  exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

theorem band_upper (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, 1 / ((q : ℝ) - 1)) ≤
      log (edge (i+1) / edge i) + 0.000001 :=
  (band_sharp hn hi).trans (add_le_add le_rfl (by norm_num))

/-- Upper bounds in label order, expressed in billionths. -/
def width (i : ℕ) : ℚ :=
  (([187682164, 129356022, 118247828, 59530650, 61139582, 94261255, 97080454,
     61024702, 14928021, 16260521, 86701156, 44501225, 48841979, 58366665,
     27002605, 114075994] : List ℕ).getD i 0 : ℚ) / 10^9

private def poly (x : ℚ) : ℚ := ∑ j ∈ range 10, x^j / (j.factorial : ℚ)

private theorem certified : ∀ j ∈ range 16, 0 ≤ width j - 1/10^12 ∧
    edges.getD (j+1) 0 / edges.getD j 0 ≤ poly (width j - 1/10^12) := by
  decide +kernel

/-- Each rational upper bound is certified by a lower Taylor bound for exp. -/
theorem band_numeric (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, 1 / ((q : ℝ) - 1)) ≤ (width i : ℝ) := by
  obtain ⟨ha, hb⟩ := endpoints hi
  have ha0 : 0 < edge i := by linarith only [ha]
  obtain ⟨hx, hy⟩ := certified i (mem_range.mpr hi)
  have hx' := (Rat.cast_le (K := ℝ)).mpr hx
  have hy' := (Rat.cast_le (K := ℝ)).mpr hy
  unfold poly at hy'
  push_cast at hx' hy'
  refine (band_sharp hn hi).trans ?_
  rw [← le_sub_iff_add_le, log_le_iff_le_exp (div_pos (ha0.trans_le hb) ha0)]
  exact hy'.trans (Real.sum_le_exp_of_nonneg hx' 10)

theorem total_upper (hn : threshold ≤ N) :
    (∑ i ∈ range 16, ∑ q ∈ J12a.band N i, 1 / ((q : ℝ) - 1)) ≤
      1.219000823 := by
  have h : (∑ i ∈ range 16, width i) ≤ (1219000823 / 10^9 : ℚ) := by decide +kernel
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact (sum_le_sum (fun _ hi => band_numeric hn (mem_range.mp hi))).trans
    (h'.trans (by norm_num))

end Article169.BL09
