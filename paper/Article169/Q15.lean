import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q15

variable {r q N m : ℕ}

theorem power_iff (r q : ℕ) :
    (q : ℝ) ^ b170 < (r : ℝ) ↔ (q : ℝ) < (r : ℝ) ^ ((500000 : ℝ) / 349999) := by
  rw [show (500000 : ℝ) / 349999 = b170⁻¹ by norm_num [b170]]
  exact (Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg q) (Nat.cast_nonneg r)
    (by norm_num [b170] : 0 < b170)).symm

theorem product_iff (hr : r.Prime) :
    r * q < N ↔ (q : ℝ) < (N : ℝ) / r := by
  rw [lt_div_iff₀ (show (0 : ℝ) < r by exact_mod_cast hr.pos), mul_comm (q : ℝ)]
  exact_mod_cast Iff.rfl

theorem q_bounds_iff (hr : r.Prime) :
    (r < q ∧ (q : ℝ) ^ b170 < (r : ℝ) ∧ r * q < N) ↔
      ((r : ℝ) < q ∧ (q : ℝ) < (r : ℝ) ^ ((500000 : ℝ) / 349999) ∧
        (q : ℝ) < (N : ℝ) / r) := by
  rw [power_iff, product_iff hr, Nat.cast_lt]

theorem q_upper_iff (hr : r.Prime) (hn : r * q < N) :
    (q : ℝ) ^ b170 < (r : ℝ) ↔
      (q : ℝ) < (r : ℝ) ^ ((500000 : ℝ) / 349999) ∧ (q : ℝ) < (N : ℝ) / r := by
  rw [power_iff, and_iff_left ((product_iff hr).mp hn)]

theorem sqrt_bounds (hle : r ≤ q) (hn : r * q < N) :
    r ≤ Nat.sqrt N ∧ (r : ℝ) < Real.sqrt N := by
  have h : r * r < N := lt_of_le_of_lt (Nat.mul_le_mul_left r hle) hn
  refine ⟨Nat.le_sqrt.mpr h.le, Real.lt_sqrt_of_sq_lt ?_⟩
  rw [sq]
  exact_mod_cast h

theorem log_coordinate (hr : r.Prime) (hq : q.Prime) (hle : r ≤ q)
    (hb : (q : ℝ) ^ b170 < (r : ℝ)) :
    let s := Real.log ((r : ℝ) * q)
    (349999 : ℝ) / 849999 < Real.log r / s ∧ Real.log r / s ≤ 1 / 2 ∧
      (Real.log r / s = 1 / 2 ↔ r = q) := by
  dsimp only
  have a : (1 : ℝ) < r := by exact_mod_cast hr.one_lt
  have b : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have d := Real.log_mul (zero_lt_one.trans a).ne' (zero_lt_one.trans b).ne'
  have hs : 0 < Real.log ((r : ℝ) * q) := d.symm ▸ add_pos (Real.log_pos a) (Real.log_pos b)
  have hl := Real.log_le_log (zero_lt_one.trans a) (show (r : ℝ) ≤ q by exact_mod_cast hle)
  refine ⟨(lt_div_iff₀ hs).mpr (Sector.angle hr hq hb), (div_le_iff₀ hs).mpr ?_, ?_⟩
  · linarith only [d, hl]
  rw [div_eq_iff hs.ne', d]
  constructor
  · intro he
    by_contra hne
    have hlt : (r : ℝ) < q := by exact_mod_cast lt_of_le_of_ne hle hne
    linarith only [he, Real.log_lt_log (zero_lt_one.trans a) hlt]
  · rintro rfl
    ring

theorem radial_bounds (hr : r.Prime) (hle : r ≤ q) (hn : r * q < N)
    (hc : 0.41175 * Real.log N < Real.log r) :
    let s := Real.log ((r : ℝ) * q)
    0.8235 * Real.log N < s ∧ s < Real.log N ∧
      2 * Real.log r ≤ s ∧ (2 * Real.log r = s ↔ r = q) := by
  dsimp only
  have hp : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have b : (r : ℝ) ≤ q := by exact_mod_cast hle
  have hq := hp.trans_le b
  have ht := Real.log_lt_log (mul_pos hp hq) (show (r : ℝ) * q < N by exact_mod_cast hn)
  have d := Real.log_mul hp.ne' hq.ne'
  have he : 2 * Real.log r ≤ Real.log ((r : ℝ) * q) := by
    linarith only [d, Real.log_le_log hp b]
  refine ⟨?_, ht, he, ?_⟩
  · linarith only [hc, he]
  · rw [d, two_mul, add_right_inj, Real.log_injOn_pos.eq_iff hp hq, Nat.cast_inj]

theorem high_coordinates (hr : r.Prime) (hle : r ≤ q) (hn : r * q < N)
    (hc : 0.41175 * Real.log N < Real.log r) :
    0.41175 < Real.log r / Real.log N ∧ Real.log r / Real.log N < 1 / 2 ∧
      Real.log r / Real.log N ≤ Real.log q / Real.log N ∧
      Real.log q / Real.log N < 0.58825 := by
  have a : (1 : ℝ) < r := by exact_mod_cast hr.one_lt
  have b : (r : ℝ) ≤ q := by exact_mod_cast hle
  have c : (r : ℝ) * q < N := by exact_mod_cast hn
  have hp := zero_lt_one.trans a
  have hq := hp.trans_le b
  have hl := Real.log_le_log hp b
  have ht := Real.log_lt_log (mul_pos hp hq) c
  rw [Real.log_mul hp.ne' hq.ne'] at ht
  have hN : 0 < Real.log N := by linarith only [Real.log_pos a, hl, ht]
  refine ⟨(lt_div_iff₀ hN).mpr hc, (div_lt_iff₀ hN).mpr ?_,
    div_le_div_of_nonneg_right hl hN.le, (div_lt_iff₀ hN).mpr ?_⟩
  · linarith only [hl, ht]
  · linarith only [hc, ht]

theorem diagonal (hr : r.Prime) :
    (r : ℝ) ^ b170 < (r : ℝ) := by
  exact Real.rpow_lt_self_of_one_lt (by exact_mod_cast hr.one_lt) (by norm_num [b170])

theorem high_iff (hm : m < N) :
    Sector.high m N ↔
      (∃ r : ℕ, r.Prime ∧ m = r * r ∧ 0.41175 * Real.log N < Real.log r) ∨
      (∃ r q : ℕ, r.Prime ∧ q.Prime ∧ m = r * q ∧ 0.41175 * Real.log N < Real.log r ∧
        (r : ℝ) < q ∧ (q : ℝ) < (r : ℝ) ^ ((500000 : ℝ) / 349999) ∧
        (q : ℝ) < (N : ℝ) / r) := by
  constructor
  · rintro ⟨r, q, hr, hq, hle, he, hb, hc⟩
    rcases hle.eq_or_lt with heq | hlt
    · subst q
      exact Or.inl ⟨r, hr, he, hc⟩
    · exact Or.inr ⟨r, q, hr, hq, he, hc, (q_bounds_iff hr).mp ⟨hlt, hb, he ▸ hm⟩⟩
  · rintro (⟨r, hr, he, hc⟩ | ⟨r, q, hr, hq, he, hc, hi⟩)
    · exact ⟨r, r, hr, hr, le_rfl, he, diagonal hr, hc⟩
    · obtain ⟨hlt, hb, _⟩ := (q_bounds_iff hr).mpr hi
      exact ⟨r, q, hr, hq, hlt.le, he, hb, hc⟩

end Article169.Q15
