import Article169.V01
import Article169.V11

/-! A common distribution level for the two quarter-power stops. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.X11
open Finset Sift Joint

def floorPow (N : ℕ) (a : ℝ) : ℕ := ⌊(N : ℝ) ^ a⌋₊

def quarter (N : ℕ) := floorPow N (1 / 4)
def z (N : ℕ) := floorPow N ordinary
def level (N : ℕ) := floorPow N (43 / 100)

variable {N b : ℕ}

private theorem floorPow_pos (hn : 0 < N) {a : ℝ} (ha : 0 ≤ a) :
    0 < floorPow N a :=
  Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N from hn)) ha)

private theorem floorPow_le (N : ℕ) (a : ℝ) :
    (floorPow N a : ℝ) ≤ (N : ℝ) ^ a :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) a)

/-- The strict logarithmic cutoff implies the inclusive integer bound. -/
theorem small_le_z (N : ℕ) : ∀ q ∈ small N ordinary, q ≤ z N := by
  intro q hq
  obtain ⟨hp, hlog, _⟩ := mem_filter.mp hq
  obtain ⟨hr, hprime⟩ := mem_filter.mp hp
  have hN : (1 : ℝ) < N := by exact_mod_cast hprime.one_lt.trans (mem_range.mp hr)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hprime.pos
  apply Nat.le_floor
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hN), mul_comm]
  exact ((Real.log_lt_iff_lt_exp hq').mp ((div_lt_iff₀ (Real.log_pos hN)).mp hlog)).le

theorem product_le_rpow (hn : 0 < N) :
    ((quarter N * z N ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (43 / 100 : ℝ) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hn)
  have hpos := zero_lt_one.trans_le hN
  rw [Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ) ^ ordinary) ^ 2 :=
      mul_le_mul (floorPow_le N (1 / 4))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (floorPow_le N ordinary) 2)
        (sq_nonneg _) (Real.rpow_nonneg hpos.le _)
    _ = (N : ℝ) ^ (1 / 4 + (ordinary + ordinary)) := by
      rw [sq, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by norm_num [ordinary])

theorem product_le_level (hn : 0 < N) : quarter N * z N ^ 2 ≤ level N :=
  Nat.le_floor (product_le_rpow hn)

theorem terms_support (hn : 0 < N) (hb : b ≤ 1) :
    ∀ t ∈ Stops.terms N b (fun _ => quarter N), modulus t ≤ quarter N * z N ^ 2 :=
  fun _ ht => V01.terms_support hb (floorPow_pos hn (by norm_num : (0 : ℝ) ≤ 1 / 4))
    (floorPow_pos hn (by norm_num [ordinary] : 0 ≤ ordinary)) (small_le_z N) ht

theorem terms_le_level (hn : 0 < N) (hb : b ≤ 1) :
    ∀ t ∈ Stops.terms N b (fun _ => quarter N), modulus t ≤ level N :=
  fun t ht => (terms_support hn hb t ht).trans (product_le_level hn)

/-- Every retained modulus belongs to the exact index set of the distribution sum. -/
theorem moduli_subset (hn : 0 < N) (hb : b ≤ 1) :
    (Stops.terms N b (fun _ => quarter N)).image modulus ⊆
      (Icc 1 (level N)).filter (fun d => N.Coprime d) := by
  intro d hd
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
  have hs : t ⊆ small N ordinary := by
    have h := U08.support b (fun _ m => quarter N ≤ m)
      (qs := (small N ordinary).toList) (a := ∅) ht
    simpa using h.2
  have hp := Moment.mp (t := t) (fun p h => is_prime N ordinary p (hs h))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, terms_le_level hn hb t ht⟩,
    Sift.coprime (mem_powerset.mpr hs)⟩

theorem stops_value_error_le (hn : 0 < N) (hb : b ≤ 1) (w : ℕ → ℝ) (M : ℝ) :
    |Stops.value N b (fun _ => quarter N) w -
      M * V11.density (Stops.terms N b (fun _ => quarter N))| ≤ V11.l1 N (level N) w M :=
  V11.stops_value_error_le w M (terms_le_level hn hb)

/-- Both signs use the same integer level. Only the distribution budget remains. -/
theorem pooled_of_l1 (hn : 0 < N) {er M₁ M₂ : ℝ}
    (h : (R - 18 * er) * H N +
      (V11.l1 N (level N) (fun p => max (combined N p) 0) M₁ +
       V11.l1 N (level N) (fun p => max (-(combined N p)) 0) M₂) ≤
      M₁ * V11.density (Stops.terms N 1 (fun _ => quarter N)) -
      M₂ * V11.density (Stops.terms N 0 (fun _ => quarter N))) :
    Joint.Pooled N er :=
  V11.pooled_of_l1 (terms_le_level hn le_rfl) (terms_le_level hn (Nat.zero_le 1)) h

end Article169.X11
