import Article169.Band
import Article169.F12

/-! Group the band minorant by progression modulus, retaining each prime's tariff. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.G12
open Finset Sift Thin Y15

variable {N D : ℕ}

/-- The test uses the low cutoff, but the extra prime can run up to the high cutoff. -/
def level (N D : ℕ) := F12.level (highStart N) D

/-- A repeated prime contributes to its existing modulus, with its full tariff. -/
def coeff (N D : ℕ) (w : Finset ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ s ∈ family (Cut.low N) D, ∑ t ∈ family (Cut.low N) D,
    let b := Nat.lcm (modulus s) (modulus t)
    w s * w t * ((if b = d then 18 else 0) -
      ∑ q ∈ primes (highStart N), if Nat.lcm q b = d then Band.tariff N q else 0)

private theorem lift_family (N D : ℕ) :
    family (Cut.low N) D ⊆ family (highStart N) D := by
  have hz : Cut.low N ≤ highStart N := by
    unfold Cut.low highStart Cut.z
    apply Nat.ceil_mono
    rcases Nat.eq_zero_or_pos N with h|h
    · subst N
      norm_num [ordinary, Real.zero_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) (by norm_num [ordinary])
  intro s hs
  refine mem_family.mpr ⟨?_, (mem_family.mp hs).2⟩
  intro p hp
  obtain ⟨hlt,hpr⟩ := mem_filter.mp (allowed hs hp)
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hlt).trans_le hz),hpr⟩

/-- All moduli in each band entry lie in the same finite interval. -/
theorem support {s t : Finset ℕ} (hs : s ∈ family (Cut.low N) D)
    (ht : t ∈ family (Cut.low N) D) :
    let b := Nat.lcm (modulus s) (modulus t)
    b ∈ Icc 1 (level N D) ∧
      ∀ q ∈ primes (highStart N), Nat.lcm q b ∈ Icc 1 (level N D) :=
  F12.support (lift_family N D hs) (lift_family N D ht)

theorem coeff_zero {d : ℕ} (w : Finset ℕ → ℝ) (hd : d ∉ Icc 1 (level N D)) :
    coeff N D w d = 0 := by
  unfold coeff
  refine sum_eq_zero fun s hs => sum_eq_zero fun t ht => ?_
  obtain ⟨hb,hq⟩ := support hs ht
  have ne {a : ℕ} (ha : a ∈ Icc 1 (level N D)) : a ≠ d := fun he => hd (he ▸ ha)
  dsimp only
  rw [ite_eq_right (ne hb), sum_eq_zero (fun q h => ite_eq_right (ne (hq q h)))]
  ring

/-- Exact progression expansion for arbitrary real test weights. -/
theorem grouped (N D : ℕ) (w : Finset ℕ → ℝ) :
    Band.form N D w =
      ∑ d ∈ Icc 1 (level N D), coeff N D w d * ap N (fun _ => 1) d := by
  symm
  simp only [coeff, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hb,hq⟩ := support hs ht
  simp only [mul_assoc, ← mul_sum, sub_mul, sum_mul, sum_sub_distrib]
  rw [sum_comm (s := Icc 1 (level N D)) (t := primes (highStart N))]
  simp only [Band.entry, ite_mul, zero_mul, sum_ite_eq, ite_eq_left hb]
  congr 3
  refine sum_congr rfl fun q h => ?_
  rw [ite_eq_left (hq q h)]

/-- The strict cutoff costs no rounding factor in the exponent. -/
theorem level_bound (hn : 0 < N) (hD : (D : ℝ) ≤ (N : ℝ) ^ (0.102 : ℝ)) :
    (level N D : ℝ) ≤ (N : ℝ) ^ (0.4985 : ℝ) := by
  have hp : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hx := Real.one_le_rpow hp (show (0 : ℝ) ≤ 0.2945 by norm_num)
  have hz : 1 ≤ highStart N := Nat.ceil_pos.mpr (zero_lt_one.trans_le hx)
  have hcut : (↑(max 1 (highStart N - 1)) : ℝ) ≤ (N : ℝ) ^ (0.2945 : ℝ) := by
    rw [Nat.cast_max, Nat.cast_sub hz, Nat.cast_one, max_le_iff]
    refine ⟨hx,?_⟩
    unfold highStart Cut.z
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) ^ (0.2945 : ℝ) by positivity)]
  rw [level, F12.level, Nat.cast_mul, sq, Nat.cast_mul]
  refine (mul_le_mul hcut (mul_self_le_mul_self (Nat.cast_nonneg D) hD)
    (by positivity) (by positivity)).trans_eq ?_
  have hp' : (0 : ℝ) < N := by exact_mod_cast hn
  rw [← Real.rpow_add hp', ← Real.rpow_add hp']
  norm_num

end Article169.G12
