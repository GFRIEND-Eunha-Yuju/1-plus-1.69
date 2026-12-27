import R73PooledSharperAudit

/-!
The linear information in the R73 bound, with no rounding in the elimination.
The converse concerns real variables only. Its witnesses need not arise from
primes or from an even integer.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
namespace Article169.R73Linear
open Finset Filter Real Sift Charge55

/-- The best constant coefficient given the R73 scalar bounds. -/
def floorCoeff : ℝ := 63.55007878819338957544 - 447.6854255201258 / 10^139

/-- Here l models H / log N, r the refund, e the error and t the triples. -/
def Constraints (h l r e t s : ℝ) : Prop :=
  0 < h ∧ 0 < l ∧ 10^240 * l ≤ h ∧ 0 ≤ r ∧ 0 ≤ e ∧ e ≤ h / 10^139 ∧
  0 ≤ t ∧ t ≤ 0.0207588755618 * h + 3 * e ∧
  63.89133247382543 * h + 232.26573920932482 * l + 5.3207547 * r -
    398.3686379201258 * e - 16.4389292 * t < s

/-- Dual identity. Both unused margins have positive coefficients. -/
theorem decomposition (h l r e t : ℝ) :
    63.89133247382543 * h + 232.26573920932482 * l + 5.3207547 * r -
      398.3686379201258 * e - 16.4389292 * t =
    floorCoeff * h + 232.26573920932482 * l + 5.3207547 * r +
      447.6854255201258 * (h / 10^139 - e) +
      16.4389292 * (0.0207588755618 * h + 3 * e - t) := by
  unfold floorCoeff
  ring

/-- Simultaneous optimum for the H, H / log N, and refund coefficients.
The second test is the endpoint l = h / 10^240. The first tests arbitrarily
small positive l / h. The final one lets r grow with h and l held fixed. -/
theorem feasible_iff (a b c : ℝ) :
    (∀ h l r e t s : ℝ, Constraints h l r e t s → a*h + b*l + c*r ≤ s) ↔
    a ≤ floorCoeff ∧ a * 10^240 + b ≤ floorCoeff * 10^240 + 232.26573920932482 ∧
      c ≤ 5.3207547 := by
  constructor
  · intro hall
    have test (h r : ℝ) (hh : 10^240 ≤ h) (hr : 0 ≤ r) :
        a*h + b + c*r ≤ floorCoeff*h + 232.26573920932482 + 5.3207547*r := by
      have hp : 0 < h := lt_of_lt_of_le (by norm_num) hh
      by_contra! hbad
      let s := ((a*h + b + c*r) + (floorCoeff*h + 232.26573920932482 + 5.3207547*r)) / 2
      have hle : a*h + b*1 + c*r ≤ s := by
        apply hall h 1 r (h / 10^139) (0.0207588755618*h + 3*(h / 10^139)) s
        refine ⟨hp, one_pos, by simpa using hh, hr, by positivity, le_rfl,
          by positivity, le_rfl, ?_⟩
        rw [decomposition]
        unfold s
        linarith only [hbad]
      unfold s at hle
      linarith only [hbad, hle]
    refine ⟨?_, by simpa using test (10^240) 0 le_rfl le_rfl, ?_⟩
    · by_contra! h
      let x := max (10^240) ((232.26573920932482 - b + 1) / (a - floorCoeff))
      have hx : 232.26573920932482 - b + 1 ≤ x * (a - floorCoeff) :=
        (div_le_iff₀ (sub_pos.mpr h)).mp (le_max_right _ _)
      linarith only [hx, test x 0 (le_max_left _ _) le_rfl]
    · by_contra! h
      let y := max 0 (((floorCoeff - a) * 10^240 + 232.26573920932482 - b + 1) /
        (c - 5.3207547))
      have hy : (floorCoeff - a) * 10^240 + 232.26573920932482 - b + 1 ≤
          y * (c - 5.3207547) :=
        (div_le_iff₀ (sub_pos.mpr h)).mp (le_max_right _ _)
      linarith only [hy, test (10^240) y le_rfl (le_max_left _ _)]
  · rintro ⟨ha, hb, hc⟩ h l r e t s ⟨_, hl, hcap, hr, _, he, _, ht, hs⟩
    rw [decomposition] at hs
    linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hcap),
      mul_le_mul_of_nonneg_right hb hl.le, mul_le_mul_of_nonneg_right hc hr, he, ht, hs]

theorem optimal (a : ℝ) :
    (∀ h l r e t s : ℝ, Constraints h l r e t s → a*h ≤ s) ↔ a ≤ floorCoeff := by
  constructor
  · intro hall
    exact ((feasible_iff a 0 0).mp (by simpa using hall)).1
  · intro ha h l r e t s hx
    obtain ⟨hh, hl, _, hr, _, he, _, ht, hs⟩ := hx
    rw [decomposition] at hs
    linarith only [mul_le_mul_of_nonneg_right ha hh.le, hl, hr, he, ht, hs]

theorem target_outside :
    ¬ (∀ h l r e t s : ℝ, Constraints h l r e t s → (R - 18 * 1.699998) * h ≤ s) := by
  rw [optimal]
  norm_num [R, floorCoeff]

variable {N : ℕ}

theorem realized (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Constraints (H N) (H N / Real.log N) (Third58.refund N) (totalErr N)
      (Base58.triples N) (sumAP N (small N ordinary) (Joint.combined N)) := by
  have hp := P13.hpos (above hn)
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  refine ⟨hp, div_pos hp hl, ?_, sum_nonneg fun _ _ => Nat.cast_nonneg _,
    Band55.total_nonneg N, Band55.small_error hn hb,
    sum_nonneg fun _ _ => Nat.cast_nonneg _, R71A10.explicit_sharp hn he, R70A06.sieve hn he⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 10^240)).mp
    (div_le_div_of_nonneg_left hp.le (by positivity) (K15.huge hn))

/-- No loss in the constant when both positive terms are kept. -/
theorem at_cap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    floorCoeff * H N + 232.26573920932482 * (H N / Real.log N) +
      5.3207547 * Third58.refund N < sumAP N (small N ordinary) (Joint.combined N) := by
  unfold floorCoeff
  linarith only [R73PooledSharperAudit.sharp_sum_lower_with_gains hn he,
    Band55.small_error hn hb]

theorem pooled_exact (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N ((R - floorCoeff) / 18) := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  linarith only [(optimal floorCoeff).mpr le_rfl _ _ _ _ _ _ (realized hn he hb)]

theorem pooled_eventual :
    ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.710906693427068031 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  obtain ⟨k,hk⟩ := pooled_exact hn he hb
  refine ⟨k, le_trans (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le) hk⟩
  norm_num [R, floorCoeff]

#print axioms decomposition
#print axioms feasible_iff
#print axioms optimal
#print axioms target_outside
#print axioms realized
#print axioms at_cap
#print axioms pooled_exact
#print axioms pooled_eventual
end Article169.R73Linear

