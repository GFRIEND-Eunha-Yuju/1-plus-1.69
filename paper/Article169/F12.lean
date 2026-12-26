import Article169.Thin

/-! A lower sieve on pool primes with one linear factor and a squared divisor test. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Classical
namespace Article169.F12
open Finset Sift Y15

/-- An explicit tapered alternating test, normalized for positive D. -/
def taper (D : ℕ) (s : Finset ℕ) : ℚ :=
  (-1 : ℚ)^s.card * ((D : ℚ) + 1 - modulus s) / D

/-- Group the signed contributions by their actual modulus. -/
def coeff (z D : ℕ) (w : Finset ℕ → ℚ) (d : ℕ) : ℚ :=
  ∑ s ∈ family z D, ∑ t ∈ family z D,
    let b := Nat.lcm (modulus s) (modulus t)
    w s * w t * ((if b = d then 1 else 0) -
      ∑ q ∈ primes z, if Nat.lcm q b = d then 1 else 0)

def hits (z m : ℕ) := ((primes z).filter fun q => q ∣ m).card

noncomputable section
variable {z D N : ℕ} {w : Finset ℕ → ℚ}

def hit (d m : ℕ) : ℝ := if d ∣ m then 1 else 0

def test (z D : ℕ) (w : Finset ℕ → ℚ) (m : ℕ) :=
  ∑ s ∈ family z D, (w s : ℝ) * hit (modulus s) m

/-- The ungrouped quadratic form uses only progression counts at LCM moduli. -/
def form (N z D : ℕ) (w : Finset ℕ → ℚ) : ℝ :=
  ∑ s ∈ family z D, ∑ t ∈ family z D,
    let b := Nat.lcm (modulus s) (modulus t)
    (w s : ℝ) * w t * (ap N (fun _ => 1) b -
      ∑ q ∈ primes z, ap N (fun _ => 1) (Nat.lcm q b))

theorem taper_unit (hD : 1 ≤ D) : taper D ∅ = 1 := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  simp [taper, modulus, hd]

/-- Every nonempty divisor test vanishes when the complement has no small hit. -/
theorem pointwise (z m : ℕ) (hD : 1 ≤ D) (hw : w ∅ = 1) :
    (1 - (hits z m : ℝ)) * (test z D w m)^2 ≤ indicator (primes z) m := by
  by_cases h : ∀ q ∈ primes z, ¬q ∣ m
  · have hz : hits z m = 0 := by
      rw [hits, card_eq_zero, filter_eq_empty_iff]
      exact h
    have he : ∅ ∈ family z D := mem_family.mpr
      ⟨empty_subset _, by simpa [modulus] using hD⟩
    have ht : test z D w m = 1 := by
      rw [test, sum_eq_single_of_mem ∅ he]
      · simp [hw, hit, modulus]
      intro s hs hn
      obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr hn
      have hd : ¬ modulus s ∣ m :=
        fun hd => h q (allowed hs hq) (dvd_trans (dvd_prod_of_mem (fun x : ℕ => x) hq) hd)
      simp [hit,hd]
    rw [indicator, ite_eq_left h, hz, ht]
    norm_num
  rw [indicator, ite_eq_right h]
  push Not at h
  obtain ⟨q,hq,hd⟩ := h
  have hk : 1 ≤ hits z m := card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,hd⟩⟩
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hk)) (sq_nonneg _)

private theorem hit_lcm (a b m : ℕ) :
    hit (Nat.lcm a b) m = hit a m * hit b m := by
  by_cases h : a ∣ m <;> simp [hit, Nat.lcm_dvd_iff,h]

private theorem count_eq (N d : ℕ) :
    ap N (fun _ => 1) d = ∑ p ∈ pool N, hit d (N-p) := by
  unfold ap
  refine sum_congr rfl fun p hp => ?_
  have h := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  simp only [hit, Q10.dvd_sub_iff_modEq h.le]

private theorem entry (N z b : ℕ) :
    ap N (fun _ => 1) b - (∑ q ∈ primes z, ap N (fun _ => 1) (Nat.lcm q b)) =
      ∑ p ∈ pool N, (1 - (hits z (N-p) : ℝ)) * hit b (N-p) := by
  simp only [count_eq,hit_lcm]
  rw [sum_comm (s := primes z), ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_mul,sub_mul,one_mul,hits,← sum_boole]
  rfl

/-- The signed form counts the polynomial on the original pool exactly. -/
theorem form_eq (N z D : ℕ) (w : Finset ℕ → ℚ) :
    form N z D w = ∑ p ∈ pool N, (1 - (hits z (N-p) : ℝ)) * (test z D w (N-p))^2 := by
  simp only [form, entry, mul_sum, hit_lcm]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [test, sq, sum_mul, mul_sum]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

/-- A finite lower bound for the number of pool primes surviving any strict cutoff. -/
theorem base_lower (N z : ℕ) (hD : 1 ≤ D) (hw : w ∅ = 1) :
    form N z D w ≤ ((K05.base N z).card : ℝ) := by
  rw [form_eq,K05.base,← sum_boole]
  exact sum_le_sum fun p _ => pointwise z (N-p) hD hw

/-- Subtract one because the small-prime cutoff is strict. -/
def level (z D : ℕ) := max 1 (z-1) * D^2

theorem support {s t : Finset ℕ} (hs : s ∈ family z D) (ht : t ∈ family z D) :
    let b := Nat.lcm (modulus s) (modulus t)
    b ∈ Icc 1 (level z D) ∧ ∀ q ∈ primes z, Nat.lcm q b ∈ Icc 1 (level z D) := by
  have pos {u : Finset ℕ} (hu : u ∈ family z D) : 0 < modulus u :=
    prod_pos fun p hp => (all_prime hu hp).pos
  have hb := Nat.lcm_pos (pos hs) (pos ht)
  have hl : Nat.lcm (modulus s) (modulus t) ≤ D^2 := by
    rw [sq]
    exact (Nat.lcm_le_mul (pos hs) (pos ht)).trans
      (Nat.mul_le_mul (mem_family.mp hs).2 (mem_family.mp ht).2)
  refine ⟨mem_Icc.mpr ⟨hb,hl.trans (Nat.le_mul_of_pos_left _ (by omega))⟩, ?_⟩
  intro q hq
  obtain ⟨hqz,hp⟩ := mem_filter.mp hq
  have hz := mem_range.mp hqz
  exact mem_Icc.mpr ⟨Nat.lcm_pos hp.pos hb,
    (Nat.lcm_le_mul hp.pos hb).trans (Nat.mul_le_mul (by omega) hl)⟩

/-- The grouped coefficients vanish outside the stated level. -/
theorem coeff_zero {d : ℕ} (h : d ∉ Icc 1 (level z D)) : coeff z D w d = 0 := by
  unfold coeff
  refine sum_eq_zero fun s hs => sum_eq_zero fun t ht => ?_
  obtain ⟨hb,hq⟩ := support hs ht
  have ne {a : ℕ} (ha : a ∈ Icc 1 (level z D)) : a ≠ d := fun he => h (he ▸ ha)
  dsimp only
  rw [ite_eq_right (ne hb), sum_eq_zero (fun q hq' => ite_eq_right (ne (hq q hq')))]
  ring

/-- Grouping makes one call to the progression count for each modulus. -/
theorem grouped (N z D : ℕ) (w : Finset ℕ → ℚ) :
    (∑ d ∈ Icc 1 (level z D), (coeff z D w d : ℝ) * ap N (fun _ => 1) d) =
      form N z D w := by
  simp only [coeff, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, apply_ite Rat.cast,
    Rat.cast_one, Rat.cast_zero, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hb,hq⟩ := support hs ht
  simp only [mul_assoc, ← mul_sum, sub_mul, sum_mul, sum_sub_distrib]
  rw [sum_comm (s := Icc 1 (level z D)) (t := primes z)]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, ite_eq_left hb]
  congr 3
  refine sum_congr rfl fun q h => ?_
  rw [ite_eq_left (hq q h)]

/-- At the ordinary cutoff the test may run through N^0.205 below level N^0.498. -/
theorem ordinary_level (hn : 0 < N) (hd : (D : ℝ) ≤ (N : ℝ) ^ (205/1000 : ℝ)) :
    (level (Cut.low N) D : ℝ) ≤ (N : ℝ) ^ (498/1000 : ℝ) := by
  have hp : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hx := Real.one_le_rpow hp (show 0 ≤ ordinary by norm_num [ordinary])
  have hz : 1 ≤ Cut.low N := by
    unfold Cut.low Cut.z
    exact Nat.ceil_pos.mpr (zero_lt_one.trans_le hx)
  have hcut : (↑(max 1 (Cut.low N - 1)) : ℝ) ≤ (N : ℝ) ^ ordinary := by
    rw [Nat.cast_max, Nat.cast_sub hz, Nat.cast_one, max_le_iff]
    refine ⟨hx,?_⟩
    unfold Cut.low Cut.z
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ)^ordinary by positivity)]
  rw [level, Nat.cast_mul, sq, Nat.cast_mul]
  refine (mul_le_mul hcut (mul_self_le_mul_self (Nat.cast_nonneg D) hd)
    (by positivity) (by positivity)).trans ?_
  have hp' : (0 : ℝ) < N := by exact_mod_cast hn
  rw [← Real.rpow_add hp', ← Real.rpow_add hp']
  exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [ordinary])

/-- A sufficient AP estimate for the pooled sieve, retaining the exact debit. -/
theorem pooled {er : ℝ} (hn : threshold ≤ N) (hD : 1 ≤ D) (hw : w ∅ = 1)
    (h : (R - 18*er)*H N ≤ 18 * form N (Cut.low N) D w - Credit.debit N) :
    Joint.Pooled N er := by
  rw [Joint.pooled_iff N er 0, ← euler, Net.exact, R55.small_eq hn, K05.sumAP_eq_base]
  exact h.trans (sub_le_sub (mul_le_mul_of_nonneg_left (base_lower N _ hD hw)
    (by norm_num)) le_rfl)

end
end Article169.F12
