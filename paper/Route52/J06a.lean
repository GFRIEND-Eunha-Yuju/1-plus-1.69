import Article169

/-! A closed four-coordinate cell for the marked sieve.
Indices start at one. Each prefix stops strictly before the tested index. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Article169.J06a
open Finset Real

def indices : Finset ℕ := Icc 1 4
def I : Finset ℕ := {1, 4}
def b : ℝ := 0.20985
def B : ℝ := 0.21065
def L : ℝ := 0.604915

/-- The four constraints with a safety margin of one hundred-thousandth. -/
def level (lo hi : ℝ) : ℝ :=
  min (min ((1 + lo) / 2) (121 / 128 - 3 * hi / 2))
    (min (105 / 128 - hi) ((32 - 34 * hi) / 39)) - 1 / 100000

/-- Closed intervals include every boundary point of the given grid cell. -/
structure Cell (x : ℕ → ℝ) : Prop where
  first : x 1 ∈ Set.Icc (159850 / 1000000) (160150 / 1000000)
  second : x 2 ∈ Set.Icc (154750 / 1000000) (155050 / 1000000)
  third : x 3 ∈ Set.Icc (87000 / 1000000) (87033 / 1000000)
  fourth : x 4 ∈ Set.Icc (50000 / 1000000) (50500 / 1000000)

theorem level_eq : level b B = L := by
  norm_num [level, b, B, L, min_def]

/-- The first branch is active on the envelope of the cell. -/
theorem active : L + 1 / 100000 = (1 + b) / 2 ∧
    (1 + b) / 2 < 121 / 128 - 3 * B / 2 ∧
    (1 + b) / 2 < 105 / 128 - B ∧ (1 + b) / 2 < (32 - 34 * B) / 39 := by
  norm_num [L, b, B]

variable {x : ℕ → ℝ} {j : ℕ}

theorem ordered (h : Cell x) : 0 < x 4 ∧ x 4 < x 3 ∧ x 3 < x 2 ∧ x 2 < x 1 := by
  obtain ⟨⟨h1, _⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩, ⟨h4, h4'⟩⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem selected (h : Cell x) : (∑ i ∈ I, x i) ∈ Set.Icc b B := by
  obtain ⟨hl, hu⟩ := h.first
  obtain ⟨hl', hu'⟩ := h.fourth
  norm_num [I, Set.mem_Icc, b, B]
  constructor <;> linarith

/-- The same level is valid using the actual selected sum at both endpoints. -/
theorem level_safe (h : Cell x) :
    L ≤ level (∑ i ∈ I, x i) (∑ i ∈ I, x i) := by
  obtain ⟨hl, hu⟩ := selected h
  rw [← level_eq]
  unfold level
  gcongr

/-- All ordinary and complementary tests, including both selected indices. -/
theorem prefix_bounds (h : Cell x) (hj : j ∈ indices) :
    (∑ i ∈ Ico 1 j, x i) + 2 * x j ≤ 0.503233 ∧
    B + (∑ i ∈ Ico 1 j \ I, x i) + 2 * x j ≤ 0.553733 := by
  have h1 := h.first.2
  have h2 := h.second.2
  have h3 := h.third.2
  have h4 := h.fourth.2
  obtain ⟨hl, hu⟩ := mem_Icc.mp hj
  interval_cases j
  · rw [show Ico 1 1 \ I = ∅ by decide, show Ico 1 1 = (∅ : Finset ℕ) by decide]
    norm_num [B]
    constructor <;> linarith
  · rw [show Ico 1 2 \ I = ∅ by decide, show Ico 1 2 = ({1} : Finset ℕ) by decide]
    norm_num [B]
    constructor <;> linarith
  · rw [show Ico 1 3 \ I = {2} by decide, show Ico 1 3 = ({1,2} : Finset ℕ) by decide]
    norm_num [B]
    constructor <;> linarith
  · rw [show Ico 1 4 \ I = {2,3} by decide, show Ico 1 4 = ({1,2,3} : Finset ℕ) by decide]
    norm_num [B]
    constructor <;> linarith

theorem prefix_lt (h : Cell x) (hj : j ∈ indices) :
    (∑ i ∈ Ico 1 j, x i) + 2 * x j < L ∧
    B + (∑ i ∈ Ico 1 j \ I, x i) + 2 * x j < L := by
  obtain ⟨hp, hc⟩ := prefix_bounds h hj
  exact ⟨hp.trans_lt (by norm_num [L]), hc.trans_lt (by norm_num [L])⟩

/-- The last mark occurs once in the full sum and twice more in the final test. -/
theorem full_bounds (h : Cell x) :
    (∑ i ∈ indices, x i) + 2 * x 4 ∈ Set.Icc 0.551600 0.553733 := by
  obtain ⟨⟨hl1, hu1⟩, ⟨hl2, hu2⟩, ⟨hl3, hu3⟩, ⟨hl4, hu4⟩⟩ := h
  rw [show indices = {1,2,3,4} by decide]
  norm_num [Set.mem_Icc]
  constructor <;> linarith

theorem full_test (h : Cell x) :
    (1 : ℝ) / 2 < (∑ i ∈ indices, x i) + 2 * x 4 ∧
    (∑ i ∈ indices, x i) + 2 * x 4 < L := by
  obtain ⟨hl, hu⟩ := full_bounds h
  exact ⟨lt_of_lt_of_le (by norm_num) hl, hu.trans_lt (by norm_num [L])⟩

/-- Both endpoints of the selected sum and the final exponent are attained. -/
theorem corners :
    (∃ x, Cell x ∧ (∑ i ∈ I, x i) = b ∧ (∑ i ∈ indices, x i) + 2 * x 4 = 0.551600) ∧
    (∃ x, Cell x ∧ (∑ i ∈ I, x i) = B ∧ (∑ i ∈ indices, x i) + 2 * x 4 = 0.553733) := by
  let lo : ℕ → ℝ := fun i =>
    if i = 1 then 0.159850 else if i = 2 then 0.154750 else if i = 3 then 0.087 else 0.050
  let hi : ℕ → ℝ := fun i =>
    if i = 1 then 0.160150 else if i = 2 then 0.155050 else if i = 3 then 0.087033 else 0.050500
  have hl : Cell lo := by constructor <;> norm_num [lo, Set.mem_Icc]
  have hu : Cell hi := by constructor <;> norm_num [hi, Set.mem_Icc]
  refine ⟨⟨lo, hl, ?_⟩, ⟨hi, hu, ?_⟩⟩ <;>
    norm_num [show indices = {1,2,3,4} by decide, I, lo, hi, b, B]

/-- Including the tested index in the prefix would fail precisely at index two. -/
theorem inclusive_prefix_iff (h : Cell x) (hj : j ∈ indices) :
    (∑ i ∈ Icc 1 j, x i) + 2 * x j < L ↔ j ≠ 2 := by
  obtain ⟨⟨hl1, hu1⟩, ⟨hl2, hu2⟩, ⟨_, hu3⟩, ⟨_, hu4⟩⟩ := h
  obtain ⟨hl, hu⟩ := mem_Icc.mp hj
  interval_cases j
  · rw [show Icc 1 1 = ({1} : Finset ℕ) by decide]
    norm_num [L]
    linarith
  · rw [show Icc 1 2 = ({1,2} : Finset ℕ) by decide]
    norm_num [L]
    linarith
  · rw [show Icc 1 3 = ({1,2,3} : Finset ℕ) by decide]
    norm_num [L]
    linarith
  · rw [show Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide]
    norm_num [L]
    linarith

/-- Normalized logarithms of the four positive factors at scale X. -/
def exponents (X : ℝ) (p : ℕ → ℝ) (i : ℕ) := log (p i) / log X

variable {X : ℝ} {p : ℕ → ℝ}

/-- Every real point of the cell gives factors by exponentiation at any scale above one. -/
theorem power_cell (hX : 1 < X) (h : Cell x) :
    Cell (exponents X (fun i => X ^ x i)) := by
  have he : exponents X (fun i => X ^ x i) = x := by
    funext i
    rw [exponents, log_rpow (zero_lt_one.trans hX), mul_div_cancel_right₀ _ (log_pos hX).ne']
  rwa [he]

private theorem recover (hX : 1 < X) (hp : ∀ i ∈ indices, 0 < p i) (hj : j ∈ indices) :
    X ^ exponents X p j = p j := by
  rw [exponents, rpow_def_of_pos (zero_lt_one.trans hX), mul_comm,
    div_mul_cancel₀ _ (log_pos hX).ne', exp_log (hp j hj)]

private theorem recover_prod (hX : 1 < X) (hp : ∀ i ∈ indices, 0 < p i)
    {s : Finset ℕ} (hs : s ⊆ indices) :
    X ^ (∑ i ∈ s, exponents X p i) = ∏ i ∈ s, p i := by
  rw [rpow_sum_of_pos (zero_lt_one.trans hX)]
  exact prod_congr rfl fun _ hi => recover hX hp (hs hi)

private theorem recover_sq (hX : 1 < X) (hp : ∀ i ∈ indices, 0 < p i)
    (hj : j ∈ indices) : X ^ (2 * exponents X p j) = p j ^ 2 := by
  rw [two_mul, rpow_add (zero_lt_one.trans hX), recover hX hp hj, sq]

/-- The product of the first and fourth marks stays between the two cutoffs. -/
theorem selected_product (hX : 1 < X) (hp : ∀ i ∈ indices, 0 < p i)
    (h : Cell (exponents X p)) :
    (∏ i ∈ I, p i) ∈ Set.Icc (X ^ b) (X ^ B) := by
  obtain ⟨hl, hu⟩ := selected h
  rw [← recover_prod hX hp (show I ⊆ indices by decide)]
  exact ⟨rpow_le_rpow_of_exponent_le hX.le hl, rpow_le_rpow_of_exponent_le hX.le hu⟩

/-- Both prefix products are strictly below the level for every tested mark. -/
theorem prefix_products (hX : 1 < X) (hp : ∀ i ∈ indices, 0 < p i)
    (h : Cell (exponents X p)) (hj : j ∈ indices) :
    (∏ i ∈ Ico 1 j, p i) * p j ^ 2 < X ^ L ∧
    X ^ B * (∏ i ∈ Ico 1 j \ I, p i) * p j ^ 2 < X ^ L := by
  have hs : Ico 1 j ⊆ indices := by
    intro i hi
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    exact mem_Icc.mpr ⟨hl, hu.le.trans (mem_Icc.mp hj).2⟩
  have hc : Ico 1 j \ I ⊆ indices := sdiff_subset.trans hs
  have h0 := zero_lt_one.trans hX
  obtain ⟨ha, hb⟩ := prefix_lt h hj
  rw [← recover_prod hX hp hs, ← recover_prod hX hp hc, ← recover_sq hX hp hj,
    ← rpow_add h0, ← rpow_add h0, ← rpow_add h0]
  exact ⟨rpow_lt_rpow_of_exponent_lt hX ha, rpow_lt_rpow_of_exponent_lt hX hb⟩

/-- The final product exceeds the square-root level throughout the cell. -/
theorem full_product (hX : 1 < X) (hp : ∀ i ∈ indices, 0 < p i)
    (h : Cell (exponents X p)) :
    X ^ (1 / 2 : ℝ) < (∏ i ∈ indices, p i) * p 4 ^ 2 ∧
    (∏ i ∈ indices, p i) * p 4 ^ 2 < X ^ L := by
  have h4 : 4 ∈ indices := by decide
  obtain ⟨hl, hu⟩ := full_test h
  rw [← recover_prod hX hp (Subset.refl indices), ← recover_sq hX hp h4,
    ← rpow_add (zero_lt_one.trans hX)]
  exact ⟨rpow_lt_rpow_of_exponent_lt hX hl, rpow_lt_rpow_of_exponent_lt hX hu⟩

end Article169.J06a
