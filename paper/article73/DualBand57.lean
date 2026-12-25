import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! R57_Chain §3: complex finite duality followed by the common radial lower bound.
For an arbitrary real `D`, `hCS` does not test its sign on the empty set.
`weighted_iff` isolates the exact obstruction; `weighted_band` uses the actual
nonnegative cost of (1), including empty spectral and frequency sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped ComplexConjugate
namespace GoldbachBelowTwo.Hydra051.DualBand57

variable {s : Finset ℕ} {L R : ℕ → ℂ} {H θ : ℕ → ℝ} {c X D : ℝ}

/-- The finite pairing is bilinear: insert the conjugate in the test vector. -/
theorem dual
    (hCS : ∀ b : ℕ → ℂ, ‖∑ i ∈ s, b i * L i‖ ^ 2 ≤ D * (∑ i ∈ s, ‖b i‖ ^ 2)) :
    ∑ i ∈ s, ‖L i‖ ^ 2 ≤ max D 0 := by
  let S := ∑ i ∈ s, ‖L i‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair : ∑ i ∈ s, conj (L i) * L i = (S : ℂ) := by
    unfold S
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hb := hCS (fun i => conj (L i))
  simp only [hpair, Complex.norm_of_nonneg hS, Complex.norm_conj] at hb
  change S ^ 2 ≤ D * S at hb
  rcases hS.eq_or_lt with hz | hp
  · exact hz.ge.trans (le_max_right D 0)
  · rw [pow_two] at hb
    exact (le_of_mul_le_mul_right hb hp).trans (le_max_left D 0)

/-- A nonempty set detects the sign even if every `L i` is zero. -/
theorem nonneg_or_empty
    (hCS : ∀ b : ℕ → ℂ, ‖∑ i ∈ s, b i * L i‖ ^ 2 ≤ D * (∑ i ∈ s, ‖b i‖ ^ 2)) :
    0 ≤ D ∨ s = ∅ := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact Or.inr hs
  · have hp : 0 < ∑ _i ∈ s, ‖(1 : ℂ)‖ ^ 2 := Finset.sum_pos (fun _ _ => by simp) hs
    exact Or.inl (nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (hCS fun _ => 1)) hp)

/-- No sign hypothesis on the order, and no nonemptiness hypothesis. -/
theorem weighted
    (hL : ∀ i ∈ s, L i = (H i : ℂ) * R i)
    (hH : ∀ i ∈ s, c * X ^ (θ i) ≤ H i) (hc : 0 < c) (hX : 1 ≤ X)
    (hCS : ∀ b : ℕ → ℂ, ‖∑ i ∈ s, b i * L i‖ ^ 2 ≤ D * (∑ i ∈ s, ‖b i‖ ^ 2)) :
    ∑ i ∈ s, X ^ (2 * θ i) * ‖R i‖ ^ 2 ≤ max D 0 / c ^ 2 := by
  have hx := zero_lt_one.trans_le hX
  apply (le_div_iff₀ (pow_pos hc 2)).mpr
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (dual hCS)
  intro i hi
  have hlo := mul_nonneg hc.le (Real.rpow_nonneg hx.le (θ i))
  rw [hL i hi, norm_mul, Complex.norm_of_nonneg (hlo.trans (hH i hi)), mul_pow]
  calc
    _ = (c * X ^ (θ i)) ^ 2 * ‖R i‖ ^ 2 := by
      rw [two_mul, Real.rpow_add hx]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlo (hH i hi) 2) (sq_nonneg _)

/-- The requested untruncated bound holds exactly when the cost is nonnegative. -/
theorem weighted_iff
    (hL : ∀ i ∈ s, L i = (H i : ℂ) * R i)
    (hH : ∀ i ∈ s, c * X ^ (θ i) ≤ H i) (hc : 0 < c) (hX : 1 ≤ X)
    (hCS : ∀ b : ℕ → ℂ, ‖∑ i ∈ s, b i * L i‖ ^ 2 ≤ D * (∑ i ∈ s, ‖b i‖ ^ 2)) :
    (∑ i ∈ s, X ^ (2 * θ i) * ‖R i‖ ^ 2 ≤ D / c ^ 2) ↔ 0 ≤ D := by
  constructor
  · intro h
    have hs : 0 ≤ ∑ i ∈ s, X ^ (2 * θ i) * ‖R i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hX) _) (sq_nonneg _)
    exact (mul_nonneg hs (sq_nonneg c)).trans ((le_div_iff₀ (pow_pos hc 2)).mp h)
  · intro hD
    simpa only [max_eq_left hD] using weighted hL hH hc hX hCS

/-- `s = ∅`, `c = X = 1`, `D = -1` refutes the statement with unrestricted real cost. -/
theorem empty_counterexample (L R : ℕ → ℂ) (H θ : ℕ → ℝ) :
    (∀ i ∈ (∅ : Finset ℕ), L i = (H i : ℂ) * R i) ∧
    (∀ i ∈ (∅ : Finset ℕ), 1 * (1 : ℝ) ^ (θ i) ≤ H i) ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
    (∀ b : ℕ → ℂ, ‖∑ i ∈ (∅ : Finset ℕ), b i * L i‖ ^ 2 ≤
      -1 * (∑ i ∈ (∅ : Finset ℕ), ‖b i‖ ^ 2)) ∧
    ¬ (∑ i ∈ (∅ : Finset ℕ), (1 : ℝ) ^ (2 * θ i) * ‖R i‖ ^ 2 ≤ -1 / (1 : ℝ) ^ 2) := by
  simp

private theorem band_const (M A : ℝ) :
    M * (Real.log 2 * A) / (Real.log 2 ^ 2 * Real.exp (-5 / 2) / 2) ^ 2 =
      4 * Real.exp 5 / Real.log 2 ^ 3 * M * A := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.exp (-5 / 2) ^ 2 = (Real.exp 5)⁻¹ := by
    rw [pow_two, ← Real.exp_add, show (-5 / 2 : ℝ) + -5 / 2 = -5 by norm_num, Real.exp_neg]
  rw [div_pow, mul_pow (Real.log 2 ^ 2), he]
  field_simp
  ring

/-- R57_Chain (1), `N = 2^j/2`. The radial hypothesis has the multiplication order
of `KLower57.H_lower`; positivity of the cost is internal, including when `a = 0`. -/
theorem weighted_band {q j : ℕ} {t : Finset ℕ} {a : ℕ → ℂ}
    (hL : ∀ i ∈ s, L i = (H i : ℂ) * R i)
    (hH : ∀ i ∈ s, Real.log 2 ^ 2 * Real.exp (-5 / 2) * X ^ (θ i) / 2 ≤ H i)
    (hX : 1 ≤ X)
    (hCS : ∀ b : ℕ → ℂ, ‖∑ i ∈ s, b i * L i‖ ^ 2 ≤
      ((1 + 4 * Real.pi ^ 2 * ((2 : ℝ) ^ j / 2) * X / (q : ℝ)) *
        (Real.log 2 * ∑ n ∈ t, ‖a n‖ ^ 2)) * (∑ i ∈ s, ‖b i‖ ^ 2)) :
    ∑ i ∈ s, X ^ (2 * θ i) * ‖R i‖ ^ 2 ≤
      4 * Real.exp 5 / Real.log 2 ^ 3 *
        (1 + 4 * Real.pi ^ 2 * ((2 : ℝ) ^ j / 2) * X / (q : ℝ)) * (∑ n ∈ t, ‖a n‖ ^ 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0 < X := zero_lt_one.trans_le hX
  have ha : 0 ≤ ∑ n ∈ t, ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 < Real.log 2 ^ 2 * Real.exp (-5 / 2) / 2 := by positivity
  have hrad : ∀ i ∈ s, Real.log 2 ^ 2 * Real.exp (-5 / 2) / 2 * X ^ (θ i) ≤ H i := by
    intro i hi
    rw [div_mul_eq_mul_div]
    exact hH i hi
  exact ((weighted_iff hL hrad hc hX hCS).mpr (by positivity)).trans_eq (band_const _ _)

#print axioms dual
#print axioms nonneg_or_empty
#print axioms weighted
#print axioms weighted_iff
#print axioms empty_counterexample
#print axioms weighted_band
end GoldbachBelowTwo.Hydra051.DualBand57
