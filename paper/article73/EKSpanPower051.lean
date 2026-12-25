import EKBlockTransfer051
import RayAbscissa051

/-! Positive W coefficients at infinity on the actual joint Maaß block.
Row exponents need not agree. Only the exponent, not the norm constant,
is made uniform on the block. No hypothesis on the negative modes is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups
open Audit236
open Review200.PrintedRaw (poly)
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
open Calibration.GammaRay

variable {T F : Maa} {s t : Finset ℕ} {x M N : ℝ} {r : ℤ → ℂ}

/-- Bare W coefficients, at positive frequencies only. -/
def PosPowerAt (M : ℝ) (r : ℤ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 0 < n → ‖r (n : ℤ)‖ ≤ C * (n : ℝ) ^ M

def PosPower (r : ℤ → ℂ) : Prop := ∃ M : ℝ, PosPowerAt M r

theorem PosPowerAt.mono (h : PosPowerAt M r) (hMN : M ≤ N) : PosPowerAt N r := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, fun n hn ↦ (hC n hn).trans ?_⟩
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  exact mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le hn1 hMN)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (abs_nonneg C)

private theorem rows_common_power {U : Maa} (h : ∀ i ∈ s, PosPower (U.rhoW i 1)) :
    ∃ M : ℝ, ∀ i ∈ s, PosPowerAt M (U.rhoW i 1) := by
  choose m hm using fun i : ↥s ↦ (show ∃ a : ℝ, PosPowerAt a (U.rhoW i.val 1) from
    h i.val i.property)
  obtain ⟨M, hM⟩ := (Set.finite_range m).bddAbove
  exact ⟨M, fun i hi ↦ (hm ⟨i, hi⟩).mono (hM (Set.mem_range_self _))⟩

/-- At a fixed exponent, construct one bounded expansion by induction on actual functions.
This direction does not require positivity of the spectral parameter. -/
theorem span_expansion_power (hs : Full T x s) (ht : Full F x t)
    (et : Expansion T 1) (ef : Expansion F 1)
    (hT : ∀ i ∈ s, PosPowerAt M (T.rhoW i 1)) (hF : ∀ i ∈ t, PosPowerAt M (F.rhoW i 1))
    {g : ℍ → ℂ} (hg : g ∈ space T F s t) :
    ∃ a : ℤ → ℂ, Sym150 x a g ∧ PosPowerAt M a := by
  unfold space at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    rcases hg with (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨_, ?_, hT i.val i.property⟩
      rw [← (hs _).mp i.property]
      simpa only [one_smul] using et i.val
    · refine ⟨_, ?_, hF i.val i.property⟩
      rw [← (ht _).mp i.property]
      simpa only [one_smul] using ef i.val
  | zero =>
    refine ⟨0, ?_, 0, by simp⟩
    intro y hy z
    simp [poly, mode150]
  | add _ _ _ _ hu hv =>
    obtain ⟨a, ha, C, hC⟩ := hu
    obtain ⟨b, hb, D, hD⟩ := hv
    refine ⟨a + b, ?_, C + D, fun n hn ↦ ?_⟩
    · intro y hy z
      have e (m : ℤ) : mode150 x (a+b) y m = mode150 x a y m + mode150 x b y m := by
        by_cases hm : m = 0 <;> simp [mode150, hm, add_mul]
      simpa only [poly, zero_add, e, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        using (ha y hy z).add (hb y hy z)
    · rw [Pi.add_apply, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hC n hn) (hD n hn))
  | smul c _ _ hu =>
    obtain ⟨a, ha, C, hC⟩ := hu
    refine ⟨c • a, ?_, ‖c‖ * C, fun n hn ↦ ?_⟩
    · intro y hy z
      have e (m : ℤ) : mode150 x (c • a) y m = c * mode150 x a y m := by
        by_cases hm : m = 0 <;> simp [mode150, hm, mul_assoc]
      simpa only [poly, zero_add, e, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
        using (ha y hy z).const_mul c
    · rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC n hn) (norm_nonneg c)

/-- Preserve an externally specified common exponent; the constant for `g` can be
chosen before the expansion `r` is supplied. -/
theorem span_power_at (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (et : Expansion T 1) (ef : Expansion F 1)
    (hT : ∀ i ∈ s, PosPowerAt M (T.rhoW i 1)) (hF : ∀ i ∈ t, PosPowerAt M (F.rhoW i 1))
    (g : space T F s t) :
    ∃ C : ℝ, ∀ r : ℤ → ℂ, Sym150 x r g.val →
      ∀ n : ℕ, 0 < n → ‖r (n : ℤ)‖ ≤ C * (n : ℝ) ^ M := by
  obtain ⟨a, ha, C, hC⟩ := span_expansion_power hs ht et ef hT hF g.property
  refine ⟨C, fun r hr n hn ↦ ?_⟩
  rw [sym_unique hx (show (n : ℤ) ≠ 0 by positivity) hr ha]
  exact hC n hn

/-- One exponent for both finite fibres, one constant per actual function, valid for
*every* symmetric expansion of that function. No comparison is made at mode zero. -/
theorem span_power_uniform (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (et : Expansion T 1) (ef : Expansion F 1)
    (hT : ∀ i ∈ s, PosPower (T.rhoW i 1)) (hF : ∀ i ∈ t, PosPower (F.rhoW i 1)) :
    ∃ M : ℝ, ∀ g : space T F s t, ∃ C : ℝ, ∀ r : ℤ → ℂ, Sym150 x r g.val →
      ∀ n : ℕ, 0 < n → ‖r (n : ℤ)‖ ≤ C * (n : ℝ) ^ M := by
  obtain ⟨A, hA⟩ := rows_common_power hT
  obtain ⟨B, hB⟩ := rows_common_power hF
  exact ⟨max A B, span_power_at hx hs ht et ef
    (fun i hi ↦ (hA i hi).mono (le_max_left A B))
    (fun i hi ↦ (hB i hi).mono (le_max_right A B))⟩

/-- Block-local row bounds suffice. -/
theorem span_power_of_rows (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (et : Expansion T 1) (ef : Expansion F 1)
    (hT : ∀ i ∈ s, PosPower (T.rhoW i 1)) (hF : ∀ i ∈ t, PosPower (F.rhoW i 1))
    (g : space T F s t) (r : ℤ → ℂ) (hr : Sym150 x r g.val) : PosPower r := by
  obtain ⟨M, hM⟩ := span_power_uniform hx hs ht et ef hT hF
  obtain ⟨C, hC⟩ := hM g
  exact ⟨M, C, hC r hr⟩

/-- All-row interface, in the order of the quantifiers of `Separation`. -/
theorem span_power (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (et : Expansion T 1) (ef : Expansion F 1)
    (hT : ∀ i, PosPower (T.rhoW i 1)) (hF : ∀ i, PosPower (F.rhoW i 1))
    (g : space T F s t) (r : ℤ → ℂ) (hr : Sym150 x r g.val) : PosPower r :=
  span_power_of_rows hx hs ht et ef (fun i _ ↦ hT i) (fun i _ ↦ hF i) g r hr

/-- The literal K coefficient of `chart_of_sym_neg_zero`, including the factor two. -/
theorem PosPowerAt.chart (h : PosPowerAt M r) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 →
      ‖2 * (Real.sqrt (n : ℝ) : ℂ) * r (n : ℤ)‖ ≤ C * (n : ℝ) ^ (M + 1/2) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨2 * C, fun n hn ↦ ?_⟩
  have hn' := Nat.pos_of_ne_zero hn
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, Real.rpow_add hp]
  exact (mul_le_mul_of_nonneg_left (hC n hn') (by positivity :
    0 ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2))).trans_eq (by ring)

/-- Positive frequency, either ray. The abscissa variable is not the eigenvalue. -/
theorem PosPowerAt.twists (h : PosPowerAt M r) (q : ℕ) {y : ℝ} (hy : M + 1 < y) :
    LSeriesSummable (a q 1 1 (fun n ↦ 2 * (Real.sqrt (n : ℝ) : ℂ) * r (n : ℤ))) y ∧
    LSeriesSummable (a q (-1) 1 (fun n ↦ 2 * (Real.sqrt (n : ℝ) : ℂ) * r (n : ℤ))) y :=
  RaySum.twists_of_raw q 1 h.chart hy

#print axioms PosPowerAt.mono
#print axioms span_expansion_power
#print axioms span_power_at
#print axioms span_power_uniform
#print axioms span_power_of_rows
#print axioms span_power
#print axioms PosPowerAt.chart
#print axioms PosPowerAt.twists

end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
