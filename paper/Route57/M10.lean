import Route57.Anchor57

/-! Endpoint charges for pairs with an anchor of label zero.
Truncating the available sieve parameter at three keeps the upper
Buchstab function on its explicit initial interval. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Article169.BM10
open Finset Sift Tables GoldbachBelowTwo.Sieve
variable {N : ℕ}

private def parameter (i : ℕ) : ℚ :=
  min 3 ((0.394899 - edges.getD (i+1) 0) * 11.49)

/-- The endpoint factor with the finite sieve allowance. -/
def cap (i : ℕ) : ℚ := 3.562588 / parameter i + 1/10^6

private theorem parameters : ∀ i ∈ range 16, 0 < parameter i ∧ parameter i ≤ 3 ∧
    parameter i * (100/1149) ≤ 0.394899 - edges.getD (i+1) 0 := by
  decide +kernel

theorem cap_nonneg {i : ℕ} (hi : i < 16) : 0 ≤ cap i := by
  have hp := (parameters i (mem_range.mpr hi)).1
  unfold cap
  positivity

theorem cap0 {i : ℕ} (hi : i < 16) : 0 ≤ (cap i : ℝ) := by
  exact_mod_cast cap_nonneg hi

/-- Each marked label uses the radius at its upper endpoint. -/
theorem factor (hn : threshold ≤ N) {i : ℕ} (hi : i < 16) :
    Kernel53.factor true N Sift.ordinary (Anchor57.levelD N i) ≤ (cap i : ℝ) := by
  obtain ⟨hp,ht,ha⟩ := parameters i (mem_range.mpr hi)
  have hp' : (0:ℝ) < parameter i := by exact_mod_cast hp
  have ha' := (Rat.cast_le (K := ℝ)).mpr ha
  push_cast at ha'
  have hf : buchstabF cBuchstab (parameter i) ≤ 3.562588 / (parameter i:ℝ) := by
    rw [buchstabF_on_zero_three _ hp' (by exact_mod_cast ht)]
    exact div_le_div_of_nonneg_right BD07.constant_upper hp'.le
  unfold cap Anchor57.levelD
  push_cast
  apply BL07.ordinary_le hn le_rfl hp' _ hf
  exact ha'

/-- Exact rational certificate for the weighted sum of the sixteen caps. -/
theorem numeric_sharp :
    (∑ i ∈ range 16, (cap i : ℝ) * (0.2945 * (BL09.width i : ℝ) -
      (Range52.edge (i+1) - Range52.edge i - 1/10^10))) ≤ 0.206376260546 := by
  have h : (∑ i ∈ range 16, cap i * (0.2945 * BL09.width i -
      (edges.getD (i+1) 0 - edges.getD i 0 - 1/10^10))) ≤ 206376260546/10^12 := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)

theorem numeric :
    (∑ i ∈ range 16, (cap i : ℝ) * (0.2945 * (BL09.width i : ℝ) -
      (Range52.edge (i+1) - Range52.edge i - 1/10^10))) ≤ 0.21 :=
  numeric_sharp.trans (by norm_num)

end Article169.BM10
