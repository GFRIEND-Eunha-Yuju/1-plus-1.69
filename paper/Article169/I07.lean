import Article169.Separated

/-! Group the late quadratic form by its actual progression modulus. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.I07
open Separated Finset Thin Sift

variable {N : ℕ} {d : ℕ → ℕ}

/-- Both divisor tests use the level attached to the same late prime. -/
theorem late_support (hd : ∀ q ∈ latePrimes N, q * (d q)^2 ≤ limit N)
    {q : ℕ} (hq : q ∈ latePrimes N) {s t : Finset ℕ}
    (hs : s ∈ Y15.family (Cut.low N) (d q)) (ht : t ∈ Y15.family (Cut.low N) (d q)) :
    Nat.lcm q (Nat.lcm (modulus s) (modulus t)) ∈ Icc 1 (limit N) := by
  have hp := (mem_filter.mp (mem_sdiff.mp hq).1).2.pos
  have pos {u : Finset ℕ} (hu : u ∈ Y15.family (Cut.low N) (d q)) : 0 < modulus u :=
    prod_pos fun _ h ↦ (Y15.all_prime hu h).pos
  have hb := Nat.lcm_pos (pos hs) (pos ht)
  have hu : Nat.lcm (modulus s) (modulus t) ≤ (d q)^2 := by
    rw [sq]
    exact (Nat.lcm_le_mul (pos hs) (pos ht)).trans
      (Nat.mul_le_mul (Y15.mem_family.mp hs).2 (Y15.mem_family.mp ht).2)
  exact mem_Icc.mpr ⟨Nat.lcm_pos hp hb,
    (Nat.lcm_le_mul hp hb).trans ((Nat.mul_le_mul_left q hu).trans (hd q hq))⟩

/-- Evaluate against any real function, retaining all contributions to a shared modulus. -/
theorem lateForm_eq (hd : ∀ q ∈ latePrimes N, q * (d q)^2 ≤ limit N)
    (v : ℕ → Weights) (f : ℕ → ℝ) :
    lateForm N d v f = ∑ b ∈ Icc 1 (limit N), lateC N d v b * f b := by
  symm
  simp only [lateC, lateForm, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [sum_eq_single_of_mem _ (late_support hd hq hs ht)]
  · simp [mul_assoc]
  · intro b _ hne
    simp [Ne.symm hne]

/-- On logarithmic progressions the same coefficients act on the pool indicators. -/
theorem lateForm_logAP (hd : ∀ q ∈ latePrimes N, q * (d q)^2 ≤ limit N)
    (v : ℕ → Weights) :
    lateForm N d v (Weighted.logAP N) =
      ∑ p ∈ pool N, Real.log p *
        ∑ b ∈ Icc 1 (limit N), lateC N d v b * Band.indicator b (N - p) := by
  rw [lateForm_eq hd]
  simp only [H01.logAP_eq, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

end Article169.I07
