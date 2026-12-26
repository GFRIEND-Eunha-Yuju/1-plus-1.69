import Article169

/-! Transpose two level counts on the rough prime pool and expand each fixed pair. -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.J04a
open Finset Tables Sift

/-- Possible marks of level `i` at or above the ordinary sieve cutoff. -/
def bandPrimes (N i : ℕ) : Finset ℕ :=
  (primes N).filter fun a => level N a = i ∧ ordinary ≤ V04.size N a

variable {N p i j a b : ℕ}

/-- On the rough pool every prime factor is eligible for its own band. -/
theorem count_band (hp : p ∈ pool N) (hr : rough N (N-p)) (i : ℕ) :
    (marks N (N-p)).count i = ((bandPrimes N i).filter fun a => a ∣ N-p).card := by
  rw [Q04.count_marks]
  have hpos : 0 < N-p := Nat.zero_lt_one.trans hr.1
  have pp := (mem_filter.mp (mem_filter.mp hp).1).2
  have hlt : N-p < N := Nat.sub_lt (by omega) pp.pos
  apply congrArg Finset.card
  ext a
  simp only [bandPrimes, mem_filter]
  constructor
  · rintro ⟨ha, hi⟩
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp ha
    have haN := (Nat.le_of_dvd hpos hd).trans_lt hlt
    exact ⟨⟨mem_filter.mpr ⟨mem_range.mpr haN, hpr⟩, hi, hr.2 a ha⟩, hd⟩
  · rintro ⟨⟨ha, hi, _⟩, hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨(mem_filter.mp ha).2, hd, hpos.ne'⟩, hi⟩

private theorem sum_mark (N p : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ a ∈ s, V04.mark N a w p) = ((s.filter fun a => a ∣ N-p).card : ℝ) * w p := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  rfl

/-- The two counts select ordered pairs. The pool weight may have either sign. -/
theorem weighted_pairs (N i j : ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ pool N, if rough N (N-p) then
      ((marks N (N-p)).count i : ℝ) * (marks N (N-p)).count j * w p else 0) =
    ∑ a ∈ bandPrimes N i, ∑ b ∈ bandPrimes N j,
      sumAP N (small N ordinary) (V04.mark N b (V04.mark N a w)) := by
  simp only [Sift.expand _ _ _ (Sift.is_prime N ordinary)]
  conv_rhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm (s := bandPrimes N i)]
  refine sum_congr rfl fun p hp => ?_
  have hr : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
  by_cases h : rough N (N-p)
  · simp only [Sift.indicator, ← hr, ite_eq_left h, one_mul, count_band hp h, sum_mark]
    rw [← mul_sum, sum_mark]
    ring
  · simp only [Sift.indicator, ← hr, ite_eq_right h, zero_mul, sum_const_zero]

/-- The unweighted product of the two band counts as a sum of marked sieves. -/
theorem pairs_eq (N i j : ℕ) :
    (∑ p ∈ pool N, if rough N (N-p) then
      ((marks N (N-p)).count i : ℝ) * (marks N (N-p)).count j else 0) =
    ∑ a ∈ bandPrimes N i, ∑ b ∈ bandPrimes N j,
      sumAP N (small N ordinary) (V04.mark N b (V04.mark N a (fun _ => 1))) := by
  simpa only [mul_one] using weighted_pairs N i j (fun _ => 1)

/-- Equivalently, use the sieve indicator and count filtered prime divisors directly. -/
theorem indicator_pairs (N i j : ℕ) :
    (∑ p ∈ pool N, Sift.indicator (small N ordinary) (N-p) *
      (((N-p).primeFactors.filter fun a => level N a = i).card : ℝ) *
      ((N-p).primeFactors.filter fun b => level N b = j).card) =
    ∑ a ∈ bandPrimes N i, ∑ b ∈ bandPrimes N j,
      sumAP N (small N ordinary) (V04.mark N b (V04.mark N a (fun _ => 1))) := by
  rw [← pairs_eq]
  refine sum_congr rfl fun p hp => ?_
  have hr : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
  simp only [Sift.indicator, ← hr, Q04.count_marks, ite_mul, one_mul, zero_mul]

/-- Different levels force the two fixed primes to be distinct. -/
theorem distinct (hij : i ≠ j) (ha : a ∈ bandPrimes N i) (hb : b ∈ bandPrimes N j) :
    a ≠ b := by
  rintro rfl
  exact hij ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1)

/-- For distinct levels, the third-prime cutoff may depend on both fixed marks. -/
theorem pairs_buchstab (hij : i ≠ j) (w : ℕ → ℝ) {lo : ℝ} (hlo : lo ≤ ordinary)
    (u : ℕ → ℕ → ℕ → ℝ) (hu : ∀ a ∈ bandPrimes N i, ∀ b ∈ bandPrimes N j,
      ∀ q ∈ V04.band N lo ordinary, u a b q ≤ V04.size N q) :
    (∑ p ∈ pool N, if rough N (N-p) then
      ((marks N (N-p)).count i : ℝ) * (marks N (N-p)).count j * w p else 0) =
    ∑ a ∈ bandPrimes N i, ∑ b ∈ bandPrimes N j,
      (V04.restricted N lo w (a * b) -
        (∑ q ∈ V04.band N lo ordinary, V04.restricted N (u a b q) w (a * b * q)) +
        ∑ q ∈ V04.band N lo ordinary, ∑ ℓ ∈ V04.band N (u a b q) (V04.size N q),
          V04.restricted N (V04.size N ℓ) w (a * b * q * ℓ)) := by
  rw [weighted_pairs]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  exact V04.two_marks w (mem_filter.mp (mem_filter.mp ha).1).2
    (mem_filter.mp (mem_filter.mp hb).1).2 (distinct hij ha hb)
    (mem_filter.mp ha).2.2 (mem_filter.mp hb).2.2 hlo (u a b) (hu a ha b hb)

end Article169.J04a
