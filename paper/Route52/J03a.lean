import Article169

/-! Occurrences of distinct labels in the pooled prime-divisor ledger. -/

set_option autoImplicit false
namespace Article169.J03a
open Finset Tables Sift

variable {i j : ℕ}

/-- Sorting preserves counts. Deduplication is on primes, before assigning levels. -/
theorem count_marks (N m i : ℕ) :
    (marks N m).count i = (m.primeFactors.filter fun p => level N p = i).card :=
  Q04.count_marks N m i

/-- Different labels exclude the diagonal even if the complement has repeated factors. -/
theorem count_marks_mul (N m : ℕ) (hij : i ≠ j) :
    (marks N m).count i * (marks N m).count j =
      ∑ p ∈ m.primeFactors, ∑ q ∈ m.primeFactors,
        if p ≠ q ∧ level N p = i ∧ level N q = j then 1 else 0 := by
  rw [count_marks, count_marks, card_filter, card_filter, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  by_cases hp : level N p = i
  · by_cases hq : level N q = j
    · have hne : p ≠ q := fun e => hij (hp.symm.trans ((congrArg (level N) e).trans hq))
      simp [hp, hq, hne]
    · simp [hq]
  · simp [hp]

/-- Ordered pairs of distinct prime divisors, with the first label fixed to i. -/
theorem count_marks_mul_offDiag (N m : ℕ) (hij : i ≠ j) :
    (marks N m).count i * (marks N m).count j =
      ∑ z ∈ m.primeFactors.offDiag, if level N z.1 = i ∧ level N z.2 = j then 1 else 0 := by
  have e : m.primeFactors.offDiag =
      (m.primeFactors ×ˢ m.primeFactors).filter (fun z => z.1 ≠ z.2) := by
    ext z
    simp only [mem_offDiag, mem_filter, mem_product, and_assoc]
  rw [count_marks_mul N m hij, e, sum_filter, sum_product]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : p = q <;> simp [h]

variable {m : ℕ} {s : Finset ℕ}

/-- On any covering prime set, a nonzero complement can be tested by divisibility. -/
theorem count_marks_on (N i : ℕ) (hm : m ≠ 0) (hs : ∀ p ∈ s, p.Prime)
    (hsub : m.primeFactors ⊆ s) :
    (marks N m).count i =
      ∑ p ∈ s.filter (fun p => level N p = i), if p ∣ m then 1 else 0 := by
  rw [count_marks, ← card_filter]
  apply congrArg Finset.card
  ext p
  simp only [mem_filter]
  exact ⟨fun h => ⟨⟨hsub h.1, h.2⟩, Nat.dvd_of_mem_primeFactors h.1⟩,
    fun h => ⟨Nat.mem_primeFactors.mpr ⟨hs p h.1.1, h.2, hm⟩, h.1.2⟩⟩

/-- The two prime tests combine into a single product modulus, without a coprimality loss. -/
theorem count_marks_mul_dvd (N : ℕ) (hij : i ≠ j) (hm : m ≠ 0)
    (hs : ∀ p ∈ s, p.Prime) (hsub : m.primeFactors ⊆ s) :
    (marks N m).count i * (marks N m).count j =
      ∑ p ∈ s.filter (fun p => level N p = i),
        ∑ q ∈ s.filter (fun q => level N q = j), if p * q ∣ m then 1 else 0 := by
  rw [count_marks_on N i hm hs hsub, count_marks_on N j hm hs hsub, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hp, hi⟩ := mem_filter.mp hp
  obtain ⟨hq, hj⟩ := mem_filter.mp hq
  have hne : p ≠ q := fun e => hij (hi.symm.trans ((congrArg (level N) e).trans hj))
  have hc := (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne
  rw [← hc.lcm_eq_mul]
  by_cases h : p ∣ m <;> simp [Nat.lcm_dvd_iff, h]

/-- Transpose the pair count over the pool with any signed real weight. -/
theorem count_marks_mul_ap (N : ℕ) (w : ℕ → ℝ) (hij : i ≠ j) :
    (∑ p ∈ pool N, w p * ((marks N (N-p)).count i : ℝ) * ((marks N (N-p)).count j : ℝ)) =
      ∑ r ∈ (primes N).filter (fun r => level N r = i),
        ∑ q ∈ (primes N).filter (fun q => level N q = j), ap N w (r*q) := by
  simp only [V07.ap_eq_sum_dvd]
  conv_rhs =>
    arg 2; ext r; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp, hm, _⟩ := mem_filter.mp hp
  have hpos : 0 < N-p := zero_lt_one.trans hm
  have hsub : (N-p).primeFactors ⊆ primes N := by
    intro r hr
    obtain ⟨hr, hd, _⟩ := Nat.mem_primeFactors.mp hr
    have hlt := Nat.sub_lt (show 0 < N by omega) (mem_filter.mp hp).2.pos
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hpos hd).trans_lt hlt), hr⟩
  rw [mul_assoc, ← Nat.cast_mul, count_marks_mul_dvd N hij hpos.ne'
    (fun _ h => (mem_filter.mp h).2) hsub]
  simp only [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split <;> simp

end Article169.J03a
