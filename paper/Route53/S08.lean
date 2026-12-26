import Route53.Core53
import PreGen52

/-! Exact progression counts in the linear sieve remainder for a marked row. -/

noncomputable section
set_option autoImplicit false

namespace Article169.S08
open Core53 Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Decomp

/-- Taking complements preserves the number of pool primes in the marked class. -/
theorem pieces_card (N d : ℕ) :
    ((pieces N d).card : ℝ) = Sift.ap N (fun _ => 1) d := by
  rw [V07.ap_eq_sum_dvd, sum_boole, pieces, card_image_of_injOn]
  intro p hp r hr he
  have hpN := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hrN := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
  change N - p = N - r at he
  omega

/-- The unit mass is the actual progression count at the fixed modulus. -/
theorem pieces_mass (N d : ℕ) :
    sieveMass (pieces N d) (fun _ => 1) = Sift.ap N (fun _ => 1) d := by
  rw [sieveMass_const_one, pieces_card]

/-- Simultaneous divisibility uses the least common multiple even for shared factors. -/
private theorem pieces_div (N d q : ℕ) :
    sieveDivMass (pieces N d) (fun _ => 1) q =
      Sift.ap N (fun _ => 1) (Nat.lcm d q) := by
  have h : (pieces N d).filter (fun n => q ∣ n) = pieces N (Nat.lcm d q) := by
    ext n
    simp only [pieces, mem_filter, mem_image, Nat.lcm_dvd_iff]
    constructor
    · rintro ⟨⟨p, ⟨hp, hd⟩, rfl⟩, hq⟩
      exact ⟨p, ⟨hp, hd, hq⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hd, hq⟩, rfl⟩
      exact ⟨⟨p, ⟨hp, hd⟩, rfl⟩, hq⟩
  rw [sieveDivMass_const_one, h, pieces_card]

/-- The signed remainder is a sum of differences of actual progression counts. -/
theorem pieces_rem (N d : ℕ) (P : Finset ℕ) (lam : ℕ → ℝ) :
    wRem (pieces N d) (fun _ => 1) gShift P lam =
      ∑ q ∈ (∏ p ∈ P, p).divisors, lam q *
        (Sift.ap N (fun _ => 1) (Nat.lcm d q) - gMul gShift q * Sift.ap N (fun _ => 1) d) := by
  unfold wRem
  refine sum_congr rfl fun q _ => ?_
  rw [sieveRem, pieces_div, pieces_mass]

end Article169.S08
