import Article169.Selberg
import Article169.Credit

/-! A quadratic majorant for the unweighted rough count in the sieve pool. -/

noncomputable section
namespace Article169.K05
open Finset
open scoped Classical

/-- Pool primes whose complements have no prime divisor below z. -/
def base (N z : ℕ) :=
  (Sift.pool N).filter fun p => ∀ q ∈ primes z, ¬ q ∣ (N - p)

/-- For a rough complement with p at or above the cutoff, only the empty support contributes. -/
theorem test_eq_one {N z p : ℕ} (v : Quadratic.Plan z) (hp : p ∈ base N z) (hz : z ≤ p) :
    Quadratic.test N 1 p v.family v.weight = 1 := by
  obtain ⟨hpool, rough⟩ := mem_filter.mp hp
  obtain ⟨hlt, hpr⟩ := mem_filter.mp (mem_filter.mp hpool).1
  rw [Quadratic.test, sum_eq_single_of_mem ∅ v.empty]
  · simp [Quadratic.hit, v.unit]
  intro t ht hne
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hne
  have hqz := v.allowed t ht hq
  obtain ⟨hq', hprime⟩ := mem_filter.mp hqz
  apply ite_eq_right
  intro hit
  rcases hit q hq with hd | hmod
  · exact (lt_of_lt_of_le (mem_range.mp hq') hz).ne
      ((Nat.prime_dvd_prime_iff_eq hprime hpr).mp hd)
  · rw [one_mul] at hmod
    exact rough q hqz ((Q10.dvd_sub_iff_modEq (mem_range.mp hlt).le).mpr hmod)

/-- Charge primes below z separately and extend the sum of squares to (0,N]. -/
theorem base_le (N z : ℕ) (v : Quadratic.Plan z) :
    ((base N z).card : ℝ) ≤ (z : ℝ) +
      ∑ p ∈ Ioc 0 N, (Quadratic.test N 1 p v.family v.weight) ^ 2 := by
  have small : ((base N z).filter fun p => p < z) ⊆ range z :=
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  let large := (base N z).filter fun p => ¬ p < z
  have sub : large ⊆ Ioc 0 N := by
    intro p hp
    have hpool := (mem_filter.mp (mem_filter.mp hp).1).1
    obtain ⟨hlt, hpr⟩ := mem_filter.mp (mem_filter.mp hpool).1
    exact mem_Ioc.mpr ⟨hpr.pos, (mem_range.mp hlt).le⟩
  rw [← card_filter_add_card_filter_not (s := base N z) (fun p => p < z), Nat.cast_add]
  refine add_le_add (Nat.cast_le.mpr ((card_le_card small).trans_eq (card_range z))) ?_
  calc
    _ = ∑ _ ∈ large, (1 : ℝ) := by simp [large]
    _ = ∑ p ∈ large, (Quadratic.test N 1 p v.family v.weight) ^ 2 := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hb, hz⟩ := mem_filter.mp hp
      rw [test_eq_one v hb (le_of_not_gt hz), one_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _

/-- A prime dividing both N and N - p would equal p, contrary to pool membership. -/
theorem sumAP_eq_base (N z : ℕ) :
    Sift.sumAP N ((primes z).filter fun q => ¬ q ∣ N) (fun _ => 1) =
      ((base N z).card : ℝ) := by
  rw [Sift.expand N ((primes z).filter fun q => ¬ q ∣ N) (fun _ => 1)
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2), base, ← sum_boole]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hmem, _, hnd⟩ := mem_filter.mp hp
  obtain ⟨hlt, hpr⟩ := mem_filter.mp hmem
  have e : (∀ q ∈ (primes z).filter (fun q => ¬ q ∣ N), ¬ q ∣ (N - p)) ↔
      ∀ q ∈ primes z, ¬ q ∣ (N - p) := by
    constructor
    · intro h q hq hd
      refine h q (mem_filter.mpr ⟨hq, ?_⟩) hd
      intro hqN
      have heq := Q10.prime_eq_of_dvd_sub (mem_range.mp hlt).le hpr (mem_filter.mp hq).2 hqN hd
      exact hnd (heq.symm ▸ hqN)
    · exact fun h q hq => h q (mem_filter.mp hq).1
  simp only [Sift.indicator, mul_one, e]

/-- The same bound in the progression-sum notation. -/
theorem sumAP_le (N z : ℕ) (v : Quadratic.Plan z) :
    Sift.sumAP N ((primes z).filter fun q => ¬ q ∣ N) (fun _ => 1) ≤ (z : ℝ) +
      ∑ p ∈ Ioc 0 N, (Quadratic.test N 1 p v.family v.weight) ^ 2 :=
  (sumAP_eq_base N z).trans_le (base_le N z v)

end Article169.K05
