import Route58.Base58
import Route52.J02a

/-! Low labels count distinct prime divisors of each surviving complement. -/
set_option autoImplicit false
open scoped Classical
namespace Article169.BN01
open Finset

variable {N : ℕ}

/-- Counting a label below sixteen needs only survival, with no size threshold. -/
theorem band_card {p i : ℕ} (hp : p ∈ V20.survivors N) (hi : i < 16) :
    ((J12a.band N i).filter fun q => q ∣ N-p).card = (V20.low N (N-p)).count i := by
  obtain ⟨hu, hr⟩ := mem_filter.mp hp
  rw [← J12a.band_hits hi hu hr, ← Q04.count_marks]
  simp [V20.low, List.count_filter, hi]

/-- The anchor specialization retains the threshold argument for the R58 estimates. -/
theorem card (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ V20.survivors N) :
    (Anchor57.start N p).card = (V20.low N (N-p)).count 0 := by
  have _ := hn
  exact band_card hp (by decide : 0 < 16)

/-- Equal labels select distinct positions, without any sorting assumption. -/
theorem count (s : List ℕ) : (s.sublistsLen 2).count [0,0] = (s.count 0).choose 2 :=
  (Pattern.freq_eq s [0,0]).symm.trans (J02a.freq_replicate s 0 2)

/-- The third-order debit counts the all-zero triples of low labels. -/
theorem triples (N : ℕ) :
    Base58.triples N = ∑ p ∈ V20.survivors N,
      (((V20.low N (N-p)).sublistsLen 3).count [0,0,0] : ℝ) := by
  refine sum_congr rfl fun p hp => ?_
  have h : (Anchor57.start N p).card = (V20.low N (N-p)).count 0 :=
    band_card hp (by decide : 0 < 16)
  rw [h]
  exact congrArg (Nat.cast : ℕ → ℝ)
    ((J02a.freq_replicate _ 0 3).symm.trans (Pattern.freq_eq _ [0,0,0]))

end Article169.BN01
