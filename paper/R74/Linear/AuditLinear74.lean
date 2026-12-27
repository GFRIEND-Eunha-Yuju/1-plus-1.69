import R73Linear
import R74CommonScale

/-! Import both revisions together and expose the quantifiers at the consumer. -/
noncomputable section
set_option autoImplicit false
open Filter
namespace Article169.R74CommonScale
open Sift

theorem eventual_threshold :
    ∃ n₀ : ℕ, threshold ≤ n₀ ∧ ∀ N : ℕ, n₀ ≤ N → Even N →
      Joint.Pooled N 1.709895341166445926 ∧
      Budget64.rowFee N ≤ 1.709895341166445926 := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 eventual
  exact ⟨max n threshold, le_max_right _ _, fun N h => hn N ((le_max_left _ _).trans h)⟩

example {N : ℕ} (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.55007878819 * H N < sumAP N (small N ordinary) (Joint.combined N) :=
  R73PooledSharperAudit.sharp_sum_lower hn he hb

#check R73Linear.feasible_iff
#check R73Linear.realized
#check R73Linear.pooled_eventual
#check R74CommonScale.eventual_threshold
#print axioms R73PooledSharperAudit.sharp_sum_lower_with_gains
#print axioms R73PooledSharperAudit.sharp_sum_lower
#print axioms R73Linear.feasible_iff
#print axioms R73Linear.pooled_eventual
#print axioms R74CommonScale.signed
#print axioms R74CommonScale.eventual_threshold
#print axioms Prefix54.eventual
end Article169.R74CommonScale

