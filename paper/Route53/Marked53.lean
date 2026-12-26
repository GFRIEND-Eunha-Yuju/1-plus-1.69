import Route53.S01
import Route53.S02
import Route53.S03
import Route53.S04
import Route53.S05

/-! All marked rows as sums over subsets of distinct prime factors.
The key [2001] is kept in the two rough cutoffs in Book52.ledger. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Marked53
open Finset Sift Tables Core53 Book52
variable {r : Row}

theorem query (hr : r ∈ marked) (N m : ℕ) :
    (queries (marks N m)).count r.key = expected N m r.key := by
  obtain ⟨ha,hb⟩ := List.mem_filter.mp hr
  have hc := of_decide_eq_true hb
  rw [expected,← S01.freq_match]
  by_cases hl : 100 ≤ r.key.headD 0
  · rw [S04.coarse_key r ha hc.2.1 hl]
    rw [show tag N r.key = (fun p => coarse (level N p)) by funext p; simp only [tag,hl,ite_true],
      S02.labels_coarse]
  · have hn : 1 ≤ r.key.length := List.length_pos_iff.mpr hc.1
    rw [S03.plain r ha hn hc.2.1 (lt_of_not_ge hl)]
    rw [show tag N r.key = level N by funext p; simp only [tag,hl,ite_false], S02.labels_low]

theorem exact_obs (hr : r ∈ marked) (N : ℕ) :
    obs N r = (r.sign:ℝ) * obsSum N r.key := by
  have hc := of_decide_eq_true (List.mem_filter.mp hr).2
  rw [obs,row_pool,← S05.tally_eq,tally,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [term,incidence,beq_iff_eq,ite_eq_right hc.2.1,Int.cast_mul,
    Int.cast_natCast,query hr,mul_ite,mul_zero]

theorem sign_counts :
    (marked.filter (fun r => 0 ≤ r.sign)).length = 87 ∧
    (marked.filter (fun r => r.sign < 0)).length = 102 ∧
    (marked.filter (fun r => r.key.length == 3)).length = 86 ∧
    (∀ r ∈ marked, r.key.length = 3 → r.sign = -1) := by decide +kernel

end Article169.Marked53
