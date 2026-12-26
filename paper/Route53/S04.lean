import Route53.Core53

/-! Coarse pairs in the signed ledger. -/

set_option autoImplicit false
namespace Article169.S04
open Core53 Tables

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem coarse_keys : ∀ r ∈ rows, r.key ≠ [2001] → 100 ≤ r.key.headD 0 →
    r.key = [100, 101] ∨ r.key = [101, 101] ∨ r.key = [101, 102] := by
  decide +kernel

/-- A pair starting at 100 or above can occur only among the coarse queries. -/
private theorem coarse_pair (s : List ℕ) (a b : ℕ) (ha : 100 ≤ a) :
    (queries s).count [a, b] = Pattern.freq ((s.filter (· < 16)).map coarse) [a, b] := by
  have hf : Pattern.freq (s.filter (· < 16)) [a, b] = 0 := by
    rw [Pattern.freq_eq]
    apply List.count_eq_zero_of_not_mem
    intro h
    have hm : a ∈ s.filter (· < 16) := (List.mem_sublistsLen.mp h).1.subset (by simp)
    have hlt : a < 16 := of_decide_eq_true (List.mem_filter.mp hm).2
    omega
  have he : (if 0 ∈ s then [[2001]] else [] : List (List ℕ)).count [a, b] = 0 := by
    apply List.count_eq_zero_of_not_mem
    split <;> simp
  have hu : ((s.filter fun i => 16 ≤ i ∧ i < 24).map fun i => [i]).count [a, b] = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp
  rw [← Pattern.fast_eq]
  simp only [Pattern.fast, hf, he, hu]
  simp

/-- Each coarse ledger key counts exactly the corresponding subsequences of low labels. -/
theorem coarse_key (r : Row) (hr : r ∈ rows) (hne : r.key ≠ [2001])
    (hc : 100 ≤ r.key.headD 0) (s : List ℕ) :
    (queries s).count r.key = Pattern.freq ((s.filter (· < 16)).map coarse) r.key := by
  rcases coarse_keys r hr hne hc with h | h | h <;>
    rw [h] <;> exact coarse_pair s _ _ (by decide)

end Article169.S04
