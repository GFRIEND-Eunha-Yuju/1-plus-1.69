import Route53.Core53

/-! Ordinary ledger keys count subsequences of the low labels. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace Article169.S03
open Core53 Tables

/-- The ledger contains no ordinary key headed by an upper-band label. -/
private theorem key_shape : ∀ r ∈ rows,
    r.key.length ≤ 4 ∧ (r.key.headD 0 < 100 → r.key.headD 0 < 16) := by
  decide +kernel

/-- Only the low-label term of the query count contributes to an ordinary row. -/
theorem plain (r : Row) (hr : r ∈ rows) (hlen : 1 ≤ r.key.length)
    (hne : r.key ≠ [2001]) (hlo : r.key.headD 0 < 100) (s : List ℕ) :
    (queries s).count r.key = Pattern.freq (s.filter (· < 16)) r.key := by
  obtain ⟨hmax, hhead⟩ := key_shape r hr
  have hsmall := hhead hlo
  have hmem : r.key.headD 0 ∈ r.key := by
    cases he : r.key with
    | nil => simp [he] at hlen
    | cons x xs => simp
  have hempty : ([[]] : List (List ℕ)).count r.key = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro h
    rw [List.mem_singleton.mp h] at hlen
    contradiction
  have hspecial : (if 0 ∈ s then [[2001]] else []).count r.key = 0 := by
    apply List.count_eq_zero_of_not_mem
    split <;> simp [hne]
  have hcoarse : Pattern.freq ((s.filter (· < 16)).map coarse) r.key = 0 := by
    rw [Pattern.freq_eq]
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp ((List.mem_sublistsLen.mp h).1.subset hmem)
    rw [← hi] at hlo
    unfold coarse at hlo
    omega
  have hupper :
      ((s.filter fun i => 16 ≤ i ∧ i < 24).map fun i => [i]).count r.key = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    have hge : 16 ≤ i := (of_decide_eq_true (List.mem_filter.mp hi).2).1
    rw [← he] at hsmall
    exact hsmall.not_ge hge
  rw [← Pattern.fast_eq]
  simp only [Pattern.fast, hempty, hspecial, hcoarse, hupper]
  have hlen' : r.key.length = 1 ∨ r.key.length = 2 ∨ r.key.length = 3 ∨
      r.key.length = 4 := by omega
  rcases hlen' with h | h | h | h <;> simp [h]

end Article169.S03
