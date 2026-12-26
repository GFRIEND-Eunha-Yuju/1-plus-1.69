import Route55.Duo55

/-! The two longest admissible low words and the reduction to the
separate length-nine certificate. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 50000000
open scoped Classical

namespace Article169.BD16
open Tables
variable {N : ℕ}

/-- Removing repeated prime factors and high labels can only decrease the cost. -/
theorem low_cost {m : ℕ} (hm : m < N) (hr : Tables.rough N m) :
    ((V20.low N m).map X08.pr).sum < 1149 := by
  have hlow : (V20.low N m).Sublist (marks N m) := List.filter_sublist
  have hdedup := (List.dedup_sublist m.primeFactorsList).map (fun q => X08.pr (level N q))
  refine lt_of_le_of_lt ((hlow.map X08.pr).sum_le_sum fun _ _ => Nat.zero_le _) ?_
  rw [marks, ((List.perm_insertionSort _ _).map X08.pr).sum_eq, List.map_map]
  exact (hdedup.sum_le_sum fun _ _ => Nat.zero_le _).trans_lt (X08.rough_budget hm hr)

/-- Every admissible word of length ten passes the pair correction for the first three bands. -/
theorem ten : (X01.enum X08.pr 10 1149 0).all
    (fun s => decide (Duo55.value s ≤ Pattern.score s)) = true := by
  decide +kernel

/-- The last possible length under the strict cost budget. -/
theorem eleven : (X01.enum X08.pr 11 1149 0).all
    (fun s => decide (Duo55.value s ≤ Pattern.score s)) = true := by
  decide +kernel

/-- Each low label costs at least 100. The only cases left from length nine
onward are the supplied certificate and the two checks above. -/
theorem long (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (lo : 9 ≤ s.length)
    (hi : ∀ i ∈ s, i < 16) (hb : (s.map X08.pr).sum < 1149)
    (h9 : ∀ s ∈ X01.enum X08.pr 9 1149 0, Duo55.value s ≤ Pattern.score s) :
    Duo55.value s ≤ Tables.units s := by
  have bound := List.length_nsmul_le_sum (s.map X08.pr) 100 (by
    intro x hx
    obtain ⟨i, hm, rfl⟩ := List.mem_map.mp hx
    exact X08.pr_mono 0 i (Nat.zero_le _) ((hi i hm).trans (by decide)))
  rw [List.length_map, smul_eq_mul] at bound
  have he := X01.mem_enum (lo := 0) hs rfl
    (fun i hm => ⟨Nat.zero_le i, (hi i hm).trans (by decide)⟩) hb X08.pr_mono
  rw [← Pattern.score_eq]
  rcases (show s.length = 9 ∨ s.length = 10 ∨ s.length = 11 by omega) with h | h | h
  · rw [h] at he
    exact h9 s he
  · rw [h] at he
    exact of_decide_eq_true (List.all_eq_true.mp ten s he)
  · rw [h] at he
    exact of_decide_eq_true (List.all_eq_true.mp eleven s he)

end Article169.BD16
