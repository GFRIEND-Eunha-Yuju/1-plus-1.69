import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q04
open Article169.Tables

theorem count_queries_singleton (s : List ℕ) (i : ℕ) (hi : i < 16) :
    (queries s).count [i] = s.count i := by
  have other (l : List ℕ) (n : ℕ) (hn : 1 ≠ n) :
      (l.sublistsLen n).count [i] = 0 := by
    apply List.count_eq_zero_of_not_mem
    exact fun h => hn (List.mem_sublistsLen.mp h).2
  have single (l : List ℕ) : (l.map (fun j => [j])).count [i] = l.count i :=
    List.count_map_of_injective l (fun j => [j]) (by
      intro a b hab
      simpa using hab) i
  have special : (if 0 ∈ s then [[2001]] else []).count [i] = 0 := by
    have h : (2001 : ℕ) ≠ i := by omega
    split <;> simp [h]
  have upper : ((s.filter fun j => 16 ≤ j ∧ j < 24).map fun j => [j]).count [i] = 0 := by
    rw [single]
    apply List.count_eq_zero_of_not_mem
    simp [Nat.not_le.mpr hi]
  simp only [queries, List.flatMap_cons, List.flatMap_nil, List.count_append,
    special, upper, other _ 2 (by decide), other _ 3 (by decide), other _ 4 (by decide),
    List.sublistsLen_one, single, List.count_reverse]
  simp [List.count_filter, hi]

theorem count_marks (N m i : ℕ) :
    (marks N m).count i = (m.primeFactors.filter (fun p => level N p = i)).card := by
  rw [marks, (List.perm_insertionSort (· ≤ ·) _).count_eq, Nat.primeFactors,
    ← List.toFinset_dedup, (List.nodup_dedup _).card_eq_countP]
  simp [List.count, List.countP_map, Function.comp_def]
  congr 1

theorem term_singleton_neg (N m i : ℕ) (hi : i < 16) (r : Row)
    (hk : r.key = [i]) (hs : r.sign = -1) :
    term N m r = if rough N m then
      -((m.primeFactors.filter (fun p => level N p = i)).card : ℝ) else 0 := by
  have h : i ≠ 2001 := by omega
  simp [term, incidence, hk, hs, h, count_queries_singleton _ i hi, count_marks]

end Article169.Q04
