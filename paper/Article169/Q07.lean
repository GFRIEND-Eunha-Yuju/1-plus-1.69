import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q07

open Tables

theorem query_empty_count (s : List ℕ) : (queries s).count [] = 1 := by
  have hflat (t : List ℕ) :
      ([1, 2, 3, 4].flatMap (fun n ↦ t.sublistsLen n)).count [] = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨n, hn, he⟩ := List.mem_flatMap.mp h
    have hz : 0 = n := (List.mem_sublistsLen.mp he).2
    simp [← hz] at hn
  have hpair (t : List ℕ) : (t.sublistsLen 2).count [] = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp [List.mem_sublistsLen]
  have hsingle (t : List ℕ) : (t.map fun i ↦ [i]).count [] = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp
  simp only [queries, List.count_append, hflat, hpair, hsingle]
  split <;> simp

theorem root (N m : ℕ) (r : Row) (hk : r.key = []) (hs : r.sign = 1) :
    term N m r = if rough N m then 1 else 0 := by
  simp [term, incidence, hk, hs, query_empty_count]

theorem root_rowSum (N : ℕ) (r : Row) (hk : r.key = []) (hs : r.sign = 1) :
    rowSum N r = (((primes N).filter fun p ↦ rough N (N - p)).card : ℝ) := by
  simp only [rowSum, root N _ r hk hs]
  rw [← Finset.sum_filter]
  simp

end Article169.Q07
