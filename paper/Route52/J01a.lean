import Article169

/-! Exact multiplicities of ordinary two-label queries in the signed ledger. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.J01a
open Tables

variable {i j : ℕ}

/-- An occurrence either skips the head or uses it with a later occurrence of j. -/
private theorem pair_cons (x i j : ℕ) (s : List ℕ) :
    ((x :: s).sublistsLen 2).count [i, j] =
      (s.sublistsLen 2).count [i, j] + if x = i then s.count j else 0 := by
  have single (t : List ℕ) : (t.map (fun y => [y])).count [j] = t.count j :=
    List.count_map_of_injective t (fun y => [y]) (by
      intro y z h
      simpa using h) j
  rw [List.sublistsLen_succ_cons, List.count_append]
  by_cases h : x = i
  · subst x
    rw [List.count_map_of_injective _ (List.cons i) (fun _ _ e => (List.cons.inj e).2)]
    simp only [List.sublistsLen_one, single, List.count_reverse, ite_true]
  · have hn : [i, j] ∉ (s.sublistsLen 1).map (List.cons x) := by simp [h]
    rw [List.count_eq_zero_of_not_mem hn, ite_eq_right h]

/-- A pair of low labels is unaffected by filtering out the higher labels. -/
private theorem filter_pair (s : List ℕ) (hi : i < 16) (hj : j < 16) :
    ((s.filter (· < 16)).sublistsLen 2).count [i, j] = (s.sublistsLen 2).count [i, j] := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x < 16
    · have hf : (x :: xs).filter (· < 16) = x :: xs.filter (· < 16) := by simp [hx]
      rw [hf, pair_cons, pair_cons, ih]
      simp [List.count_filter, hj]
    · have hne : x ≠ i := fun h => hx (h.symm ▸ hi)
      rw [pair_cons]
      simp [hx, ih, hne]

/-- Only the length-two ordinary sublists can supply a low pair.
Coarse keys start at 100 and the switch and upper keys are singletons. -/
theorem count_queries_pair_eq_sublistsLen (s : List ℕ) (hi : i < 16) (hj : j < 16) :
    (queries s).count [i, j] = (s.sublistsLen 2).count [i, j] := by
  let t := s.filter (· < 16)
  have other (n : ℕ) (hn : 2 ≠ n) : (t.sublistsLen n).count [i, j] = 0 :=
    List.count_eq_zero_of_not_mem fun h => hn (List.mem_sublistsLen.mp h).2
  have hc : ((t.map coarse).sublistsLen 2).count [i, j] = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro h
    have hm : i ∈ t.map coarse := (List.mem_sublistsLen.mp h).1.subset List.mem_cons_self
    obtain ⟨k, _, he⟩ := List.mem_map.mp hm
    unfold coarse at he
    omega
  have hs : (if 0 ∈ s then [[2001]] else []).count [i, j] = 0 := by
    split <;> simp
  have hu : ((s.filter fun k => 16 ≤ k ∧ k < 24).map fun k => [k]).count [i, j] = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp
  dsimp only [t] at hc other
  rw [← filter_pair s hi hj]
  simp only [queries, List.flatMap_cons, List.flatMap_nil, List.count_append,
    hs, hu, hc, other 1 (by decide), other 3 (by decide), other 4 (by decide)]
  simp

/-- For distinct labels every choice of two positions has exactly one order. -/
theorem count_sublistsLen_pair_add_reverse (s : List ℕ) (hne : i ≠ j) :
    (s.sublistsLen 2).count [i, j] + (s.sublistsLen 2).count [j, i] =
      s.count i * s.count j := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    rw [pair_cons, pair_cons]
    by_cases hi : x = i
    · subst x
      simp [hne, Nat.add_mul]
      omega
    by_cases hj : x = j
    · subst x
      simp [hi, Nat.mul_add]
      omega
    simpa [List.count_cons, hi, hj] using ih

/-- The two query orientations recover the product without any ordering hypothesis. -/
theorem count_queries_pair_add_reverse (s : List ℕ) (hi : i < 16) (hj : j < 16)
    (hne : i ≠ j) :
    (queries s).count [i, j] + (queries s).count [j, i] = s.count i * s.count j := by
  rw [count_queries_pair_eq_sublistsLen s hi hj, count_queries_pair_eq_sublistsLen s hj hi]
  exact count_sublistsLen_pair_add_reverse s hne

/-- Excluding the reverse subsequence is necessary and sufficient for one
orientation to account for all pairs of distinct labels. -/
theorem count_queries_pair_iff (s : List ℕ) (hi : i < 16) (hj : j < 16) (hne : i ≠ j) :
    (queries s).count [i, j] = s.count i * s.count j ↔ ¬ List.Sublist [j, i] s := by
  rw [← count_queries_pair_add_reverse s hi hj hne, count_queries_pair_eq_sublistsLen s hj hi]
  simp [List.count_eq_zero, List.mem_sublistsLen]

/-- In a sorted list every occurrence of i precedes every occurrence of j. -/
theorem count_queries_pair (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (hij : i < j) (hj : j < 16) :
    (queries s).count [i, j] = s.count i * s.count j := by
  apply (count_queries_pair_iff s (hij.trans hj) hj hij.ne).mpr
  intro h
  exact hij.not_ge ((List.pairwise_cons.mp (hs.sublist h)).1 i List.mem_cons_self)

/-- The diagonal counts choices of two different positions carrying one label. -/
theorem count_queries_diagonal (s : List ℕ) (hi : i < 16) :
    (queries s).count [i, i] = (s.count i).choose 2 := by
  rw [count_queries_pair_eq_sublistsLen s hi hi]
  induction s with
  | nil => simp
  | cons x xs ih =>
    rw [pair_cons, ih]
    by_cases h : x = i
    · subst x
      simp [Nat.choose_succ_succ, Nat.add_comm]
    simp [h]

/-- Signed incidence for any row with this key, with no assumption on its sign. -/
theorem incidence_pair (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (hij : i < j) (hj : j < 16)
    (r : Row) (hk : r.key = [i, j]) :
    incidence (queries s) r = r.sign * ((s.count i : ℤ) * (s.count j : ℤ)) := by
  simp [incidence, hk, count_queries_pair s hs hij hj]

/-- The sorted marks count distinct prime factors in each of the two bands. -/
theorem incidence_marks_pair (N m : ℕ) (hij : i < j) (hj : j < 16)
    (r : Row) (hk : r.key = [i, j]) :
    incidence (queries (marks N m)) r =
      r.sign * (((m.primeFactors.filter fun q => level N q = i).card : ℤ) *
        ((m.primeFactors.filter fun q => level N q = j).card : ℤ)) := by
  rw [incidence_pair (marks N m) (List.pairwise_insertionSort _ _) hij hj r hk,
    Q04.count_marks, Q04.count_marks]

/-- The pooled row is an exact sum of products of band counts over rough complements. -/
theorem row_pool_pair (N : ℕ) (hij : i < j) (hj : j < 16) (r : Row) (hk : r.key = [i, j]) :
    Sift.sumAP N (Sift.small N Sift.ordinary) (Sift.weight N r) =
      (r.sign : ℝ) * ∑ p ∈ Sift.pool N with rough N (N - p),
        (((N - p).primeFactors.filter fun q => level N q = i).card : ℝ) *
          (((N - p).primeFactors.filter fun q => level N q = j).card : ℝ) := by
  rw [Sift.row_pool, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [term, incidence_marks_pair N (N - p) hij hj r hk, Int.cast_mul, Int.cast_natCast]

end Article169.J01a
