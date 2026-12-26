import Article169

/-! Diagonal queries count pairs of distinct positions carrying the same label. -/
set_option autoImplicit false
open scoped Classical
namespace Article169.J02a
open Tables

/-- A constant subsequence is determined by its chosen occurrences, in list order. -/
theorem freq_replicate (s : List ℕ) (i k : ℕ) :
    Pattern.freq s (List.replicate k i) = (s.count i).choose k := by
  induction s generalizing k with
  | nil =>
    cases k <;> simp [List.replicate_succ, Pattern.freq]
  | cons x xs ih =>
    cases k with
    | zero => simp [Pattern.freq]
    | succ k =>
      rw [List.replicate_succ, Pattern.freq, ← List.replicate_succ, ih, ih, List.count_cons]
      by_cases h : x = i
      · subst x
        simp [Nat.choose_succ_succ, Nat.add_comm]
      · simp [h]

/-- Only the ordinary and coarse pair lists can contribute a two-entry key. -/
theorem count_queries_diag_split (s : List ℕ) (i : ℕ) :
    (queries s).count [i, i] =
      ((s.filter (· < 16)).count i).choose 2 +
      (((s.filter (· < 16)).map coarse).count i).choose 2 := by
  have hf (t : List ℕ) : Pattern.freq t [i, i] = (t.count i).choose 2 :=
    freq_replicate t i 2
  have hsw : (if 0 ∈ s then [[2001]] else []).count [i, i] = 0 := by
    split <;> simp
  have hu (t : List ℕ) : (t.map fun j ↦ [j]).count [i, i] = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp
  rw [← Pattern.fast_eq]
  simp [Pattern.fast, hsw, hu, hf]

/-- Below 16 the coarse labels are disjoint from the requested key. -/
theorem count_queries_diag (s : List ℕ) (i : ℕ) (hi : i < 16) :
    (queries s).count [i, i] = (s.count i).choose 2 := by
  have hc : ((s.filter (· < 16)).map coarse).count i = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨j, _, he⟩ := List.mem_map.mp h
    unfold coarse at he
    omega
  rw [count_queries_diag_split, hc]
  simp [List.count_filter, hi]

/-- The switch key is a singleton, so a diagonal row keeps its sign. -/
theorem incidence_diag (s : List ℕ) (i : ℕ) (hi : i < 16) (r : Row) (hk : r.key = [i, i]) :
    incidence (queries s) r = r.sign * ((s.count i).choose 2 : ℤ) := by
  simp [incidence, hk, count_queries_diag s i hi]

set_option maxRecDepth 8192 in
/-- All two-entry keys in the finite ledger carry a positive sign. -/
theorem pair_sign (r : Row) (hr : r ∈ rows) (h : r.key.length = 2) : r.sign = 1 := by
  have hs : ∀ t ∈ rows, t.key.length = 2 → t.sign = 1 := by decide +kernel
  exact hs r hr h

theorem incidence_diag_of_mem (s : List ℕ) (i : ℕ) (hi : i < 16) (r : Row)
    (hr : r ∈ rows) (hk : r.key = [i, i]) :
    incidence (queries s) r = ((s.count i).choose 2 : ℤ) := by
  rw [incidence_diag s i hi r hk, pair_sign r hr (by rw [hk]; rfl), one_mul]

/-- The sieve weight counts pairs of distinct prime factors in the same level. -/
theorem weight_diag (N p i : ℕ) (hi : i < 16) (r : Row) (hk : r.key = [i, i]) :
    Sift.weight N r p = (r.sign : ℝ) *
      (((N - p).primeFactors.filter (fun q ↦ level N q = i)).card.choose 2 : ℝ) := by
  rw [Sift.weight, incidence_diag _ i hi r hk, Q04.count_marks, Int.cast_mul, Int.cast_natCast]

theorem term_diag (N m i : ℕ) (hi : i < 16) (r : Row) (hk : r.key = [i, i]) :
    term N m r = if rough N m then (r.sign : ℝ) *
      ((m.primeFactors.filter (fun q ↦ level N q = i)).card.choose 2 : ℝ) else 0 := by
  simp only [term, incidence_diag _ i hi r hk, Q04.count_marks, Int.cast_mul, Int.cast_natCast]

/-- The actual ledger row sums the pair counts over rough complements only. -/
theorem rowSum_diag (N i : ℕ) (hi : i < 16) (r : Row) (hr : r ∈ rows) (hk : r.key = [i, i]) :
    rowSum N r = ∑ p ∈ primes N with rough N (N - p),
      (((N - p).primeFactors.filter (fun q ↦ level N q = i)).card.choose 2 : ℝ) := by
  rw [rowSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [term_diag N _ i hi r hk, pair_sign r hr (by rw [hk]; rfl), Int.cast_one, one_mul]

end Article169.J02a
