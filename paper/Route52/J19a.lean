import Article169

/-! Exact multiplicities of distinct coarse tags in the signed queries. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical
namespace Article169.J19a
open Tables

variable {i j : ℕ} {s : List ℕ}

/-- Only marks below level sixteen enter the coarse pair list. -/
def labels (s : List ℕ) : List ℕ := (s.filter (· < 16)).map coarse

/-- Distinct prime divisors with a given coarse tag. -/
def factors (N m i : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => level N p < 16 ∧ coarse (level N p) = i

/-- A coarse key can occur only in the sublists of the coarse labels. -/
theorem queries_eq_freq (s : List ℕ) (hi : 100 ≤ i) (j : ℕ) :
    (queries s).count [i,j] = Pattern.freq (labels s) [i,j] := by
  have hflat : ([1,2,3,4].flatMap fun n => (s.filter (· < 16)).sublistsLen n).count
      [i,j] = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨n, _, hn⟩ := List.mem_flatMap.mp h
    have hmem := (List.mem_sublistsLen.mp hn).1.subset (List.mem_cons_self (a := i))
    have hlt : i < 16 := of_decide_eq_true (List.mem_filter.mp hmem).2
    omega
  have hsingle (t : List ℕ) : (t.map fun k => [k]).count [i,j] = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp
  rw [Pattern.freq_eq]
  simp only [queries, labels, List.count_append, hflat, hsingle]
  split <;> simp

private theorem freq_one (s : List ℕ) (i : ℕ) : Pattern.freq s [i] = s.count i := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [Pattern.freq, ih, List.count_cons]

/-- Without a sorting assumption the two possible orders partition the product. -/
theorem count_coarse_both (s : List ℕ) (hi : 100 ≤ i) (hij : i < j) :
    (queries s).count [i,j] + (queries s).count [j,i] =
      (labels s).count i * (labels s).count j := by
  rw [queries_eq_freq s hi j, queries_eq_freq s (hi.trans hij.le) i]
  generalize labels s = t
  induction t with
  | nil => rfl
  | cons x xs ih =>
    simp only [Pattern.freq, freq_one, List.count_cons]
    by_cases hx : x = i
    · subst x
      simp [hij.ne, Nat.add_mul]
      omega
    by_cases hy : x = j
    · subst x
      simp [hx, Nat.mul_add]
      omega
    simpa [hx, hy, Ne.symm hx, Ne.symm hy] using ih

private theorem monotone_low :
    ∀ a < 16, ∀ b < 16, a ≤ b → coarse a ≤ coarse b := by decide +kernel

/-- Sorting is preserved across the merged bands, including repeated labels. -/
theorem labels_sorted (hs : s.Pairwise (· ≤ ·)) : (labels s).Pairwise (· ≤ ·) := by
  have ht : (s.filter (· < 16)).Pairwise (· ≤ ·) := hs.sublist List.filter_sublist
  rw [labels, List.pairwise_map]
  refine ht.imp_of_mem fun {a b} ha hb hab => ?_
  exact monotone_low a (of_decide_eq_true (List.mem_filter.mp ha).2) b
    (of_decide_eq_true (List.mem_filter.mp hb).2) hab

/-- On a sorted mark list every occurrence of the smaller tag precedes every larger one. -/
theorem count_queries_coarse (hs : s.Pairwise (· ≤ ·)) (hi : 100 ≤ i) (hij : i < j) :
    (queries s).count [i,j] = (labels s).count i * (labels s).count j := by
  have hz : (queries s).count [j,i] = 0 := by
    rw [queries_eq_freq s (hi.trans hij.le) i, Pattern.freq_eq]
    apply List.count_eq_zero_of_not_mem
    intro h
    have hp := (labels_sorted hs).sublist (List.mem_sublistsLen.mp h).1
    exact hij.not_ge ((List.pairwise_cons.mp hp).1 i (by simp))
  simpa only [hz, Nat.add_zero] using count_coarse_both s hi hij

/-- Deduplication occurs before taking levels, so distinct primes in one band all count. -/
theorem count_labels_marks (N m i : ℕ) :
    (labels (marks N m)).count i = (factors N m i).card := by
  rw [labels, marks, (((List.perm_insertionSort (· ≤ ·) _).filter _).map coarse).count_eq,
    factors, Nat.primeFactors, ← List.toFinset_dedup, (List.nodup_dedup _).card_eq_countP]
  simp [List.count, List.countP_map, List.countP_filter, Function.comp_def, Bool.and_comm]
  congr 1

/-- The coarse query multiplicity for the actual sorted prime marks. -/
theorem count_queries_marks (N m : ℕ) (hi : 100 ≤ i) (hij : i < j) :
    (queries (marks N m)).count [i,j] = (factors N m i).card * (factors N m j).card := by
  rw [count_queries_coarse (show (marks N m).Pairwise (· ≤ ·) from
    List.pairwise_insertionSort _ _) hi hij, count_labels_marks, count_labels_marks]

/-- The signed incidence has no symmetry factor for two distinct tags. -/
theorem incidence_coarse (N m : ℕ) {r : Row} (hk : r.key = [i,j])
    (hi : 100 ≤ i) (hij : i < j) :
    incidence (queries (marks N m)) r =
      r.sign * (factors N m i).card * (factors N m j).card := by
  simp [incidence, hk, count_queries_marks N m hi hij, mul_assoc]

/-- The unsifted row weight on an arbitrary shifted argument. -/
theorem weight_coarse (N p : ℕ) {r : Row} (hk : r.key = [i,j])
    (hi : 100 ≤ i) (hij : i < j) :
    Sift.weight N r p =
      (r.sign : ℝ) * (factors N (N-p) i).card * (factors N (N-p) j).card := by
  simp only [Sift.weight, incidence_coarse _ _ hk hi hij, Int.cast_mul, Int.cast_natCast]

/-- The ledger term applies the same multiplicity on rough arguments. -/
theorem term_coarse (N m : ℕ) {r : Row} (hk : r.key = [i,j])
    (hi : 100 ≤ i) (hij : i < j) :
    term N m r = if rough N m then
      (r.sign : ℝ) * (factors N m i).card * (factors N m j).card else 0 := by
  simp only [term, incidence_coarse _ _ hk hi hij, Int.cast_mul, Int.cast_natCast]

open Finset Sift

/-- Candidates for a coarse tag on the prime pool, excluding divisors of N. -/
def tagPrimes (N i : ℕ) :=
  (primes N).filter fun q => level N q < 16 ∧ coarse (level N q) = i ∧ ¬ q ∣ N

variable {N p : ℕ}

/-- On the pool a label count is the sum of its prime divisibility tests. -/
theorem factor_indicators (hp : p ∈ pool N) (i : ℕ) :
    ((factors N (N-p) i).card : ℝ) =
      ∑ q ∈ tagPrimes N i, Band.indicator q (N-p) := by
  have hprime := (mem_filter.mp (mem_filter.mp hp).1).2
  have hpos := (mem_filter.mp hp).2.1
  have hlt : N - p < N := Nat.sub_lt (by omega) hprime.pos
  have he : factors N (N-p) i = (tagPrimes N i).filter fun q => q ∣ N-p := by
    ext q
    constructor
    · intro h
      obtain ⟨hf, hlo, hi⟩ := mem_filter.mp h
      have hq := Nat.prime_of_mem_primeFactors hf
      have hd := Nat.dvd_of_mem_primeFactors hf
      have hN := (Nat.le_of_mem_primeFactors hf).trans_lt hlt
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hN, hq⟩,
        hlo, hi, F11.not_dvd_of_hit hp hq hd⟩, hd⟩
    · intro h
      obtain ⟨ht, hd⟩ := mem_filter.mp h
      obtain ⟨hpr, hlo, hi, _⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_filter.mp hpr).2.mem_primeFactors hd (by omega), hlo, hi⟩
  simp only [he, Band.indicator, sum_boole]

private theorem cross_coprime {q t : ℕ} (hq : q ∈ tagPrimes N i) (ht : t ∈ tagPrimes N j)
    (hij : i < j) : q.Coprime t := by
  obtain ⟨ha, _, hi, _⟩ := mem_filter.mp hq
  obtain ⟨hb, _, hj, _⟩ := mem_filter.mp ht
  apply (Nat.coprime_primes (mem_filter.mp ha).2 (mem_filter.mp hb).2).mpr
  rintro rfl
  exact hij.ne (hi.symm.trans hj)

/-- A coarse row is a signed sum of unweighted progressions. The original modulus
may share either of the two distinct marked primes. -/
theorem ap_coarse (N d : ℕ) {r : Row} (hk : r.key = [i,j])
    (hi : 100 ≤ i) (hij : i < j) :
    ap N (weight N r) d = (r.sign : ℝ) * ∑ q ∈ tagPrimes N i, ∑ t ∈ tagPrimes N j,
      ap N (fun _ => 1) (Nat.lcm (q*t) d) := by
  rw [V07.ap_eq_sum_dvd]
  simp only [G04.count_eq]
  conv_rhs =>
    arg 2
    arg 2
    ext q
    rw [sum_comm]
  rw [sum_comm (s := tagPrimes N i) (t := pool N), mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [weight_coarse N p hk hi hij, factor_indicators hp, factor_indicators hp]
  have hprod : (∑ q ∈ tagPrimes N i, ∑ t ∈ tagPrimes N j,
        Band.indicator (Nat.lcm (q*t) d) (N-p)) =
      (∑ q ∈ tagPrimes N i, Band.indicator q (N-p)) *
      (∑ t ∈ tagPrimes N j, Band.indicator t (N-p)) * Band.indicator d (N-p) := by
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun q hq => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [← (cross_coprime hq ht hij).lcm_eq_mul, G04.indicator_lcm, G04.indicator_lcm]
  rw [hprod]
  by_cases hd : d ∣ N-p <;> simp [Band.indicator, hd, mul_assoc]

/-- The same decomposition survives the full finite sieve on any set of primes. -/
theorem sumAP_coarse (N : ℕ) (u : Finset ℕ) {r : Row} (hk : r.key = [i,j])
    (hi : 100 ≤ i) (hij : i < j) :
    sumAP N u (weight N r) = (r.sign : ℝ) * ∑ q ∈ tagPrimes N i, ∑ t ∈ tagPrimes N j,
      F11.siftedAP N (q*t) u (fun _ => 1) := by
  simp only [F11.siftedAP, sumAP, ap_coarse _ _ hk hi hij, V07.ap_mark_lcm]
  conv_rhs =>
    arg 2
    arg 2
    ext q
    rw [sum_comm]
  rw [sum_comm (s := tagPrimes N i) (t := u.powerset), mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_left_comm]
  simp only [mul_sum]

end Article169.J19a
