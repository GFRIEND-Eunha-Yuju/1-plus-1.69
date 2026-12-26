import Article169

/-! Exact Buchstab expansion of the positive rows with two distinct ordinary
levels. All other rows retain their original sign and multiplicity. -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.J16a
open Finset Tables Sift V04

variable {N p i j : ℕ}

private theorem freq_one (s : List ℕ) (j : ℕ) : Pattern.freq s [j] = s.count j := by
  rw [Pattern.freq_eq, List.length_singleton, List.sublistsLen_one,
    List.count_map_of_injective _ (fun x => [x]) (by intro x y h; simpa using h)]
  simp

private theorem freq_pair {s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (hij : i < j) :
    Pattern.freq s [i,j] = s.count i * s.count j := by
  induction s with
  | nil => simp [Pattern.freq]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hs
    rw [Pattern.freq, ih ht, freq_one]
    by_cases h : x = j
    · subst x
      have hi : i ∉ xs := fun h => hij.not_ge (hx i h)
      simp [hij.ne', List.count_eq_zero_of_not_mem hi]
    · by_cases h' : x = i
      · subst x
        simp [hij.ne, add_mul]
      · simp [h, h']

/-- Sorted distinct low levels have independent multiplicities in the query list. -/
theorem count_pair {s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (hij : i < j) (hj : j < 16) :
    (queries s).count [i,j] = s.count i * s.count j := by
  have hc (t : List ℕ) : ((t.map coarse).sublistsLen 2).count [i,j] = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro h
    have hm : i ∈ t.map coarse := (List.mem_sublistsLen.mp h).1.subset (by simp)
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hm
    unfold coarse at hk
    omega
  have hu (t : List ℕ) : (t.map fun x => [x]).count [i,j] = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp
  have hs' : (s.filter (· < 16)).Pairwise (· ≤ ·) := hs.sublist List.filter_sublist
  have hz : (if 0 ∈ s then [[2001]] else []).count [i,j] = 0 := by split <;> simp
  simp only [queries, List.flatMap_cons, List.flatMap_nil, List.count_append,
    hc, hu, hz, Pattern.count_len]
  simp [freq_pair hs' hij, List.count_filter, hij.trans hj, hj]

/-- Prime candidates include the lower endpoint of the ordinary sieve. -/
def levelPrimes (N i : ℕ) :=
  (primes N).filter fun a => level N a = i ∧ ordinary ≤ size N a

private theorem sift_eq (N : ℕ) (w : ℕ → ℝ) :
    sumAP N (small N ordinary) w = ∑ p ∈ V20.survivors N, w p := by
  rw [expand _ _ _ (is_prime N ordinary), V20.survivors, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have h : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬ q ∣ N-p := root_iff hp ordinary
  simp only [indicator, ← h, ite_mul, one_mul, zero_mul]

/-- On a survivor every prime factor passes the size restriction, including at level zero. -/
theorem count_level (hp : p ∈ V20.survivors N) (i : ℕ) :
    (marks N (N-p)).count i = ((levelPrimes N i).filter fun a => a ∣ N-p).card := by
  obtain ⟨hpool, hr⟩ := mem_filter.mp hp
  have hprime : p.Prime := (mem_filter.mp (mem_filter.mp hpool).1).2
  have hpos : 0 < N-p := zero_lt_one.trans hr.1
  have hlt : N-p < N := Nat.sub_lt (by omega) hprime.pos
  rw [Q04.count_marks]
  congr 1
  ext q
  simp only [levelPrimes, primes, mem_filter, mem_range]
  constructor
  · rintro ⟨hm, hi⟩
    obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hm
    exact ⟨⟨⟨(Nat.le_of_dvd hpos hd).trans_lt hlt, hq⟩, hi, hr.2 q hm⟩, hd⟩
  · rintro ⟨⟨⟨_, hq⟩, hi, _⟩, hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hq, hd, hpos.ne'⟩, hi⟩

/-- Sum over labelled prime pairs. Distinct levels force distinct primes. -/
def pairs (N i j : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ levelPrimes N i, ∑ b ∈ levelPrimes N j, f a b

private theorem mark_sum (hp : p ∈ V20.survivors N) (i j : ℕ) :
    pairs N i j (fun a b => mark N b (mark N a (fun _ => 1)) p) =
      ((marks N (N-p)).count i : ℝ) * (marks N (N-p)).count j := by
  have step (k : ℕ) (w : ℕ → ℝ) :
      (∑ a ∈ levelPrimes N k, mark N a w p) = ((marks N (N-p)).count k : ℝ) * w p := by
    rw [count_level hp]
    simp only [mark, ← sum_filter, sum_const, nsmul_eq_mul]
  simp only [pairs, step, ← mul_sum, mul_one]
  exact mul_comm _ _

/-- The multiplicity product is the sum of the doubly marked sifts. -/
theorem pairs_eq (N i j : ℕ) :
    sumAP N (small N ordinary) (fun p =>
      ((marks N (N-p)).count i : ℝ) * (marks N (N-p)).count j) =
    pairs N i j (fun a b => sumAP N (small N ordinary)
      (mark N b (mark N a (fun _ => 1)))) := by
  simp only [sift_eq, pairs]
  conv_rhs => enter [2, a]; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun p hp => (mark_sum hp i j).symm

/-- The two cutoffs may depend on both fixed primes. The inner cutoff may
also depend on the third prime, and is shared by all its fourth marks. -/
structure Plan (N : ℕ) where
  lo : ℕ → ℕ → ℝ
  u : ℕ → ℕ → ℕ → ℝ
  below : ∀ a b, lo a b ≤ ordinary
  inner : ∀ a b, ∀ q ∈ band N (lo a b) ordinary, u a b q ≤ size N q

/-- A single pair of cutoff rules may be used for every row. -/
def Plan.fixed {lo : ℝ} (h : lo ≤ ordinary) (u : ℕ → ℝ)
    (hu : ∀ q ∈ band N lo ordinary, u q ≤ size N q) : Plan N where
  lo := fun _ _ => lo
  u := fun _ _ => u
  below := fun _ _ => h
  inner := fun _ _ => hu

/-- The original two marks at the lowered cutoff. -/
def Plan.base (P : Plan N) (a b : ℕ) : ℝ :=
  restricted N (P.lo a b) (fun _ => 1) (a * b)

/-- Third marks are charged at their individual inner cutoffs. -/
def Plan.debit (P : Plan N) (a b : ℕ) : ℝ :=
  ∑ q ∈ band N (P.lo a b) ordinary,
    restricted N (P.u a b q) (fun _ => 1) (a * b * q)

/-- The fourth prime is strictly smaller than the third. -/
def Plan.credit (P : Plan N) (a b : ℕ) : ℝ :=
  ∑ q ∈ band N (P.lo a b) ordinary, ∑ l ∈ band N (P.u a b q) (size N q),
    restricted N (size N l) (fun _ => 1) (a * b * q * l)

/-- The two Buchstab steps have opposite signs. -/
def Plan.value (P : Plan N) (a b : ℕ) : ℝ :=
  P.base a b - P.debit a b + P.credit a b

/-- Distinct labels require no diagonal subtraction or symmetry factor. -/
theorem pair_sift_eq (P : Plan N) (hij : i ≠ j) :
    sumAP N (small N ordinary) (fun p =>
      ((marks N (N-p)).count i : ℝ) * (marks N (N-p)).count j) =
    pairs N i j P.value := by
  rw [pairs_eq]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  obtain ⟨ha, hi, hsa⟩ := mem_filter.mp ha
  obtain ⟨hb, hj, hsb⟩ := mem_filter.mp hb
  have hab : a ≠ b := fun e => hij (hi.symm.trans ((congrArg (level N) e).trans hj))
  exact two_marks (fun _ => 1) (mem_filter.mp ha).2 (mem_filter.mp hb).2 hab
    hsa hsb (P.below a b) (P.u a b) (P.inner a b)

/-- Exact evaluation of a positive ledger row with two different low labels. -/
theorem pair_row_eq (P : Plan N) {r : Row} (hk : r.key = [i,j]) (hs : r.sign = 1)
    (hij : i < j) (hj : j < 16) :
    sumAP N (small N ordinary) (weight N r) = pairs N i j P.value := by
  rw [← pair_sift_eq P hij.ne]
  refine congrArg (sumAP N (small N ordinary)) (funext fun p => ?_)
  have h : (marks N (N-p)).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  simp [weight, incidence, hk, hs, count_pair h hij hj]

private def ordered (k : List ℕ) (s : ℤ) : Bool :=
  match k with
  | [i,j] => decide (i < 25 → i ≤ j ∧ j < 16 ∧ s = 1)
  | _ => true

set_option maxRecDepth 8192 in
private theorem ordered_rows : ∀ r ∈ rows, ordered r.key r.sign = true := by decide +kernel

/-- For a ledger key made of actual levels, distinctness suffices. The table
itself certifies the order, low range and positive sign. -/
theorem pair_row_eq_of_mem (P : Plan N) {r : Row} (hr : r ∈ rows)
    (hk : r.key = [i,j]) (hi : i < 25) (hij : i ≠ j) :
    sumAP N (small N ordinary) (weight N r) = pairs N i j P.value := by
  have h := ordered_rows r hr
  rw [hk, ordered, decide_eq_true_eq] at h
  obtain ⟨hle, hj, hs⟩ := h hi
  exact pair_row_eq P hk hs (hle.lt_of_ne hij) hj

/-- Replace only the positive two-level rows, leaving the other terms to the caller. -/
def select (N : ℕ) (f : ℕ → ℕ → ℝ) (r : Row) (other : ℝ) : ℝ :=
  match r.key with
  | [i,j] => if r.sign = 1 ∧ i < j ∧ j < 16 then pairs N i j f else other
  | _ => other

/-- The switch, coarse pairs and repeated labels keep their original signed weight. -/
def row (N : ℕ) (f : ℕ → ℕ → ℝ) (r : Row) : ℝ :=
  select N f r (sumAP N (small N ordinary) (weight N r))

/-- Total contribution of just the selected pairs, in the original units. -/
def pairCharge (N : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (rows.map fun r => (r.amp : ℝ) * select N f r 0).sum / 10^7

/-- The original amplitude and normalization are applied to every signed row. -/
def ledger (N : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (rows.map fun r => (r.amp : ℝ) * row N f r).sum / 10^7

/-- Only positive rows enter the charge, with nonnegative amplitudes. -/
theorem pairCharge_nonneg {f : ℕ → ℕ → ℝ} (N : ℕ) (hf : ∀ a b, 0 ≤ f a b) :
    0 ≤ pairCharge N f := by
  refine div_nonneg (List.sum_nonneg ?_) (by norm_num)
  intro x hx
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  unfold select
  split
  · split
    · exact sum_nonneg fun a _ => sum_nonneg fun b _ => hf a b
    · exact le_rfl
  · exact le_rfl

/-- The third marks give a nonnegative debit. -/
theorem debit_nonneg (P : Plan N) : 0 ≤ pairCharge N P.debit :=
  pairCharge_nonneg N fun a b => sum_nonneg fun q _ =>
    (restricted_bounds (N := N) (fun _ => 1) (fun _ _ => zero_le_one)
      (P.u a b q) (a * b * q)).1

/-- Discarding the fourth marks always gives a valid lower bound. -/
theorem credit_nonneg (P : Plan N) : 0 ≤ pairCharge N P.credit :=
  pairCharge_nonneg N fun a b => sum_nonneg fun q _ => sum_nonneg fun l _ =>
    (restricted_bounds (N := N) (fun _ => 1) (fun _ _ => zero_le_one)
      (size N l) (a * b * q * l)).1

/-- The planned evaluation is exact on each individual row. -/
theorem row_eq (P : Plan N) (r : Row) :
    row N P.value r = sumAP N (small N ordinary) (weight N r) := by
  unfold row select
  split
  · rename_i i j hk
    split
    · rename_i h
      exact (pair_row_eq P hk h.1 h.2.1 h.2.2).symm
    · rfl
  · rfl

private theorem account_eq (P : Plan N) (rs : List Row) :
    (∑ p ∈ pool N, account N (N-p) rs) =
      (rs.map fun r => (r.amp : ℝ) * row N P.value r).sum := by
  induction rs with
  | nil => simp [account]
  | cons r rs ih =>
    have hx (p : ℕ) : account N (N-p) (r :: rs) =
        (r.amp : ℝ) * term N (N-p) r + account N (N-p) rs := by simp [account]
    simp only [hx, sum_add_distrib, ← mul_sum, ih, List.map_cons, List.sum_cons]
    rw [row_eq, row_pool]

/-- All signed terms are preserved when the ordinary pair rows are expanded. -/
theorem combined_eq (P : Plan N) :
    sumAP N (small N ordinary) (Joint.combined N) = ledger N P.value := by
  rw [Joint.on_pool, ledger, ← account_eq P]
  simp only [raw, sum_div]

/-- Exact signed criterion with no distributional hypotheses. -/
theorem pooled_iff (P : Plan N) (er : ℝ) :
    Joint.Pooled N er ↔ (R - 18 * er) * H N ≤ ledger N P.value := by
  rw [Joint.pooled_iff N er 0, ← euler, combined_eq P]

private theorem row_split (P : Plan N) (r : Row) :
    row N P.value r = row N P.base r - select N P.debit r 0 + select N P.credit r 0 := by
  unfold row select
  split
  · split
    · simp only [pairs, Plan.value, sum_add_distrib, sum_sub_distrib]
    · simp
  · simp

/-- The unmodified rows occur exactly once in the base ledger. -/
theorem signed_eq (P : Plan N) :
    sumAP N (small N ordinary) (Joint.combined N) =
      ledger N P.base - pairCharge N P.debit + pairCharge N P.credit := by
  rw [combined_eq P, ledger, ledger, pairCharge, pairCharge, ← sub_div, ← add_div]
  generalize rows = rs
  refine congrArg (fun x : ℝ => x / 10^7) ?_
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, ih, row_split P r, mul_add, mul_sub]
    abel

/-- A single signed comparison suffices for the entire pooled weight. -/
theorem pooled_iff_signed (P : Plan N) (er : ℝ) :
    Joint.Pooled N er ↔ (R - 18 * er) * H N ≤
      ledger N P.base - pairCharge N P.debit + pairCharge N P.credit := by
  rw [Joint.pooled_iff N er 0, ← euler, signed_eq P]

/-- The three bounds may be proved in aggregate across the selected rows. -/
theorem pooled_of_bounds (P : Plan N) {er L U C : ℝ} (h₂ : L ≤ ledger N P.base)
    (h₃ : pairCharge N P.debit ≤ U) (h₄ : C ≤ pairCharge N P.credit)
    (h : (R - 18 * er) * H N ≤ L - U + C) : Joint.Pooled N er :=
  (pooled_iff_signed P er).mpr (h.trans (add_le_add (sub_le_sub h₂ h₃) h₄))

end Article169.J16a
