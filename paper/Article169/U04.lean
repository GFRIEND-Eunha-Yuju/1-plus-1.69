import Article169.Joint

/-! Sparse signed weights and pointwise deductions for the prime pool. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

namespace Article169.U04
open Tables Sift Joint

def active (N p : ℕ) : List Row :=
  rows.filter fun r => decide (r.key ≠ [] ∧ (queries (marks N (N-p))).count r.key ≠ 0)

theorem mem_active (N p : ℕ) (r : Row) :
    r ∈ active N p ↔ r ∈ rows ∧ r.key ≠ [] ∧ (queries (marks N (N-p))).count r.key ≠ 0 := by
  simp only [active, List.mem_filter, decide_eq_true_eq]

theorem active_nodup (N p : ℕ) : ((active N p).map Row.key).Nodup :=
  shape.2.1.sublist ((List.filter_sublist (l := rows)).map Row.key)

/-- Each charge includes the query multiplicity and the switch sign. -/
def rowCharge (N p : ℕ) (r : Row) : ℝ := (r.amp : ℝ) * weight N r p / 10^7

def correction (N p : ℕ) : ℝ := ((active N p).map (rowCharge N p)).sum

def negativePart (N p : ℕ) : ℝ :=
  ((active N p).map fun r => max (-(rowCharge N p r)) 0).sum

private def firstRow : Row := rows.head (by decide)

private theorem rows_eq : rows = firstRow :: rows.tail := rfl

private theorem scaled (N p : ℕ) (xs : List Row) :
    (((xs.map fun r => (r.amp : ℤ) * incidence (queries (marks N (N-p))) r).sum : ℤ) : ℝ) /
      10^7 = (xs.map (rowCharge N p)).sum := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih, Int.cast_mul, Int.cast_natCast]
    rfl

private theorem keep_active (N p : ℕ) (xs : List Row) (h : [] ∉ xs.map Row.key) :
    (xs.map (rowCharge N p)).sum =
      ((xs.filter fun r => decide (r.key ≠ [] ∧
        (queries (marks N (N-p))).count r.key ≠ 0)).map (rowCharge N p)).sum := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hk := Ne.symm h.1
    by_cases hc : (queries (marks N (N-p))).count r.key = 0
    · have hz : rowCharge N p r = 0 := by simp [rowCharge, weight, incidence, hc]
      simp only [List.filter_cons, hc, ne_eq, not_true_eq_false, and_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hz, zero_add, ih h.2]
    · simp only [List.filter_cons, decide_eq_true (And.intro hk hc), ↓reduceIte,
        List.map_cons, List.sum_cons, ih h.2]

theorem combined_eq (N p : ℕ) : combined N p = 18 + correction N p := by
  have hd := shape.2.1
  rw [rows_eq, List.map_cons, List.nodup_cons] at hd
  have he : firstRow.key = [] := rfl
  have hr : rowCharge N p firstRow = 18 := by
    have hs : firstRow.sign = 1 := rfl
    have ha : firstRow.amp = 180000000 := rfl
    norm_num [rowCharge, weight, incidence, he, hs, ha, Q07.query_empty_count]
  unfold combined units correction active
  rw [scaled, rows_eq, List.map_cons, List.sum_cons, hr, keep_active N p rows.tail hd.1]
  rw [List.filter_cons]
  simp only [he, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem neg_sum_le (f : Row → ℝ) (xs : List Row) :
    -(xs.map f).sum ≤ (xs.map fun r => max (-(f r)) 0).sum := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, neg_add]
    exact add_le_add (le_max_left _ _) ih

/-- Cancel all signs before charging the least nonnegative pointwise deduction. -/
theorem net_deduction (N p : ℕ) :
    max (-(correction N p)) 0 ≤ negativePart N p ∧
    ∀ d : ℝ, max (-(correction N p)) 0 ≤ d ↔ 0 ≤ d ∧ 18 - d ≤ combined N p := by
  constructor
  · refine max_le (neg_sum_le (rowCharge N p) (active N p)) ?_
    exact List.sum_nonneg (fun x hx => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      exact le_max_right _ _)
  · intro d
    rw [max_le_iff, combined_eq, and_comm]
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith only [h]

theorem combined_lower (N p : ℕ) : 18 - negativePart N p ≤ combined N p := by
  rw [combined_eq, sub_eq_add_neg]
  exact add_le_add le_rfl (neg_le.mp (neg_sum_le (rowCharge N p) (active N p)))

theorem pooled_iff (N : ℕ) (er : ℝ) :
    Pooled N er ↔ (R - 18 * er) * H N ≤
      ∑ p ∈ pool N, indicator (small N ordinary) (N-p) * (18 + correction N p) := by
  rw [Joint.pooled_iff N er 0, ← euler, expand _ _ _ (is_prime N ordinary)]
  simp only [combined_eq]

/-- It suffices to pay only the active negative charges on surviving primes. -/
theorem pooled_of_negativePart (N : ℕ) (er : ℝ)
    (h : (R - 18 * er) * H N ≤
      ∑ p ∈ pool N, indicator (small N ordinary) (N-p) * (18 - negativePart N p)) :
    Pooled N er := by
  apply (pooled_iff N er).2
  refine h.trans (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [← combined_eq]
    exact combined_lower N p
  · unfold indicator
    split <;> simp

end Article169.U04
