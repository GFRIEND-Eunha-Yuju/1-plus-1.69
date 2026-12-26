import Article169.Stops

/-! A uniform bound for the signed weight before any sieving. -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.V08
open Tables Sift Joint

/-- Four families of sublists, coarse pairs and upper singletons each cost
at most a fourth power. There are at most two further keys. -/
theorem queries_length_le (xs : List ℕ) :
    (queries xs).length ≤ 2 + 6 * (xs.length + 1)^4 := by
  have hc (k : ℕ) (hk : k ≤ 4) :
      (xs.filter (· < 16)).length.choose k ≤ (xs.length + 1)^4 :=
    (Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left ((List.length_filter_le _ _).trans (Nat.le_succ _)) k).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hk))
  have hu : (xs.filter fun i => 16 ≤ i ∧ i < 24).length ≤ (xs.length + 1)^4 :=
    (List.length_filter_le _ _).trans
      ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))
  have hz : (if 0 ∈ xs then [[2001]] else [] : List (List ℕ)).length ≤ 1 := by
    split <;> decide
  have h₁ := hc 1 (by decide)
  have h₂ := hc 2 (by decide)
  have h₃ := hc 3 (by decide)
  have h₄ := hc 4 (by decide)
  simp only [queries, List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.length_sublistsLen, List.length_map, List.length_cons, List.length_nil]
  omega

theorem abs_incidence_le (q : List (List ℕ)) (r : Row) (hr : r ∈ rows) :
    |incidence q r| ≤ (q.length : ℤ) := by
  have hs : |(if r.key == [2001] then -r.sign else r.sign)| = 1 := by
    split <;> simp only [abs_neg, Q12.row_abs_sign r hr]
  rw [incidence, abs_mul, hs, one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast (show q.count r.key ≤ q.length from List.count_le_length)

set_option maxRecDepth 8192 in
theorem abs_units_le (xs : List ℕ) :
    |units xs| ≤ 7203093156 * ((queries xs).length : ℤ) := by
  have aux (rs : List Row) (hr : ∀ r ∈ rs, r ∈ rows) :
      |(rs.map fun r => (r.amp : ℤ) * incidence (queries xs) r).sum| ≤
        ((rs.map Row.amp).sum : ℤ) * (queries xs).length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih fun s hs => hr s (List.mem_cons_of_mem _ hs)))
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (abs_incidence_le _ r (hr r List.mem_cons_self))
        (Int.natCast_nonneg _)
  have h := aux rows fun _ hr => hr
  have ha : (rows.map Row.amp).sum = 7203093156 := by decide +kernel
  rw [ha, Nat.cast_ofNat] at h
  exact h

/-- Each distinct prime contributes one mark, even below the sieve cutoff. -/
theorem marks_length_eq (N m : ℕ) : (marks N m).length = m.primeFactors.card := by
  rw [marks, List.length_insertionSort, List.length_map, Nat.primeFactors,
    ← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]

def bound (k : ℕ) : ℝ := 721 * (2 + 6 * ((k : ℝ) + 1)^4)

theorem bound_nonneg (k : ℕ) : 0 ≤ bound k := by
  unfold bound
  positivity

theorem abs_combined_le_card (N p : ℕ) :
    |combined N p| ≤ bound (N - p).primeFactors.card := by
  let xs := marks N (N - p)
  have hu : |(units xs : ℝ)| ≤ 7203093156 * ((queries xs).length : ℝ) := by
    exact_mod_cast abs_units_le xs
  have hq : ((queries xs).length : ℝ) ≤ 2 + 6 * ((xs.length : ℝ) + 1)^4 := by
    exact_mod_cast queries_length_le xs
  rw [combined, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10^7),
    ← marks_length_eq N (N - p), bound]
  change |(units xs : ℝ)| / 10^7 ≤ 721 * (2 + 6 * ((xs.length : ℝ) + 1)^4)
  linarith only [hu, hq, Nat.cast_nonneg (α := ℝ) (queries xs).length]

theorem abs_combined_le {N p : ℕ} (hp : p ∈ pool N) :
    |combined N p| ≤ bound (Nat.log 2 N) := by
  refine (abs_combined_le_card N p).trans ?_
  unfold bound
  gcongr
  exact U06.factors_le_log N p hp

theorem abs_ap_le (N : ℕ) {d : ℕ} (hd : 0 < d) :
    |ap N (combined N) d| ≤ bound (Nat.log 2 N) * ((N : ℝ) / d) :=
  U03.abs_ap_le hd (bound_nonneg _) fun _ hp => abs_combined_le hp

theorem abs_ap_sub_le (N : ℕ) {d : ℕ} (hd : 0 < d) (M : ℝ) :
    |ap N (combined N) d - M / Nat.totient d| ≤
      bound (Nat.log 2 N) * ((N : ℝ) / d) + |M| / Nat.totient d :=
  U03.abs_ap_sub_le hd (bound_nonneg _) (fun _ hp => abs_combined_le hp) M

end Article169.V08
