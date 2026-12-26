import Route57.Base57

/-! Signed moments up to order three and the exact residual of order four. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.BG20
open Finset Sift Tables Pattern

/-- The signed keys, including the reversal of the first-band switch. -/
def ledger : List (List ℕ × ℤ) :=
  rows.map fun r => (r.key, (r.amp : ℤ) * (if r.key == [2001] then -r.sign else r.sign))

def triples := ledger.filter fun e => e.1.length == 3

/-- Counts at the two endpoints of the ordinary support test. -/
theorem triple_counts :
    triples.length = 86 ∧
    triples.all (fun e => decide (e.2 < 0)) = true ∧
    (triples.filter fun e => decide (T16.cost T16.upper e.1 ≤ T16.budget)).length = 34 ∧
    (triples.filter fun e => decide (T16.cost T16.lower e.1 ≤ T16.budget)).length = 75 := by
  decide +kernel

def throughThree (s : List ℕ) : ℤ :=
  ((ledger.filter fun e => decide (e.1.length ≤ 3)).map
    fun e => e.2 * (fast s e.1 : ℤ)).sum

private theorem separate (l : List (List ℕ × ℤ)) (f : List ℕ × ℤ → ℤ) :
    (l.map f).sum =
      ((l.filter fun e => decide (e.1.length ≤ 3)).map f).sum +
      ((l.filter fun e => decide (3 < e.1.length)).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a.1.length ≤ 3
    · simp [h, Nat.not_lt.mpr h, ih, add_assoc]
    · simp [h, Nat.lt_of_not_ge h, ih, add_left_comm]

/-- The unique omitted key counts three zero labels followed by a one. -/
theorem exact_fourth (s : List ℕ) :
    units s = throughThree s +
      30150000 * (freq (s.filter (· < 16)) [0,0,0,1] : ℤ) := by
  have hc : ledger.filter (fun e => decide (3 < e.1.length)) =
      [([0,0,0,1],30150000)] := by decide +kernel
  have ha : [0,0,0,1] ∉ ((s.filter fun i => 16 ≤ i ∧ i < 24).map fun i => [i]) := by
    simp
  have hf : fast s [0,0,0,1] = freq (s.filter (· < 16)) [0,0,0,1] := by
    unfold fast
    rw [List.count_eq_zero_of_not_mem ha]
    split <;> simp
  have he : units s = (ledger.map fun e => e.2 * (fast s e.1 : ℤ)).sum := by
    rw [← Pattern.score_eq]
    simp only [Pattern.score, ledger, List.map_map, Function.comp_def, mul_assoc]
  rw [he, separate, hc]
  simp only [throughThree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, hf]

/-- Appending a prescribed last label consumes its cost from the unused budget. -/
theorem append_cost (s k : List ℕ) (i : ℕ) (hp : 0 < X08.pr i) :
    freq s (k ++ [i]) ≤
      ((s.map X08.pr).sum - (k.map X08.pr).sum) / X08.pr i * freq s k := by
  induction s generalizing k with
  | nil => cases k <;> simp [freq]
  | cons x s ih =>
    cases k with
    | nil =>
      have h := ih []
      simp only [List.nil_append, List.map_nil, List.sum_nil, Nat.sub_zero, freq,
        mul_one] at h
      by_cases hx : x = i
      · subst x
        simp only [List.nil_append, List.map_nil, List.sum_nil, List.map_cons,
          List.sum_cons, Nat.sub_zero, freq, beq_self_eq_true, ↓reduceIte,
          mul_one, Nat.add_div_left _ hp]
        omega
      · simp [freq, hx]
        exact h.trans (Nat.div_le_div_right (Nat.le_add_left _ _))
    | cons y k =>
      have h := ih (y::k)
      have hm : (s.map X08.pr).sum - ((y::k).map X08.pr).sum ≤
          ((x::s).map X08.pr).sum - ((y::k).map X08.pr).sum := by
        simp only [List.map_cons, List.sum_cons]
        omega
      rw [List.cons_append] at h
      by_cases hx : x = y
      · subst x
        simp only [List.cons_append, freq]
        simp only [beq_self_eq_true, ↓reduceIte, mul_add]
        refine Nat.add_le_add ?_ ?_
        · exact h.trans (Nat.mul_le_mul_right _ (Nat.div_le_div_right hm))
        · simpa only [List.map_cons, List.sum_cons, Nat.add_sub_add_left] using ih k
      · simp only [List.cons_append, freq]
        simpa [hx] using h.trans (Nat.mul_le_mul_right _ (Nat.div_le_div_right hm))

/-- At most seven choices of a last label one can follow a fixed zero triple. -/
theorem fourth_le (s : List ℕ) (hb : (s.map X08.pr).sum < 1149) :
    freq s [0,0,0,1] ≤ 7 * freq s [0,0,0] := by
  have h := append_cost s [0,0,0] 1 (by decide)
  change freq s [0,0,0,1] ≤ ((s.map X08.pr).sum - 300) / 120 * freq s [0,0,0] at h
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

/-- The budget alone permits equality in the factor seven. -/
theorem fourth_sharp :
    let s : List ℕ := [0,0,0,1,1,1,1,1,1,1]
    (s.map X08.pr).sum < 1149 ∧ freq s [0,0,0,1] = 7 ∧ freq s [0,0,0] = 1 := by
  decide +kernel

/-- Sum of the signed rows through degree three on the actual survivor pool. -/
def thirdSum (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, (throughThree (V20.low N (N-p)) : ℝ) / 10^7

def zeroTriples (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, (freq (V20.low N (N-p)) [0,0,0] : ℝ)

/-- Exact fourth-order correction on the unmodified survivor pool. -/
theorem signed_fourth (N : ℕ) :
    sumAP N (small N ordinary) (Joint.combined N) - thirdSum N =
      ∑ p ∈ V20.survivors N, 3.015 * (freq (V20.low N (N-p)) [0,0,0,1] : ℝ) := by
  rw [Joint.on_pool]
  have hw : ∑ p ∈ pool N, W N (N-p) = ∑ p ∈ V20.survivors N, W N (N-p) :=
    (sum_filter_of_ne fun p _ hp => by by_contra hr; simp [W, hr] at hp).symm
  rw [hw, thirdSum, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [W, ite_eq_left (mem_filter.mp hp).2, V20.units_low, exact_fourth]
  have hv : (V20.low N (N-p)).filter (· < 16) = V20.low N (N-p) := by
    simp [V20.low, List.filter_filter]
  rw [hv]
  push_cast
  ring

/-- The signed sum differs from its third-order truncation by a nonnegative
amount controlled by one of the 34 fully supported triples. -/
theorem signed_gap (N : ℕ) :
    let gap := sumAP N (small N ordinary) (Joint.combined N) - thirdSum N
    0 ≤ gap ∧ gap ≤ 21.105 * zeroTriples N := by
  dsimp only
  rw [signed_fourth]
  refine ⟨sum_nonneg fun _ _ => by positivity, ?_⟩
  rw [zeroTriples, mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp', hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hp').1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have h := fourth_le _ (BD16.low_cost hm hr)
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hc
  linarith only [hc]

end Article169.BG20

