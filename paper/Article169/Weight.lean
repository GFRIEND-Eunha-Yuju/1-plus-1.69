import Article169.Ledger
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
noncomputable section
open scoped Classical
namespace Article169.Tables

def level (N p : ℕ) : ℕ :=
  ((Finset.range 24).filter (fun i => ((edges.getD (i+1) 0:ℚ):ℝ) ≤
    Real.log p / Real.log N)).card
def rough (N m : ℕ) := 1 < m ∧ ∀ p ∈ m.primeFactors,
  (100:ℝ)/1149 ≤ Real.log p / Real.log N
def marks (N m : ℕ) :=
  (m.primeFactorsList.dedup.map (level N)).insertionSort (· ≤ ·)
def coarse (n : ℕ) : ℕ :=
  100 + [0,0,0,1,1,2,2,3,4,5,6,7,8,9,10,11].getD n 0

/-- Nonzero terms of the raw, untruncated weight. Repeated band labels
correspond to distinct prime factors. The empty key contributes 18. -/
def queries (s : List ℕ) : List (List ℕ) :=
  let t := s.filter (· < 16)
  [[]] ++ (if 0 ∈ s then [[2001]] else []) ++
    [1,2,3,4].flatMap (fun n => t.sublistsLen n) ++
    (t.map coarse).sublistsLen 2 ++
    ((s.filter fun i => 16 ≤ i ∧ i < 24).map fun i => [i])
def incidence (q : List (List ℕ)) (r : Row) : ℤ :=
  (if r.key == [2001] then -r.sign else r.sign) * (q.count r.key : ℤ)
def units (s : List ℕ) : ℤ :=
  let q := queries s
  (rows.map fun r => (r.amp:ℤ) * incidence q r).sum

theorem cap1 : ∀ i, i < 25 → units [i] ≤ 180000000 := by decide +kernel
theorem cap2 : ∀ i, i < 25 → ∀ j, j < 25 → units [i,j] ≤ 180000000 := by decide +kernel

def W (N m : ℕ) : ℝ :=
  if rough N m then (units (marks N m):ℝ) / 10^7 else 0

theorem cap (N m : ℕ) (h : Two m) : W N m ≤ 18 := by
  have hl : m.primeFactorsList.length ≤ 2 := by
    rcases h with hp | ⟨r,q,hr,hq,_,rfl⟩
    · simp [Nat.primeFactorsList_prime hp]
    · rw [(Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).length_eq]
      simp [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hq]
  have hs : (marks N m).length ≤ 2 := by
    simp only [marks, List.length_insertionSort, List.length_map]
    exact le_trans (List.dedup_sublist _).length_le hl
  have hb : ∀ i ∈ marks N m, i < 25 := by
    intro i hi
    rw [marks, List.mem_insertionSort] at hi
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hi
    unfold level
    exact lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp)
  have ub : units (marks N m) ≤ 180000000 := by
    generalize marks N m = s at *
    match s with
    | [] => decide +kernel
    | [i] => exact cap1 i (hb i (by simp))
    | [i,j] => exact cap2 i (hb i (by simp)) j (hb j (by simp))
    | _::_::_::_ => simp at hs
  unfold W
  split
  · have hu : (units (marks N m):ℝ) ≤ 180000000 := by exact_mod_cast ub
    linarith
  · norm_num
end Article169.Tables
