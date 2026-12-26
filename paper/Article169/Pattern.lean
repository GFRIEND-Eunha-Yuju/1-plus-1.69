import Article169.Weight

/-! A kernel-computable evaluation of the signed table. Count a prescribed
subsequence without ever constructing the list of all subsequences. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Article169.Pattern
open Tables

def freq : List ℕ → List ℕ → ℕ
  | _, [] => 1
  | [], _::_ => 0
  | x::xs, y::ys => freq xs (y::ys) + (if x == y then freq xs ys else 0)

theorem freq_eq (s k : List ℕ) :
    freq s k = (s.sublistsLen k.length).count k := by
  induction s generalizing k with
  | nil =>
    cases k with
    | nil => simp [freq]
    | cons y ys =>
      rw [List.count_eq_zero_of_not_mem (by simp)]
      rfl
  | cons x xs ih =>
    cases k with
    | nil => simp [freq]
    | cons y ys =>
      rw [freq, ih, ih, List.length_cons, List.sublistsLen_succ_cons,
        List.count_append]
      by_cases h : x = y
      · subst y
        rw [List.count_map_of_injective _ (List.cons x) (fun _ _ h => (List.cons.inj h).2)]
        simp
      · have hnot : y::ys ∉ (xs.sublistsLen ys.length).map (List.cons x) := by
          simp [h]
        rw [List.count_eq_zero_of_not_mem hnot]
        simp [h]

theorem count_len (s k : List ℕ) (n : ℕ) :
    (s.sublistsLen n).count k = if k.length == n then freq s k else 0 := by
  by_cases h : k.length = n
  · subst n; simp [freq_eq]
  · rw [List.count_eq_zero_of_not_mem (by simp [List.mem_sublistsLen,h])]
    simp [h]

def fast (s k : List ℕ) : ℕ :=
  let t := s.filter (· < 16)
  ([[]] : List (List ℕ)).count k + (if 0 ∈ s then [[2001]] else []).count k +
    ((if k.length == 1 then freq t k else 0) +
    ((if k.length == 2 then freq t k else 0) +
    ((if k.length == 3 then freq t k else 0) +
    ((if k.length == 4 then freq t k else 0) + 0)))) +
    (if k.length == 2 then freq (t.map coarse) k else 0) +
    ((s.filter fun i => 16 ≤ i ∧ i < 24).map fun i => [i]).count k

theorem fast_eq (s k : List ℕ) : fast s k = (queries s).count k := by
  simp only [fast,queries,List.flatMap_cons,List.flatMap_nil,List.count_append,count_len,
    List.count_nil]

def score (s : List ℕ) : ℤ :=
  (rows.map fun r => (r.amp:ℤ) *
    ((if r.key == [2001] then -r.sign else r.sign) * (fast s r.key:ℤ))).sum

theorem score_eq (s : List ℕ) : score s = units s := by
  simp only [score,units,incidence,fast_eq]

end Article169.Pattern
