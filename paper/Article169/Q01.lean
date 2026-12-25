import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q01
open Tables

def roughNext (N m : ℕ) : Prop :=
  1 < m ∧ ∀ p ∈ m.primeFactors, (21 : ℝ) / 200 ≤ Real.log p / Real.log N

def root : Row := ⟨[], 1, 180000000, 0, 0⟩
def sw : Row := ⟨[2001], 1, 53207547, 0, 0⟩

theorem level_zero_iff (N p : ℕ) :
    level N p = 0 ↔ Real.log p / Real.log N < (21 : ℝ) / 200 := by
  have first : ((edges.getD 1 0 : ℚ) : ℝ) = (21 : ℝ) / 200 := by
    change ((21 / 200 : ℚ) : ℝ) = _
    norm_num
  rw [level, Finset.card_eq_zero, Finset.filter_eq_empty_iff, ← first]
  constructor
  · intro h
    exact lt_of_not_ge (h (x := 0) (Finset.mem_range.mpr (by decide)))
  · intro h i hi
    apply not_le_of_gt
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact h
    have h₁ : 1 < edges.length := by rw [bands.1]; decide
    have hi' : i + 1 < edges.length := by
      rw [bands.1]
      exact Nat.succ_lt_succ (Finset.mem_range.mp hi)
    apply h.trans
    rw [List.getD_eq_getElem edges 0 h₁, List.getD_eq_getElem edges 0 hi']
    exact_mod_cast List.pairwise_iff_getElem.mp bands.2.1 1 (i + 1) h₁ hi'
      (Nat.succ_lt_succ hpos)

theorem roughNext_iff (N m : ℕ) :
    roughNext N m ↔ rough N m ∧ 0 ∉ marks N m := by
  rw [marks, List.mem_insertionSort]
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨⟨hm, fun p hp => le_trans (by norm_num) (h p hp)⟩, ?_⟩
    intro hz
    obtain ⟨p, hp, hl⟩ := List.mem_map.mp hz
    have hn : m ≠ 0 := by omega
    obtain ⟨hpr, hd⟩ := (Nat.mem_primeFactorsList hn).mp (List.mem_dedup.mp hp)
    exact (level_zero_iff N p).mp hl |>.not_ge
      (h p (Nat.mem_primeFactors.mpr ⟨hpr, hd, hn⟩))
  · rintro ⟨hr, hz⟩
    refine ⟨hr.1, fun p hp => le_of_not_gt fun h => hz ?_⟩
    obtain ⟨hpr, hd, hn⟩ := Nat.mem_primeFactors.mp hp
    exact List.mem_map.mpr ⟨p, List.mem_dedup.mpr
      ((Nat.mem_primeFactorsList hn).mpr ⟨hpr, hd⟩), (level_zero_iff N p).mpr h⟩

private theorem special_count (s k : List ℕ) (hk : k = [] ∨ k = [2001]) :
    (queries s).count k = ([[]] : List (List ℕ)).count k +
      (if 0 ∈ s then [[2001]] else []).count k := by
  let t := s.filter (· < 16)
  have hf : ([1,2,3,4].flatMap (fun n => t.sublistsLen n)).count k = 0 := by
    apply List.count_eq_zero.mpr
    intro h
    obtain ⟨n, hn, hsub⟩ := List.mem_flatMap.mp h
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hsub
    rcases hk with rfl | rfl
    · simp at hn hlen
      omega
    · have hmem : 2001 ∈ t := hsub.subset (by simp)
      simp [t] at hmem
  have hc : ((t.map coarse).sublistsLen 2).count k = 0 := by
    apply List.count_eq_zero.mpr
    intro h
    have hlen := (List.mem_sublistsLen.mp h).2
    rcases hk with rfl | rfl <;> simp at hlen
  have hu : ((s.filter fun i => 16 ≤ i ∧ i < 24).map fun i => [i]).count k = 0 := by
    apply List.count_eq_zero.mpr
    rcases hk with rfl | rfl <;> simp
  dsimp only [t] at hf hc
  simp only [queries, List.count_append, hf, hc, hu, Nat.add_zero]

theorem root_term (N m : ℕ) :
    term N m root = if rough N m then (1 : ℝ) else 0 := by
  have h := special_count (marks N m) [] (Or.inl rfl)
  unfold term incidence
  by_cases hz : 0 ∈ marks N m <;> simp [root, h, hz]

theorem switch_term (N m : ℕ) :
    term N m sw = (if roughNext N m then (1 : ℝ) else 0) -
      (if rough N m then 1 else 0) := by
  have h := special_count (marks N m) [2001] (Or.inr rfl)
  unfold term incidence
  by_cases hr : rough N m
  · by_cases hz : 0 ∈ marks N m <;> simp [sw, h, hr, hz, roughNext_iff]
  · simp [hr, roughNext_iff]

theorem switch_sum (N : ℕ) :
    rowSum N sw = (∑ p ∈ primes N, if roughNext N (N-p) then (1 : ℝ) else 0) -
      rowSum N root := by
  simp only [rowSum, switch_term, root_term, Finset.sum_sub_distrib]

theorem switch_count (N : ℕ) :
    rowSum N sw = (((primes N).filter fun p => roughNext N (N-p)).card : ℝ) -
      (((primes N).filter fun p => rough N (N-p)).card : ℝ) := by
  simp only [rowSum, switch_term, Finset.sum_sub_distrib, Finset.sum_boole]

end Article169.Q01
