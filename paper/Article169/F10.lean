import Article169.Thin

/-! The empty low-mark cell is the sieve at the sixteenth edge. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.F10
open Finset Real Tables Thin

variable {N p q m : ℕ}

/-- The ceiling puts a prime exactly on the edge in the upper interval. -/
theorem highStart_le_iff (hn : threshold ≤ N) (hq : q.Prime) :
    highStart N ≤ q ↔ 0.2945 ≤ log q / log N := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  rw [highStart, Cut.z, Nat.ceil_le, le_div_iff₀ (log_pos hN), ← log_rpow hp,
    log_le_log_iff (rpow_pos_of_pos hp _) (by exact_mod_cast hq.pos)]

/-- Sorting and removing repeated prime factors preserve the absence of low marks. -/
theorem low_nil_iff (hn : threshold ≤ N) :
    V20.low N m = [] ↔ ∀ q ∈ m.primeFactors, highStart N ≤ q := by
  constructor
  · intro h q hq
    have hm : level N q ∈ marks N m := by
      rw [marks, List.mem_insertionSort]
      exact List.mem_map.mpr ⟨q, List.mem_dedup.mpr
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq), rfl⟩
    have hl : 16 ≤ level N q := by
      by_contra! hlt
      have he : level N q ∈ V20.low N m :=
        List.mem_filter.mpr ⟨hm, decide_eq_true hlt⟩
      simp [h] at he
    apply (highStart_le_iff hn (Nat.prime_of_mem_primeFactors hq)).mpr
    have he := Top.edge_le (by decide : 15 < 24) (show 15 < level N q from hl)
    change (((589:ℚ)/2000 : ℚ) : ℝ) ≤ _ at he
    exact le_trans (by norm_num) he
  · intro h
    exact V20.low_nil fun q hq =>
      (highStart_le_iff hn (Nat.prime_of_mem_primeFactors hq)).mp (h q hq)

/-- The pool condition supplies a nonzero complement for prime factorization. -/
theorem mem_base_iff (hn : threshold ≤ N) :
    p ∈ K05.base N (highStart N) ↔ p ∈ Sift.pool N ∧ V20.low N (N-p) = [] := by
  rw [K05.base, mem_filter, low_nil_iff hn]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun q hq => le_of_not_gt fun hlt => ?_⟩
    obtain ⟨hq', hd, _⟩ := Nat.mem_primeFactors.mp hq
    exact h q (mem_filter.mpr ⟨mem_range.mpr hlt, hq'⟩) hd
  · rintro ⟨hp, h⟩
    have hm := (mem_filter.mp hp).2.1
    refine ⟨hp, fun q hq hd => ?_⟩
    obtain ⟨hlt, hq'⟩ := mem_filter.mp hq
    exact (mem_range.mp hlt).not_ge (h q (Nat.mem_primeFactors.mpr ⟨hq', hd, by omega⟩))

/-- The higher cutoff already implies ordinary roughness and zero low marks. -/
theorem emptyCell_eq (hn : threshold ≤ N) :
    emptyCell N = ((K05.base N (highStart N)) ∩ Exceptions.clean N).filter
      (fun p => ¬ Sector.high (N-p) N) := by
  ext p
  rw [emptyCell, mem_filter, few, mem_filter, core, mem_filter, mem_filter, mem_inter,
    mem_base_iff hn]
  constructor
  · rintro ⟨⟨⟨hc, hr, hh⟩, _⟩, he⟩
    have hp : p ∈ Sift.pool N := mem_filter.mpr
      ⟨(mem_sdiff.mp hc).1, hr.1, (Exceptions.conditions hc hr).2.2.1⟩
    exact ⟨⟨⟨hp, he⟩, hc⟩, hh⟩
  · rintro ⟨⟨⟨hp, he⟩, hc⟩, hh⟩
    have hr : rough N (N-p) := by
      refine ⟨(mem_filter.mp hp).2.1, fun q hq => ?_⟩
      have hl := (low_nil_iff hn).mp he q hq
      exact le_trans (by norm_num : (100 : ℝ)/1149 ≤ 0.2945)
        ((highStart_le_iff hn (Nat.prime_of_mem_primeFactors hq)).mp hl)
    exact ⟨⟨⟨hc, hr, hh⟩, by simp [smallCount, he]⟩, he⟩

/-- An angular point cannot be a high semiprime, regardless of its rank. -/
theorem piece_zero_subset (N i : ℕ) : piece N i 0 ⊆ emptyCell N := by
  intro p hp
  obtain ⟨ha, _, hz⟩ := mem_filter.mp hp
  obtain ⟨hl, hs⟩ := mem_filter.mp ha
  obtain ⟨hc, hr, ht⟩ := mem_filter.mp hl
  have hh : ¬ Sector.high (N-p) N := by
    rintro ⟨r, q, hr', hq, hle, he, _⟩
    exact ht (Or.inr ⟨r, q, hr', hq, hle, he⟩)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hc, hr, hh⟩, hs⟩,
    List.length_eq_zero_iff.mp hz⟩

theorem piece_three_zero (hp : p ∈ piece N 3 0) : p ∈ emptyCell N :=
  piece_zero_subset N 3 hp

end Article169.F10
