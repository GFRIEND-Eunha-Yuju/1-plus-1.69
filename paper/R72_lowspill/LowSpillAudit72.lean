import R71A15

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.LowSpillAudit72
open Finset Sift Anchor57 Base59 Base57 Charge55 R70A15 R71A15
variable {N p : ℕ}

/-- A point in the `clean \ single` summation domain cannot be in `BQ19.positive`.
The latter is definitionally filtered by `Base59.single`. -/
theorem not_positive_of_mem_sdiff
    (hp : p ∈ Base57.clean N \ Base59.single N) :
    p ∉ BQ19.positive N := by
  intro hpos
  exact (mem_sdiff.mp hp).2 (mem_filter.mp hpos).1

/-- The singleton-card branch of `lowBonus` is absent from its summation domain. -/
theorem card_ne_one_of_mem_sdiff
    (hp : p ∈ Base57.clean N \ Base59.single N) :
    (start N p).card ≠ 1 := by
  intro hc
  apply (mem_sdiff.mp hp).2
  exact mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hc⟩

/-- Every summand used by `lowSpill` is zero. -/
theorem lowBonus_zero_of_mem_sdiff
    (hp : p ∈ Base57.clean N \ Base59.single N) :
    lowBonus N p = 0 := by
  have hpos : p ∉ BQ19.positive N := not_positive_of_mem_sdiff hp
  have hone : (start N p).card ≠ 1 := card_ne_one_of_mem_sdiff hp
  by_cases hzero : (start N p).card = 0
  · simp [lowBonus, hzero, hpos]
  · simp [lowBonus, hzero, hone]

/-- The current `lowSpill` definition is identically zero. -/
theorem lowSpill_eq_zero (N : ℕ) :
    lowSpill N = 0 := by
  unfold lowSpill
  exact sum_eq_zero fun p hp ↦ lowBonus_zero_of_mem_sdiff hp

/-- The independent marked slice does have a positive lower bound once the
uniform error estimate is supplied. This is a statement about `markedSpill`,
not about the identically-zero `lowSpill`. -/
theorem markedSpill_positive_of_uniform
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0 < R70A15.markedSpill N := by
  have hm := R70A15.marked_lower hn he
  have herr := Band55.small_error hn hb
  have hp := P13.hpos (above hn)
  linarith

/-- The positive marked slice transfers to `Finish67.spill` through the
already-proved subset inclusions. -/
theorem markedSpill_positive_finish
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0 < Finish67.spill N := by
  exact lt_of_lt_of_le (markedSpill_positive_of_uniform hn he hb)
    ((R70A15.marked_le_outside hn).trans (R70A15.outside_le_spill hn))

/-- No strictly positive uniform lower bound can hold for the current definition. -/
theorem no_uniform_strict_positive_lower :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, c ≤ lowSpill N := by
  rintro ⟨c, hc, hall⟩
  have hzero := hall 0
  rw [lowSpill_eq_zero] at hzero
  linarith

/-- Consequently `Finish67.spill` is unchanged by the R71A15 low term. -/
theorem finish67_combined
    (hn : threshold ≤ N) (he : Even N) :
    0.014804239400575 * H N - 23.9307399 * totalErr N + lowSpill N <
      Finish67.spill N := by
  simpa [lowSpill_eq_zero] using Article169.Spill70.spill hn he

theorem spill_with_low_eq_spill
    (hn : threshold ≤ N) (he : Even N) :
    0.014804239400575 * H N - 23.9307399 * totalErr N + lowSpill N <
      Finish67.spill N ↔
    0.014804239400575 * H N - 23.9307399 * totalErr N <
      Finish67.spill N := by
  rw [lowSpill_eq_zero]
  norm_num

end Article169.LowSpillAudit72

#print axioms Article169.LowSpillAudit72.not_positive_of_mem_sdiff
#print axioms Article169.LowSpillAudit72.card_ne_one_of_mem_sdiff
#print axioms Article169.LowSpillAudit72.lowBonus_zero_of_mem_sdiff
#print axioms Article169.LowSpillAudit72.lowSpill_eq_zero
#print axioms Article169.LowSpillAudit72.markedSpill_positive_of_uniform
#print axioms Article169.LowSpillAudit72.markedSpill_positive_finish
#print axioms Article169.LowSpillAudit72.no_uniform_strict_positive_lower
#print axioms Article169.LowSpillAudit72.finish67_combined
#print axioms Article169.LowSpillAudit72.spill_with_low_eq_spill
