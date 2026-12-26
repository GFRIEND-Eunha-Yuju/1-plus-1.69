import Article169.Thin

/-! Unconditional inclusions for the clean, low-mark and angular supports. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.F01
open Finset

variable {N p : ℕ}

/-- Every high-sector witness gives a two-prime factorization. -/
theorem live_subset_core (N : ℕ) : Angle.live N ⊆ Thin.core N := by
  intro p hp
  obtain ⟨hc, hr, ht⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hc, hr, ?_⟩
  rintro ⟨r, q, hr', hq, hle, hm, _⟩
  exact ht (Or.inr ⟨r, q, hr', hq, hle, hm⟩)

/-- The low-mark restriction is identical on the two supports. -/
theorem angles_subset_few (N : ℕ) : Thin.angles N ⊆ Thin.few N := by
  intro p hp
  obtain ⟨hl, hs⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨live_subset_core N hl, hs⟩

/-- Cleanness excludes divisors of N, and roughness excludes the unit complement. -/
theorem core_subset_survivors (N : ℕ) : Thin.core N ⊆ V20.survivors N := by
  intro p hp
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  have hnd := (Exceptions.conditions hc hr).2.2.1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hr.1, hnd⟩, hr⟩

theorem core_subset_keep (N : ℕ) : Thin.core N ⊆ Cut.keep N := by
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp (core_subset_survivors N hp)).1,
    (mem_filter.mp hp).2.2⟩

/-- Clean points in both outer supports are exactly the core. -/
theorem mem_core_iff :
    p ∈ Thin.core N ↔ p ∈ Exceptions.clean N ∧ p ∈ V20.survivors N ∧ p ∈ Cut.keep N :=
  ⟨fun h => ⟨(mem_filter.mp h).1, core_subset_survivors N h, core_subset_keep N h⟩,
    fun ⟨hc, hs, hk⟩ => mem_filter.mpr ⟨hc, (mem_filter.mp hs).2, (mem_filter.mp hk).2⟩⟩

theorem mem_live_iff :
    p ∈ Angle.live N ↔ p ∈ Thin.core N ∧ ¬ Two (N - p) := by
  refine ⟨fun h => ⟨live_subset_core N h, (mem_filter.mp h).2.2⟩, ?_⟩
  rintro ⟨hc, ht⟩
  obtain ⟨h, hr, _⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨h, hr, ht⟩

theorem mem_angles_iff :
    p ∈ Thin.angles N ↔ p ∈ Thin.few N ∧ ¬ Two (N - p) := by
  refine ⟨fun h => ⟨angles_subset_few N h, (mem_live_iff.mp (mem_filter.mp h).1).2⟩, ?_⟩
  rintro ⟨hf, ht⟩
  obtain ⟨hc, hs⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem_live_iff.mpr ⟨hc, ht⟩, hs⟩

/-- Both endpoints of a nonempty live support lie in the core. -/
theorem live_extrema (h : (Angle.live N).Nonempty) :
    (Angle.live N).min' h ∈ Thin.core N ∧ (Angle.live N).max' h ∈ Thin.core N :=
  ⟨live_subset_core N (min'_mem _ h), live_subset_core N (max'_mem _ h)⟩

theorem angles_extrema (h : (Thin.angles N).Nonempty) :
    (Thin.angles N).min' h ∈ Thin.few N ∧ (Thin.angles N).max' h ∈ Thin.few N :=
  ⟨angles_subset_few N (min'_mem _ h), angles_subset_few N (max'_mem _ h)⟩

theorem core_extrema (h : (Thin.core N).Nonempty) :
    ((Thin.core N).min' h ∈ V20.survivors N ∧ (Thin.core N).min' h ∈ Cut.keep N) ∧
    ((Thin.core N).max' h ∈ V20.survivors N ∧ (Thin.core N).max' h ∈ Cut.keep N) :=
  ⟨(mem_core_iff.mp (min'_mem _ h)).2, (mem_core_iff.mp (max'_mem _ h)).2⟩

end Article169.F01
