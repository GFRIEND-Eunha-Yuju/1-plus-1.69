import R62_Q09

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
open Finset

namespace Article169.R62Q10
open Article169
open Article169.Base57 Article169.Base59 Article169.Base60 Article169.Base61
open Article169.Anchor57 Article169.BQ19 Article169.Band59

private theorem bands_disjoint {N i j : ℕ} (hij : i ≠ j) :
    Disjoint (J12a.band N i) (J12a.band N j) :=
  disjoint_left.mpr fun _ hi hj =>
    hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

private theorem band_upper {N i q : ℕ} (hn : threshold ≤ N)
    (hi : i ∈ Ico 3 7) (hq : q ∈ J12a.band N i) :
    V04.size N q ≤ 0.18375 := by
  obtain ⟨hi3, hi7⟩ := mem_Ico.mp hi
  obtain ⟨hb, hlevel⟩ := mem_filter.mp hq
  obtain ⟨hlate, _⟩ := mem_filter.mp hb
  have hlo : Sift.ordinary ≤ V04.size N q := by
    simpa [V04.size] using (I17.late_range hn hlate).1
  have hi24 : i < 24 := by omega
  have hi6 : i ≤ 6 := by omega
  have hI := Range52.band_of_level hi24 hlevel hlo
  have hu := hI.2
  interval_cases i <;>
    norm_num [Range52.InBand, Range52.edge, Tables.edges, List.getD] at hu ⊢ <;> linarith

/-- A short support point has no divisor in any of the four blocks used by
    `firstBlock`. -/
theorem short_block_fiber_empty {N p i : ℕ}
    (hn : threshold ≤ N) (hp : p ∈ Band59.short N)
    (hi : i ∈ Ico 3 7) :
    (J12a.band N i).filter (fun q => q ∣ N-p) = ∅ := by
  obtain ⟨r, q, hr, hq, hprod, hstart, hrlo, hrhi, hqlo, hboost⟩ :=
    Band59.structure_short hn hp
  have hi3 : 3 ≤ i := (mem_Ico.mp hi).1
  ext s
  simp only [mem_filter]
  constructor
  · intro hs
    obtain ⟨hband, hdiv⟩ := hs
    obtain ⟨hG, _⟩ := mem_filter.mp hband
    obtain ⟨hlate, _⟩ := mem_filter.mp hG
    have hsprime : s.Prime := (F18.mem_late.mp hlate).1
    have hdiv2 : s ∣ r * q := by rw [← hprod]; exact hdiv
    rcases hsprime.dvd_mul.mp hdiv2 with hsr | hsq
    · have hsr2 : s = r := ((Nat.dvd_prime hr).mp hsr).resolve_left hsprime.ne_one
      have hrband : r ∈ J12a.band N 0 := by
        have hmem : r ∈ Anchor57.start N p := by rw [hstart]; simp
        exact (mem_filter.mp hmem).1
      have hne : (0 : ℕ) ≠ i := by omega
      have hlabels : (0 : ℕ) = i := by
        apply (mem_filter.mp hrband).2.symm.trans
        rw [← hsr2]
        exact (mem_filter.mp hband).2
      exact (hne hlabels).elim
    · have hsq2 : s = q := ((Nat.dvd_prime hq).mp hsq).resolve_left hsprime.ne_one
      have hu := band_upper hn hi hband
      rw [hsq2] at hu
      norm_num at hu hqlo
      have hfalse : False := by linarith
      exact hfalse.elim
  · intro hs
    simp at hs

/-- The short part has empty middle incidence, hence zero `Base61.c`. -/
theorem short_middle_empty {N p : ℕ}
    (hn : threshold ≤ N) (hp : p ∈ Band59.short N) :
    Base61.middle N p = ∅ := by
  ext s
  simp only [Base61.middle, BQ12.strip, mem_filter]
  constructor
  · intro hs
    obtain ⟨⟨hG, hi3, hi7⟩, hdiv⟩ := hs
    have hi : Tables.level N s ∈ Ico 3 7 := mem_Ico.mpr ⟨hi3, hi7⟩
    have hband : s ∈ J12a.band N (Tables.level N s) :=
      mem_filter.mpr ⟨hG, rfl⟩
    have hmem : s ∈ (J12a.band N (Tables.level N s)).filter
        (fun q => q ∣ N-p) := mem_filter.mpr ⟨hband, hdiv⟩
    rw [short_block_fiber_empty hn hp hi] at hmem
    simpa using hmem
  · intro hs
    simp at hs

theorem short_c_zero {N p : ℕ}
    (hn : threshold ≤ N) (hp : p ∈ Band59.short N) :
    Base61.c N p = 0 := by
  unfold Base61.c
  rw [short_middle_empty hn hp]
  simp

theorem short_subset_positive {N : ℕ} (hn : threshold ≤ N) :
    Band59.short N ⊆ BQ19.positive N := by
  intro p hp
  rw [BQ19.positive]
  obtain ⟨hs, _⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hs, ?_⟩
  exact (show (0 : ℝ) < 0.178 + 100 / 1149 by norm_num).trans_le
    (Band59.price hn hp).1

def firstBlockSupport (N : ℕ) : Finset ℕ :=
  (V20.survivors N).filter fun p =>
    ∃ i ∈ Ico 3 7, ∃ q ∈ J12a.band N i, q ∣ N-p

/-- Every short point is absent from the exact finite support used by the
    four late blocks. -/
theorem short_disjoint_firstBlockSupport {N : ℕ}
    (hn : threshold ≤ N) :
    Disjoint (Band59.short N) (firstBlockSupport N) := by
  refine disjoint_left.mpr ?_
  intro p hp hs
  obtain ⟨_, i, hi, q, hq, hd⟩ := mem_filter.mp hs
  have hmem : q ∈ (J12a.band N i).filter (fun r => r ∣ N-p) :=
    mem_filter.mpr ⟨hq, hd⟩
  rw [short_block_fiber_empty hn hp hi] at hmem
  simpa using hmem

/-- If the short part is nonempty, the exact positive-to-block support
    inclusion required by a direct cardinality injection is false. -/
theorem positive_not_subset_firstBlockSupport {N : ℕ}
    (hn : threshold ≤ N) (hshort : (Band59.short N).Nonempty) :
    ¬ BQ19.positive N ⊆ firstBlockSupport N := by
  intro hinc
  obtain ⟨p, hp⟩ := hshort
  have hpos : p ∈ BQ19.positive N := short_subset_positive hn hp
  exact (Finset.disjoint_left.mp (short_disjoint_firstBlockSupport hn) hp
    (hinc hpos))

/-- This is the remaining status: the exact inclusion route cannot establish
    the numerical coupling while the short support is present. -/
theorem coupling_inclusion_status {N : ℕ}
    (hn : threshold ≤ N) (hshort : (Band59.short N).Nonempty) :
    ¬ BQ19.positive N ⊆ firstBlockSupport N :=
  positive_not_subset_firstBlockSupport hn hshort

end Article169.R62Q10
