import R70A18

/-! The missing quadratic narrow-band moment.  It is the rank-four mass on the
actual free prime set, so it separates the two allocations left identical by
R70A18's linear observations. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.R71A18
open Finset Sift Base59 Finish67

variable {N p : ℕ}

/-- The second factorial moment in the narrow window. -/
def pairMoment (N : ℕ) : ℝ :=
  ∑ p ∈ Article169.R70A18.free N,
    ((Article169.R70A18.band N p 0.324).card.choose 2 : ℝ)

/-- Free rows whose medium window has the rank-four value. -/
def rankFour (N : ℕ) : Finset ℕ :=
  (Article169.R70A18.free N \ Band59.short N).filter fun p =>
    (Article169.R70A18.band N p 0.6185).card = 3

/-- The new moment is exactly R70A18's narrow-pair coordinate. -/
theorem pairMoment_eq_narrowPairs :
    pairMoment N = Article169.R70A18.narrowPairs N := by
  rfl

private theorem row_pair (hn : threshold ≤ N) (hp : p ∈ Article169.R70A18.free N) :
    ((Article169.R70A18.band N p 0.324).card.choose 2 : ℝ) =
      if p ∈ rankFour N then 3 else 0 := by
  classical
  by_cases hs : p ∈ Band59.short N
  · have hz := (Article169.R70A18.short_row hn hs).1
    have hsub : Article169.R70A18.band N p 0.324 ⊆
        Article169.R70A18.band N p 0.6185 := by
      intro q hq
      obtain ⟨hqband, hqsize⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hqband, lt_trans hqsize (by norm_num)⟩
    have hnarrow : (Article169.R70A18.band N p 0.324).card = 0 := by
      have hle := card_le_card hsub
      rw [hz] at hle
      omega
    simp [rankFour, hs, hnarrow]
  · have hm := (Article169.R70A18.long_row hn hp hs)
    have hw := Article169.R70A18.windows hn hp
    have hw' : (0 : ℝ) = 1 -
        ((Article169.R70A18.band N p 0.6185).card : ℝ) / 2 +
        ((Article169.R70A18.band N p 0.324).card.choose 2 : ℝ) / 6 := by
      simpa [hs] using hw
    by_cases h3 : (Article169.R70A18.band N p 0.6185).card = 3
    · have hr : p ∈ rankFour N := by
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp, hs⟩, h3⟩
      have h3r : ((Article169.R70A18.band N p 0.6185).card : ℝ) = 3 := by
        exact_mod_cast h3
      have hc : ((Article169.R70A18.band N p 0.324).card.choose 2 : ℝ) = 3 := by
        linarith only [hw', h3r]
      simp [hr, hc]
    · have h2 : (Article169.R70A18.band N p 0.6185).card = 2 := by
        omega
      have hr : p ∉ rankFour N := by
        intro hpr
        exact h3 (mem_filter.mp hpr).2
      have h2r : ((Article169.R70A18.band N p 0.6185).card : ℝ) = 2 := by
        exact_mod_cast h2
      have hc : ((Article169.R70A18.band N p 0.324).card.choose 2 : ℝ) = 0 := by
        linarith only [hw', h2r]
      simp [hr, hc]

/-- The missing moment counts rank-four free rows, with weight three each. -/
theorem pairMoment_eq_three_rankFour (hn : threshold ≤ N) :
    pairMoment N = 3 * ((rankFour N).card : ℝ) := by
  classical
  calc
    pairMoment N = ∑ p ∈ Article169.R70A18.free N,
        (if p ∈ rankFour N then (3 : ℝ) else 0) := by
      unfold pairMoment
      apply sum_congr rfl
      intro p hp
      exact row_pair hn hp
    _ = ∑ p ∈ (Article169.R70A18.free N).filter (fun p ↦ p ∈ rankFour N),
        (3 : ℝ) := by
      rw [← sum_filter]
    _ = ∑ p ∈ rankFour N, (3 : ℝ) := by
      congr 1
      ext p
      simp [rankFour, and_assoc, and_left_comm, and_comm]
    _ = 3 * ((rankFour N).card : ℝ) := by
      simp [nsmul_eq_mul] <;> ring

/-- The medium first moment decomposes into two units per long row and one
extra unit per rank-four row. -/
theorem medium_decomposition (hn : threshold ≤ N) :
    Article169.R70A18.medium N =
      2 * (((Article169.R70A18.free N \ Band59.short N).card : ℝ)) +
        ((rankFour N).card : ℝ) := by
  classical
  let s : Finset ℕ := Article169.R70A18.free N \ Band59.short N
  have hzero : ∀ q ∈ Band59.short N,
      ((Article169.R70A18.band N q 0.6185).card : ℝ) = 0 := by
    intro q hq
    exact_mod_cast (Article169.R70A18.short_row hn hq).1
  have hs : (∑ q ∈ s,
      ((Article169.R70A18.band N q 0.6185).card : ℝ)) =
      Article169.R70A18.medium N := by
    unfold s Article169.R70A18.medium
    rw [sum_sdiff_eq_sub (Article169.R70A18.short_sub hn), sum_eq_zero hzero,
      sub_zero]
  have hrow : ∀ q ∈ s,
      ((Article169.R70A18.band N q 0.6185).card : ℝ) =
        2 + if q ∈ rankFour N then (1 : ℝ) else 0 := by
    intro q hq
    obtain ⟨hfree, hshort⟩ := mem_sdiff.mp hq
    have hm := (Article169.R70A18.long_row hn hfree hshort)
    by_cases h3 : (Article169.R70A18.band N q 0.6185).card = 3
    · have hr : q ∈ rankFour N := mem_filter.mpr ⟨hq, h3⟩
      have h3r : ((Article169.R70A18.band N q 0.6185).card : ℝ) = 3 := by
        exact_mod_cast h3
      rw [h3r, if_pos hr]
      norm_num
    · have h2 : (Article169.R70A18.band N q 0.6185).card = 2 := by omega
      have hr : q ∉ rankFour N := by
        intro hqr
        exact h3 (mem_filter.mp hqr).2
      have h2r : ((Article169.R70A18.band N q 0.6185).card : ℝ) = 2 := by
        exact_mod_cast h2
      rw [h2r, if_neg hr]
      norm_num
  have hsum := sum_congr (s₁ := s) rfl hrow
  have hfilter : s.filter (fun q ↦ q ∈ rankFour N) = rankFour N := by
    ext q
    simp [s, rankFour, and_assoc, and_left_comm, and_comm]
  calc
    Article169.R70A18.medium N = ∑ q ∈ s,
        ((Article169.R70A18.band N q 0.6185).card : ℝ) := hs.symm
    _ = ∑ q ∈ s, (2 + if q ∈ rankFour N then (1 : ℝ) else 0) := hsum
    _ = (∑ _q ∈ s, (2 : ℝ)) +
        ∑ q ∈ s, (if q ∈ rankFour N then (1 : ℝ) else 0) := by
      rw [sum_add_distrib]
    _ = 2 * ((s.card : ℝ)) + ((rankFour N).card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, ← sum_filter, hfilter]
      simp [s] <;> ring
    _ = 2 * (((Article169.R70A18.free N \ Band59.short N).card : ℝ)) +
        ((rankFour N).card : ℝ) := by
      rfl

/-- Sharp actual-set bounds for the missing quadratic moment. -/
theorem pairMoment_bounds (hn : threshold ≤ N) :
    0 ≤ pairMoment N ∧
    3 * Article169.R70A18.medium N -
        6 * ((Article169.R70A18.free N).card : ℝ) ≤ pairMoment N ∧
    pairMoment N ≤ Article169.R70A18.medium N := by
  have hp := pairMoment_eq_three_rankFour hn
  have hm := medium_decomposition hn
  have hlong :
      ((Article169.R70A18.free N \ Band59.short N).card : ℝ) ≤
        ((Article169.R70A18.free N).card : ℝ) := by
    exact_mod_cast card_le_card (sdiff_subset)
  have hnonneg : 0 ≤
      (((Article169.R70A18.free N \ Band59.short N).card : ℝ)) :=
    Nat.cast_nonneg _
  have hrnonneg : 0 ≤ ((rankFour N).card : ℝ) := Nat.cast_nonneg _
  have hRlong : ((rankFour N).card : ℝ) ≤
      (((Article169.R70A18.free N \ Band59.short N).card : ℝ)) := by
    have hsub : rankFour N ⊆ Article169.R70A18.free N \ Band59.short N := by
      intro q hq
      exact (mem_filter.mp hq).1
    exact_mod_cast card_le_card hsub
  constructor
  · rw [hp]
    positivity
  constructor
  · rw [hp, hm]
    linarith
  · rw [hp, hm]
    linarith [hRlong]

/-- The new moment is the missing coordinate in the R70A18 charge projection. -/
theorem charge_projected_by_pairMoment (hn : threshold ≤ N) :
    Finish67.charge N =
      Article169.R70A18.lowBalance N -
        ((Article169.R70A18.free N).card : ℝ) +
        Article169.R70A18.medium N / 2 - pairMoment N / 6 := by
  rw [pairMoment_eq_narrowPairs]
  exact Article169.R70A18.projection hn

/-- The sharp interval obtained from the actual rank decomposition. -/
theorem pairMoment_interval (hn : threshold ≤ N) :
    max 0 (3 * Article169.R70A18.medium N -
        6 * ((Article169.R70A18.free N).card : ℝ)) ≤ pairMoment N ∧
    pairMoment N ≤ Article169.R70A18.medium N := by
  have hb := pairMoment_bounds hn
  constructor
  · rw [max_le_iff]
    exact ⟨hb.1, hb.2.1⟩
  · exact hb.2.2

/-- At equal medium and free mass, the actual moment lies in the interval
containing the two R70A18 endpoint values. -/
theorem two_model_endpoints (hn : threshold ≤ N)
    (hmedium : Article169.R70A18.medium N =
      2 * ((Article169.R70A18.free N).card : ℝ)) :
    0 ≤ pairMoment N ∧
    pairMoment N ≤ 2 * ((Article169.R70A18.free N).card : ℝ) := by
  have hb := pairMoment_bounds hn
  constructor
  · exact hb.1
  · linarith only [hb.2.2, hmedium]

#print axioms pairMoment_eq_three_rankFour
#print axioms medium_decomposition
#print axioms pairMoment_bounds
end Article169.R71A18
