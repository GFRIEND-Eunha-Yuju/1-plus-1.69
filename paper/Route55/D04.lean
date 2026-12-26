import Route55.Duo55
import Route55.L14

/-! Exact singleton and pair costs on the surviving prime pool. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open scoped Classical

namespace Article169.BD04
open Finset Sift Tables V20
variable {N : ℕ}

/-- Group the fees of the distinct prime factors by their low labels.
Different factors in the same band contribute separately. -/
theorem singles_eq (hn : threshold ≤ N) :
    Duo55.singles N = ∑ p ∈ survivors N, ((((low N (N-p)).map Duo55.fee).sum : ℤ) : ℝ) / 10^7 := by
  simp only [Duo55.singles, BL14.bandCount_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpool, hr⟩ := mem_filter.mp hp
  let s := (N-p).primeFactors.filter fun q => q ∈ Thin.latePrimes N
  have hmap (q : ℕ) (hq : q ∈ s) : level N q ∈ range 16 := by
    obtain ⟨hf, hl⟩ := mem_filter.mp hq
    exact mem_range.mpr ((F09.level_iff_late hn hr hf).mpr hl)
  have hs := ((F09.low_perm hn hr).map Duo55.fee).sum_eq
  rw [List.map_map] at hs
  simp only [Function.comp_def, Finset.sum_map_toList] at hs
  rw [hs, Int.cast_sum, Finset.sum_div, ← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have he : (s.filter fun q => level N q = i) =
      ((N-p).primeFactors.filter fun q => level N q = i) := by
    ext q
    simp only [s, mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    exact (F09.level_iff_late hn hr h.1).mp (h.2.trans_lt hi')
  rw [he, BL14.hits, ← sum_filter, ← J12a.band_hits hi' hpool hr, mul_sum]
  exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2, mul_one]

/-- The proposed ledger in real units, before any pointwise comparison. -/
theorem ledger_eq (hn : threshold ≤ N) :
    18 * ((survivors N).card : ℝ) - Duo55.singles N - 10.65 * Duo55.moments N =
      ∑ p ∈ survivors N, (Duo55.value (low N (N-p)) : ℝ) / 10^7 := by
  have hc : 18 * ((survivors N).card : ℝ) = ∑ _ ∈ survivors N, (18:ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [hc, singles_eq hn, Duo55.moments, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold Duo55.value
  push_cast
  ring

/-- A pointwise integer minorant yields the signed inequality on the original pool. -/
theorem ledger (hn : threshold ≤ N)
    (h : ∀ p ∈ V20.survivors N, Duo55.value (V20.low N (N-p)) ≤ Tables.units (V20.low N (N-p))) :
    18 * ((V20.survivors N).card : ℝ) - Duo55.singles N - 10.65 * Duo55.moments N ≤
      Sift.sumAP N (Sift.small N Sift.ordinary) (Joint.combined N) := by
  rw [ledger_eq hn, Joint.on_pool]
  have he : (∑ p ∈ survivors N, W N (N-p)) = ∑ p ∈ pool N, W N (N-p) :=
    sum_filter_of_ne fun p _ hp => by_contra fun hr => hp (by simp [W,hr])
  rw [← he]
  refine sum_le_sum fun p hp => ?_
  rw [W, ite_eq_left (mem_filter.mp hp).2, V20.units_low]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (h p hp)) (by norm_num)

end Article169.BD04
