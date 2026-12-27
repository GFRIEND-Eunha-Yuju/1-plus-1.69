import R71A20

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.R72FirstBandGlobal
open Finset Filter Real Sift Charge55
variable {N : ℕ}

private theorem single_subset_survivors : Base59.single N ⊆ V20.survivors N := by
  intro p hp
  exact (mem_inter.mp (mem_filter.mp hp).1).1

/-- The actual-prime first-band certificate globalizes to the full survivor pool. -/
theorem survivor_lower (hn : threshold ≤ N) (he : Even N) :
    0.6075022 * H N - 34 * totalErr N - 792 * (H N / 10^150) <
      ((V20.survivors N).card : ℝ) := by
  have hc : (Base59.single N).card ≤ (V20.survivors N).card :=
    Finset.card_le_card (single_subset_survivors (N := N))
  have hcast : ((Base59.single N).card : ℝ) ≤ ((V20.survivors N).card : ℝ) :=
    Nat.cast_le.mpr hc
  exact (R71A20.single_bonferroni hn he).1.trans_le hcast

/-- The same lower bound is available as a genuine eventual statement over even N. -/
theorem eventual_survivor_lower : ∀ᶠ N : ℕ in atTop, Even N →
    0.6075022 * H N - 34 * totalErr N - 792 * (H N / 10^150) <
      ((V20.survivors N).card : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N _ hn he
  exact survivor_lower hn he

/-- First-band reduction of the target pooled budget.  The remaining hypothesis
is the exact complement budget that the first-band certificate cannot supply
by cardinality alone. -/
theorem pooled_from_first_band_budget
    (hn : threshold ≤ N) (he : Even N)
    (hrest :
      (R - 18 * b170) * H N + V20.budget N ≤
        18 * ((V20.survivors N \ Base59.single N).card : ℝ) +
        18 * (0.6075022 * H N - 34 * totalErr N - 792 * (H N / 10^150))) :
    Joint.Pooled N b170 := by
  have hsingle := R71A20.single_bonferroni hn he
  have hstrict :
      18 * (0.6075022 * H N - 34 * totalErr N - 792 * (H N / 10^150)) <
        18 * ((Base59.single N).card : ℝ) := by
    exact mul_lt_mul_of_pos_left hsingle.1 (by norm_num)
  have hsub : Base59.single N ⊆ V20.survivors N := single_subset_survivors (N := N)
  have hcard :
      ((V20.survivors N \ Base59.single N).card : ℝ) +
        ((Base59.single N).card : ℝ) = ((V20.survivors N).card : ℝ) := by
    have hc := Finset.card_sdiff_add_card (V20.survivors N) (Base59.single N)
    rw [Finset.union_eq_left.mpr hsub] at hc
    exact_mod_cast hc
  apply V20.pooled_of_budget N b170
  linarith only [hrest, hstrict, hcard]

/-- Eventual form of the first-band reduction. -/
theorem eventual_pooled_from_first_band_budget
    (h : ∀ᶠ N : ℕ in atTop, Even N →
      (R - 18 * b170) * H N + V20.budget N ≤
        18 * ((V20.survivors N \ Base59.single N).card : ℝ) +
        18 * (0.6075022 * H N - 34 * totalErr N - 792 * (H N / 10^150))) :
    ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N b170 := by
  filter_upwards [h, eventually_ge_atTop threshold] with N hN hn he
  exact pooled_from_first_band_budget hn he (hN he)

#print axioms Article169.R72FirstBandGlobal.survivor_lower
#print axioms Article169.R72FirstBandGlobal.pooled_from_first_band_budget
#print axioms Article169.R72FirstBandGlobal.eventual_pooled_from_first_band_budget
end Article169.R72FirstBandGlobal
