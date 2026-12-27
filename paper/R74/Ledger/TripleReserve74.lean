import TripleLedgerCountermodel74

/-! Separate gains on the two moment bounds from slack in the signed sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace Article169.TripleReserve74
open Finset Filter Sift Charge55 MinimalPooledNonImplication74
open TripleLedgerCountermodel74
variable {N : ℕ}

def erLimit : ℝ := (R - best) / 18

theorem er_iff (er : ℝ) :
    (∀ h u r s t q e m x a : ℝ, Combined h u r s t q e m x a →
      (R - 18 * er) * h ≤ s) ↔ erLimit ≤ er := by
  rw [optimal_iff]
  unfold erLimit
  constructor <;> intro h <;> linarith only [h]

theorem er_bounds : 1.7101056158276628774 < erLimit ∧ erLimit < 1.7101056158276628775 := by
  norm_num [erLimit, R, best]

theorem pooled_limit (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N erLimit := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  exact (er_iff erLimit).mpr le_rfl _ _ _ _ _ _ _ _ _ _ (combined_realized hn he hb)

theorem eventual_limit : ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N erLimit := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact pooled_limit hn he hb

/-- Savings relative to the two mass-based upper estimates. -/
def savings (N : ℕ) : ℝ :=
  11.840306 * (0.001608923366003996712 * mass N + 3 * totalErr N - Base58.triples N) +
  5.221366 * (0.025164090197377 * mass N + 3 * totalErr N - allTriples N)

def slack (N : ℕ) : ℝ :=
  sumAP N (small N ordinary) (Joint.combined N) -
    net (H N) (H N / Real.log N) (Third58.refund N) (Base58.triples N)
      (totalErr N) (R70A12.markedErr N) (mass N) (allTriples N)

theorem nonneg (hn : threshold ≤ N) (he : Even N) :
    0 ≤ savings N ∧ 0 ≤ slack N := by
  refine ⟨?_, sub_nonneg.mpr (net_le hn he)⟩
  unfold savings mass allTriples
  linarith only [R74Triple36.triples_mass hn he, R74TriplePooled.all_mass hn he]

/-- The most favorable permitted mass, log, refund and marked error do not
cover the target without some further improvement to the two moments or net. -/
theorem necessary (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (ht : Joint.Pooled N 1.699998) :
    0.17152637306134105167 * H N < savings N + slack N := by
  have z := combined_realized hn he hb
  have hs := (pooled_iff_sum N).mp ht
  unfold targetCoeff R at hs
  obtain ⟨hh, _, hu, he0, he1, _, hr, hq, _⟩ := z.raw
  unfold savings slack net
  linarith only [hs, z.x_upper, z.marked_le, hh, hu, he0, he1, hr, hq]

theorem sufficient (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hgain : (targetCoeff - best) * H N ≤ savings N + slack N) :
    Joint.Pooled N 1.699998 := by
  apply (pooled_iff_sum N).mpr
  have z := combined_realized hn he hb
  obtain ⟨_, hu, _, _, he1, hr, _⟩ := z.raw
  unfold savings slack net best at hgain
  linarith only [hgain, z.x_lower, z.marked_nonneg, hu, he1, hr]

/-- A single weighted improvement suffices, with no assumption about sieve slack. -/
theorem pooled_of_savings (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hg : 0.18193708489793179349 * H N ≤ savings N) : Joint.Pooled N 1.699998 := by
  apply sufficient hn he hb
  have h : targetCoeff - best ≤ 0.18193708489793179349 := by
    norm_num [targetCoeff, R, best]
  exact ((mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le).trans hg).trans
    (le_add_of_nonneg_right (nonneg hn he).2)

#print axioms er_iff
#print axioms er_bounds
#print axioms pooled_limit
#print axioms eventual_limit
#print axioms nonneg
#print axioms necessary
#print axioms sufficient
#print axioms pooled_of_savings
end Article169.TripleReserve74
