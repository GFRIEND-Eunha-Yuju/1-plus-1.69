import PooledLedgerCheck74
import R71A13

/-! Test the source inequalities before upper-bounding the triple term.
Here t and q denote the triple and fourth moments and e is totalErr. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
namespace Article169.RawPooledInterface74
open Finset Sift Charge55 MinimalPooledNonImplication74 PooledLedgerCheck74
variable {N : ℕ}

def Raw (h u refund s t q e : ℝ) : Prop :=
  0 < h ∧ 0 < u ∧ u ≤ h / 10^240 ∧
  0 ≤ e ∧ e ≤ h / 10^139 ∧
  0 ≤ refund ∧ refund ≤ q ∧ q ≤ 0.0019562254443 * h + 3.9 * e ∧
  0.00749985724539 * (h + 0.99999999999 * u) - 3 * e ≤ t ∧
  t ≤ 0.0207588755618 * h + 3 * e ∧
  63.89133247382543 * h + 232.26573920932482 * u + 5.3207547 * refund -
    398.3686379201258 * e - 16.4389292 * t < s

theorem raw_realized (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Raw (H N) (H N / Real.log N) (Third58.refund N)
      (sumAP N (small N ordinary) (Joint.combined N)) (Base58.triples N)
      (Quartic70.fourth N) (totalErr N) :=
  ⟨P13.hpos (above hn), (log_term hn).1, (log_term hn).2,
    sum_nonneg fun _ _ ↦ abs_nonneg _, Band55.small_error hn hb,
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _, refund_le_fourth N,
    R71A14.bound_refined hn he, R71A13.triples_with_log_finer hn he,
    R71A10.explicit_sharp hn he, R70A06.sieve hn he⟩

theorem raw_witness :
    Raw 1 (1 / 10^240) 0 63.6 0.02 0 0 ∧ ¬ targetCoeff * 1 ≤ 63.6 := by
  exact ⟨by norm_num [Raw], witness.2⟩

theorem raw_nonimplication :
    ¬ ∀ h u refund s t q e : ℝ, Raw h u refund s t q e → targetCoeff * h ≤ s := by
  intro f
  exact raw_witness.2 (f _ _ _ _ _ _ _ raw_witness.1)

/-- A sufficient replacement for the present upper estimate on triples.
The positive correction terms can only make this test easier to satisfy. -/
theorem pooled_of_triple_cap (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N)
    (ht : Base58.triples N ≤ 0.008814272644036686 * H N) :
    Joint.Pooled N 1.699998 := by
  apply (pooled_iff_sum N).mpr
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  unfold targetCoeff R
  linarith only [ht, R70A06.sieve hn he, hr, (log_term hn).1,
    Band55.small_error hn hb, P13.hpos (above hn)]

#print axioms raw_realized
#print axioms raw_witness
#print axioms raw_nonimplication
#print axioms pooled_of_triple_cap
end Article169.RawPooledInterface74
