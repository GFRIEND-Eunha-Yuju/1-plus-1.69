import RawPooledInterface74
import R74TriplePooled

/-!
Keep the shared density and both triple moments. The variables in the
countermodel are real numbers. No integer realizing them is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.TripleLedgerCountermodel74
open Finset Sift Charge55 Duo55 MinimalPooledNonImplication74
open PooledLedgerCheck74 RawPooledInterface74
variable {N : ℕ}

def mass (N : ℕ) := T09.X N * Q11.density (small N ordinary)
def allTriples (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)

/-- The joint estimate before either triple cost is bounded. -/
def net (h u r t e m x a : ℝ) : ℝ :=
  9.7486555215796982580302626 * h + 2.69673276694921499878 * u +
  4.321455561852 * x - 5.221366 * a - 11.840306 * t +
  5.3207547 * r + 3.169811299999 * m - 374.11186714000418 * e

theorem net_le (hn : threshold ≤ N) (he : Even N) :
    net (H N) (H N / Real.log N) (Third58.refund N) (Base58.triples N)
      (totalErr N) (R70A12.markedErr N) (mass N) (allTriples N) ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  unfold net mass allTriples
  linarith only [R74TailSieve.net hn he, R70A12.root_complement hn he,
    R70A12.singles_marked hn he]

/-- r, t, q, e are the refund, first-band triples, fourth moment and total error.
m, x, a are the marked error, shared mass and all-triples moment. -/
structure Combined (h u r s t q e m x a : ℝ) : Prop where
  raw : Raw h u r s t q e
  marked_nonneg : 0 ≤ m
  marked_le : m ≤ e
  x_lower : 12.9023389317 * (h + 0.999999999999 * u) ≤ x
  x_upper : x ≤ 12.902339439036902339439024 * h
  first_mass : t ≤ 0.001608923366003996712 * x + 3 * e
  first_h : t ≤ 0.020758875399581371646 * h + 3 * e
  all_nonneg : 0 ≤ a
  all_mass : a ≤ 0.025164090197377 * x + 3 * e
  all_h : a ≤ 0.3246756359371 * h + 3 * e
  tail : 63.8102895323633461794302626 * h + 234.88748245894921499878 * u +
    5.3207547 * r - 389.77596514000418 * e - 11.840306 * t + 3.169811299999 * m < s
  joint : net h u r t e m x a ≤ s

theorem combined_realized (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Combined (H N) (H N / Real.log N) (Third58.refund N)
      (sumAP N (small N ordinary) (Joint.combined N)) (Base58.triples N)
      (Quartic70.fourth N) (totalErr N) (R70A12.markedErr N) (mass N) (allTriples N) :=
  ⟨raw_realized hn he hb, sum_nonneg fun _ _ ↦ abs_nonneg _, R70A12.marked_le N,
    R71A08.base_tight hn he, R74TriplePooled.scale hn he,
    R74Triple36.triples_mass hn he, R74TriplePooled.explicit_tight hn he,
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _, R74TriplePooled.all_mass hn he,
    R71A11.explicit_all_refined hn he, R74TailSieve.sieve hn he, net_le hn he⟩

theorem combined_witness :
    Combined 1 (1 / 10^240) 0 63.6 0.02 0 0 0 12.902339 0.324 ∧
      ¬ targetCoeff * 1 ≤ 63.6 := by
  refine ⟨⟨raw_witness.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, raw_witness.2⟩
  all_goals norm_num [net]

theorem combined_nonimplication :
    ¬ ∀ h u r s t q e m x a : ℝ, Combined h u r s t q e m x a → targetCoeff * h ≤ s := by
  intro f
  exact combined_witness.2 (f _ _ _ _ _ _ _ _ _ _ combined_witness.1)

def best : ℝ :=
  63.5644981849826823220111392347009374576 - 425.29688314000418 / 10^139

/-- Attain the limiting coefficient up to a term linear in u, with u strictly positive. -/
theorem approach {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 10^240) :
    let e : ℝ := 1 / 10^139
    let x : ℝ := 12.9023389317 * (1 + 0.999999999999 * u)
    Combined 1 u 0 (best + 57 * u) (0.001608923366003996712 * x + 3 * e) 0 e 0 x
      (0.025164090197377 * x + 3 * e) := by
  dsimp only
  unfold best
  refine ⟨⟨by norm_num, hu, hu', by norm_num, le_rfl, le_rfl, le_rfl, by norm_num,
    ?_, ?_, ?_⟩, le_rfl, by norm_num, le_rfl, ?_, le_rfl, ?_, ?_, le_rfl, ?_, ?_, ?_⟩
  all_goals try unfold net
  all_goals linarith only [hu, hu']

theorem optimal_iff (c : ℝ) :
    (∀ h u r s t q e m x a : ℝ, Combined h u r s t q e m x a → c * h ≤ s) ↔
      c ≤ best := by
  constructor
  · intro f
    by_contra! hc
    let u := min ((c - best) / 100) (1 / 10^240)
    have hu : 0 < u := lt_min (by linarith only [hc]) (by norm_num)
    have hs := f _ _ _ _ _ _ _ _ _ _ (approach hu (min_le_right _ _))
    have hl : u ≤ (c - best) / 100 := min_le_left _ _
    linarith only [hc, hs, hl]
  · intro hc h u r s t q e m x a z
    have hj := z.joint
    unfold net at hj
    obtain ⟨hh, hu, _, _, he, hr, _⟩ := z.raw
    refine (mul_le_mul_of_nonneg_right hc hh.le).trans ?_
    unfold best
    linarith only [hj, z.x_lower, z.first_mass, z.all_mass, z.marked_nonneg, hu, he, hr]

/-- A sufficient new estimate with the first-band bound left unchanged. -/
theorem pooled_of_all_cap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (ha : allTriples N ≤ 0.289830891324524449 * H N) : Joint.Pooled N 1.699998 := by
  apply (pooled_iff_sum N).mpr
  have z := combined_realized hn he hb
  have hj := z.joint
  unfold net at hj
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  unfold targetCoeff R
  linarith only [hj, z.x_lower, z.first_mass, z.marked_nonneg, hr, ha,
    Band55.small_error hn hb, (log_term hn).1, P13.hpos (above hn)]

#print axioms net_le
#print axioms combined_realized
#print axioms combined_witness
#print axioms combined_nonimplication
#print axioms approach
#print axioms optimal_iff
#print axioms pooled_of_all_cap
end Article169.TripleLedgerCountermodel74
