import MomentGrid74

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace Article169.MomentActual74
open Finset Sift Charge55 Real Duo55 Filter
variable {N : ℕ}

def allTriples (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)

def charge (N : ℕ) : ℝ :=
  5.221366 * allTriples N + 11.840306 * Base58.triples N + 11.4294179 * Quartic70.fourth N

def gross (N : ℕ) : ℝ :=
  9.7814226354162349442102626 * H N + 2.69673276694921499878 * (H N / log N) +
  4.321455561852 * (T09.X N * Q11.density (small N ordinary)) +
  3.169811299999 * R70A12.markedErr N - 308.78619400000418 * totalErr N

-- Keep all three actual counts until the last inequality.
theorem raw (hn : threshold ≤ N) (he : Even N) :
    gross N - charge N ≤ Budget64.S N := by
  unfold gross charge allTriples Budget64.S
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [MomentNet74.moments hn, Rows70.reserved hn he,
    R71A08.anchor_full_tight hn he, R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R74TailSieve.mixed hn he, Band55.total_nonneg N, R70A12.root_complement hn he,
    R70A12.singles_marked hn he, div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem certificate_iff (N : ℕ) :
    (R - 18 * 1.699998) * H N ≤ gross N - charge N ↔
    charge N ≤ gross N - (R - 18 * 1.699998) * H N := by
  constructor <;> intro h <;> linarith only [h]

theorem of_charge (hn : threshold ≤ N) (he : Even N)
    (h : charge N ≤ gross N - (R - 18 * 1.699998) * H N) :
    Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  exact ((certificate_iff N).mpr h).trans (raw hn he)

theorem of_total_charge (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : charge N ≤ 1.79187170283017778221 * H N) :
    Joint.Pooled N 1.699998 := by
  apply of_charge hn he
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold gross R
  linarith only [h, R71A08.base_tight hn he, hp, hm, Band55.small_error hn hb,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem of_all (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : allTriples N ≤ 0.292138592096755777 * H N) :
    Joint.Pooled N 1.699998 := by
  apply of_charge hn he
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold gross charge R
  linarith only [h, R71A08.base_tight hn he, hp, hm, Band55.small_error hn hb,
    Triples74.triples_mass hn he, R74Quartic.bound hn he,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem eventual_of_all
    (h : ∀ᶠ N : ℕ in atTop, Even N → allTriples N ≤ 0.292138592096755777 * H N) :
    ∀ᶠ N : ℕ in atTop, Even N → Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  filter_upwards [h, Prefix54.eventual, eventually_ge_atTop threshold] with N ht hb hn he
  have hp := of_all hn he hb (ht he)
  exact ⟨hp, (Budget64.exact_rows hn _).mp hp⟩

theorem marked_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.57654753533298471729684 * H N + 56.51257606934981923751 * (H N / log N) <
    Budget64.S N := by
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs := raw hn he
  unfold gross charge allTriples at hs
  linarith only [hs, R71A08.base_tight hn he, hp, hm, Band55.small_error hn hb,
    Triples74.triples_mass hn he, R74Quartic.bound hn he, R74TriplePooled.all_mass hn he,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.7094362074748683 ∧ Budget64.rowFee N ≤ 1.7094362074748683 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  have hp : Joint.Pooled N 1.7094362074748683 := by
    refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    have hs := marked_lower hn he hb
    unfold Budget64.S at hs
    unfold R
    linarith only [hs, P13.hpos (above hn), div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]
  exact ⟨hp, (Budget64.exact_rows hn _).mp hp⟩

end Article169.MomentActual74
