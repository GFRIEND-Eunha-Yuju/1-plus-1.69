import R74LinearPrices
import R74Quartic

/-! Use the recursive marked fourth price together with both third prices. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Article169.R74MarkedPrices
open Filter Real Sift Charge55 Finset R74JointScale R74LinearPrices
variable {N : ℕ}

def improvement (a t q : ℝ) : ℝ :=
  12.9023389317 * saving a t + 11.4294179 * (0.00195622544422095942709933 - q)

theorem of_prices (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    {a t q : ℝ} (hp : 0 ≤ saving a t)
    (ha : allCount N ≤ a * R74LinearPrices.scale N + 3 * totalErr N)
    (ht : Base58.triples N ≤ t * R74LinearPrices.scale N + 3 * totalErr N)
    (hq : Quartic70.fourth N ≤ q * H N + 3.9 * totalErr N) :
    (floorCoeff + improvement a t q) * H N < Budget64.S N := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hl' := div_pos (P13.hpos (above hn)) hl
  have hx : 12.9023389317 * H N ≤ R74LinearPrices.scale N := by
    unfold R74LinearPrices.scale
    linarith only [R71A08.base_tight hn he, hl']
  have hs := mul_le_mul_of_nonneg_left hx hp
  unfold allCount R74LinearPrices.scale at ha
  unfold R74LinearPrices.scale at ht
  unfold R74LinearPrices.scale saving at hs
  have h := R74JointScale.lower hn he
  unfold gains at h
  dsimp only at h
  unfold improvement saving Budget64.S
  linarith only [ha, ht, hs, hm, hl', R71A08.base_tight hn he,
    hq, Band55.small_error hn hb, h]

/-- This specialization leaves only the all-triples main price variable. -/
theorem of_all (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    {a : ℝ} (hp : a ≤ 0.025164090197377)
    (ha : allCount N ≤ a * R74LinearPrices.scale N + 3 * totalErr N) :
    (floorCoeff + improvement a 0.00160891918284432 0.001812725960232) * H N <
      Budget64.S N := by
  refine of_prices hn he hb ?_ ha (Triples74.triples_mass hn he) (R74Quartic.bound hn he)
  unfold saving
  linarith only [hp]

def markedFloor : ℝ :=
  floorCoeff + improvement 0.025164090197377 0.00160891918284432 0.001812725960232

theorem exact_floor :
    markedFloor = 63.5765475353329847184299121342423560584 -
      404.54593981000418 / 10^139 := by
  norm_num [markedFloor, improvement, saving, floorCoeff]

theorem marked_threshold :
    ∃ n₀ : ℕ, threshold ≤ n₀ ∧ ∀ N : ℕ, n₀ ≤ N → Even N →
      markedFloor * H N < Budget64.S N ∧ Joint.Pooled N ((R - markedFloor) / 18) ∧
      Budget64.rowFee N ≤ (R - markedFloor) / 18 := by
  obtain ⟨n, hu⟩ := eventually_atTop.1 Prefix54.eventual
  refine ⟨max n threshold, le_max_right _ _, ?_⟩
  intro N h he
  have hn : threshold ≤ N := (le_max_right _ _).trans h
  have hl : markedFloor * H N < Budget64.S N :=
    of_all hn he (hu N ((le_max_left _ _).trans h)) le_rfl (R74TriplePooled.all_mass hn he)
  have hp : Joint.Pooled N ((R - markedFloor) / 18) := by
    refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    unfold Budget64.S at hl
    linarith only [hl]
  exact ⟨hl, hp, (Budget64.exact_rows hn _).mp hp⟩

/-- This is a sufficient all-triples price. The hypothesis ha remains open. -/
theorem target_of_all (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (ha : allCount N ≤ 0.022642297155827689 * R74LinearPrices.scale N + 3 * totalErr N) :
    Joint.Pooled N 1.699998 := by
  have h := of_all hn he hb (a := 0.022642297155827689) (by norm_num) ha
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  exact (mul_le_mul_of_nonneg_right (by norm_num [R, floorCoeff, improvement, saving])
    (P13.hpos (above hn)).le).trans h.le

theorem bounds :
    1.70943620747486829983 < (R - markedFloor) / 18 ∧
    (R - markedFloor) / 18 < 1.70943620747486829984 ∧
    0.16988773454762939706 < R - 18 * 1.699998 - markedFloor ∧
    R - 18 * 1.699998 - markedFloor < 0.16988773454762939707 ∧
    (0.022617951478106122 : ℝ) < 0.022642297155827689 := by
  rw [exact_floor]
  norm_num [R]

#print axioms of_prices
#print axioms of_all
#print axioms exact_floor
#print axioms marked_threshold
#print axioms target_of_all
#print axioms bounds
end Article169.R74MarkedPrices

