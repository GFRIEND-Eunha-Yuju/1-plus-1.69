import R74TriplePooled

/-!
Keep the ordinary mass-density product in the anchor, root, singles and
both triple terms until their signs have been combined. Use the fourth
moment only after crediting the lower bound on the refund.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.R74CommonScale
open Finset Filter Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
variable {N : ℕ}
local notation "z" => (0.079899 : ℝ)

/-- R71A14.integrated_refined and Quartic70.scale before the last rounding. -/
theorem fourth (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.00195622544422095942709933 * H N + 3.9 * totalErr N := by
  rw [Quartic70.fourth, Quartic70.anchor_eq]
  refine (Cut70.upper (s := Quartic70.window N) (D := BE07.radius N)
    hn he (by norm_num : 0 < z) (by norm_num [ordinary])
    (fun _ ht ↦ Quartic70.eligible hn ht)
    (fun _ ht ↦ Quartic70.support hn ht)).trans (add_le_add ?_ le_rfl)
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he z).le
  have h := mul_le_mul (R71A14.integrated_refined hn) (Quartic70.scale hn he) hx
    (by norm_num)
  refine le_trans ?_ (h.trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun t ht ↦ ?_
    have hw := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Quartic70.factor hn ht)
        (by positivity : (0 : ℝ) ≤ 1 / ((modulus t).totient : ℝ))) hx
    unfold Ideal53.price
    convert hw using 1
    ring
  · exact le_of_eq (by ring)

/-- The common scale still has a positive net coefficient. -/
theorem combined (hn : threshold ≤ N) (he : Even N) :
    7.296846177156140977267918 * H N + 0.21215630869160560830 * (H N / log N) +
      4.363582403136032634567059480 * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N -
      16.7501726 * Quartic70.fourth N - 359.97121000000418 * totalErr N ≤
        sumAP N (small N ordinary) (Joint.combined N) := by
  have anchor :
      0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
        3 * totalErr N ≤
        ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    R70A08.price00 hn he
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail70.moments hn, Rows70.reserved hn he, anchor,
    R66A08.pair01 hn he, R66A08.pair02 hn he, Rect64.pair11 hn he,
    Rect64.pair12 hn he, Rect64.pair22 hn he, R74TailSieve.mixed hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he,
    R74Triple36.triples_mass hn he, R74TriplePooled.all_mass hn he]

/-- Keep the surplus refund after using 4/11, and the marked error credit. -/
theorem signed (hn : threshold ≤ N) (he : Even N) :
    63.568283128884587451004606196518 * H N +
      56.512575430298383221234627625161501225296806442484 * (H N / log N) +
      5.3207547 * (Third58.refund N - 4 / 11 * Quartic70.fourth N) +
      3.169811299999 * R70A12.markedErr N - 417.751085565458726 * totalErr N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [combined hn he, fourth hn he, R71A08.base_tight hn he,
    P13.hpos (above hn), Band55.total_nonneg N]

theorem sharp_sum_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    63.568283128884587451004606196517 * H N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  have hr : (4 / 11 : ℝ) * Quartic70.fourth N ≤ Third58.refund N := by
    simpa only [R64A01.moment, Quartic70.fourth, Nat.cast_sum] using
      (le_max_left _ _).trans (R64A01.refund_floor hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [signed hn he, Band55.small_error hn hb, hr, hm, hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.709895341166445926 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [sharp_sum_lower hn he hb, P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.709895341166445926 ∧ Budget64.rowFee N ≤ 1.709895341166445926 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨pooled hn he hb, (Budget64.exact_rows hn _).mp (pooled hn he hb)⟩

theorem comparison :
    (1.709895341166445926 : ℝ) < 1.709895346249121 ∧
      (0.17815214099602666449 : ℝ) <
        (R - 18 * 1.699998) - 63.568283128884587451004606196517 := by
  norm_num [R]

#print axioms fourth
#print axioms combined
#print axioms signed
#print axioms sharp_sum_lower
#print axioms pooled
#print axioms eventual
#print axioms comparison
end Article169.R74CommonScale

