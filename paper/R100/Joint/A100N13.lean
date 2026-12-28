import Gap99

/-! Refine the ordinary AP scale by pairing the Euler and Mertens products
at the same cutoff. Keep all pre-existing AP and diagonal credits intact. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A100N13
open Finset Real Sift Charge55 Angle Tables Pricing
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.A93N08.paired_euler Article169.A93N08.paired_mertens from A93N08
open private Article169.BD10.cutoff from Route55.D10
open private Article169.Triples74.mass_le from TripleScale74
open private Article169.A94N13.transfer from A94N13
open A94N13 (prices slack lastErr negative drift)
open A99N13 (localGain budgetGain gain diagonal tailDebt)
variable {N : ℕ}

/-- The ordinary cutoff, with the Euler correction and the Mertens lower
bound applied to precisely the same initial prime segment. -/
theorem density (hn : threshold ≤ N) (he : Even N) :
    Q11.density (small N ordinary) ≤ 12.902338932367021203 * CN N / log N := by
  have hn' : 0 < N := zero_lt_one.trans (above hn)
  have hN : (0:ℝ) < N := by exact_mod_cast hn'
  let n := Cut.z N ordinary
  have hz : ordinary * log N ≤ log n := by
    rw [← log_rpow hN]
    exact log_le_log (rpow_pos_of_pos hN _) (Nat.le_ceil _)
  have hl : 10^80 ≤ log n := by
    unfold ordinary at hz
    linarith only [hz,K15.huge hn]
  have hbig : (1000000000000000000000000000000000001:ℝ) ≤ n := by
    linarith only [hl,log_le_self (Nat.cast_nonneg n)]
  have hq : 1000000000000000000000000000000000001 ≤ n := by exact_mod_cast hbig
  have hu := Article169.A93N08.paired_euler hn' he (q:=n-1) (by omega)
  rw [← Nat.primesBelow_eq_primesLE_sub_one] at hu
  change 0.999999999999999999999999999999999999 *
    (Q11.density ((primes n).filter fun p ↦ ¬p ∣ N) *
      (∏ p ∈ primes n, X02.factor p)) ≤ 2 * CN N at hu
  have hm := (mul_le_mul_of_nonneg_left hz cBuchstab_pos.le).trans
    (Article169.A93N08.paired_mertens (by omega) hl)
  have hlog : 0 < log N := by linarith only [K15.huge hn]
  have hc := mul_le_mul_of_nonneg_right A95N17.c_lower
    (mul_nonneg (show 0 ≤ ordinary by norm_num [ordinary]) hlog.le)
  have h := mul_le_mul_of_nonneg_left (hc.trans hm) (positive_density he ordinary).le
  rw [le_div_iff₀ hlog,Article169.BD10.cutoff hn (by norm_num [ordinary] : ordinary ≤ 1)]
  rw [Article169.BD10.cutoff hn (by norm_num [ordinary] : ordinary ≤ 1)] at h
  unfold n at hu h
  unfold ordinary at hu h ⊢
  linarith only [h,hu,Sector.cn N]

theorem scale (hn : threshold ≤ N) (he : Even N) :
    BE11.base N ≤ 12.9023389323670224932338932367021203 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  refine ((mul_le_mul_of_nonneg_left (density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (Article169.Triples74.mass_le hn) (by positivity))).trans ?_
  unfold H
  exact le_of_eq (by ring)

#print axioms density
#print axioms scale

/-- The part of the new, smaller scale ceiling still unused at N. -/
def reserve (N : ℕ) : ℝ := 0.104385650413886829 *
  (12.9023389323670224932338932367021203 * H N - BE11.base N)

theorem reserve_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ reserve N :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (scale hn he))

/-- Exact identity before applying the scale inequality. In particular, the
new return does not consume the AP discrepancy or the old price refund. -/
theorem fees_exact (N : ℕ) :
    (∑ i ∈ range 19, Top.feeAP N i) + R70A11.refund N + prices N (slack N) +
      0.7924528 * (lastErr N + negative N) + localGain N + budgetGain N =
      0.104385650413886829 * BE11.base N + 1.5849056 * (5.04e-13 * H N) := by
  rw [A94N13.fees_exact]
  have hx : prices N (S14.count N) + prices N (slack N) - prices N (drift N) =
      prices N (C89N02.term N) * BE11.base N := by
    unfold prices
    linarith only [Article169.A94N13.transfer N 1,Article169.A94N13.transfer N 5,
      Article169.A94N13.transfer N 19]
  unfold budgetGain
  linarith only [hx,A99N13.signed_partition N]

theorem fees (hn : threshold ≤ N) :
    (∑ i ∈ range 19, Top.feeAP N i) + R70A11.refund N + prices N (slack N) +
      0.7924528 * (lastErr N + negative N) + localGain N + budgetGain N + reserve N <
      1.346819041316344622 * H N := by
  rw [fees_exact]
  unfold reserve
  linarith only [P13.hpos (above hn)]


open private Article169.A97N03.biasedCore from A97N03
open private Article169.Next75A17.base_id from Next75A17

/-- Price the common base on the positive side before subtracting the AP bill.
The coefficient 5.18 is below the core coefficient 5.18061125... . -/
def carry (N : ℕ) := 5.18 *
  (BE11.base N - 12.902338932367021202558811075889 * A94N09.scale N) +
  5.8856815 * (A78N06.tripleSlack N - (0.00000258489792 * H N +
    0.00000258490282 * (H N / log N))) +
  (A86N17.splitSaving N - 15.5470187 * (0.000000100049095652698 * H N +
    0.000000100053997652598 * (H N / log N)))

theorem carry_pos (hn : threshold ≤ N) (he : Even N) : 0 < carry N := by
  unfold carry A94N09.scale
  linarith only [A93N16.base_two hn he,A99N03.slack hn he,A93N03.pure_slack hn he]

theorem core (hn : threshold ≤ N) (he : Even N) :
    66.842096168388073898 * H N + 66.842096168499901562 * (H N / log N) +
      A86N17.saved N + 11.6595771 * A93N09.excess N +
      5.18 * (BE11.base N - 12.902338932367021202558811075889 * A94N09.scale N)
      < Budget64.S N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h := Article169.A97N03.biasedCore a hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have hb := A93N16.base_two hn he
  unfold A85N12.full A94N09.scale at h
  unfold BE11.base at hb
  unfold A86N17.saved A86N17.splitSaving BE11.base A94N09.scale
  linarith only [h,hm,ha,hb,Article169.Next75A17.base_id N,B90N11.joint_error a hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem gross (hn : threshold ≤ N) (he : Even N) :
    66.842112937739102061 * H N + 66.842112937955981048 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + Rows94.retained N +
      carry N < Budget64.S N := by
  have h := core hn he
  unfold A86N17.saved at h
  unfold A93N09.gain Rows94.retained carry
  linarith only [h,P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le
    (log_natCast_nonneg N)]

#print axioms carry_pos
#print axioms core
#print axioms gross

/-- Also retain the logarithmic surplus left by the old returned term. -/
def extra (N : ℕ) := reserve N + carry N + 0.000001501969910580472984 * (H N / log N)

theorem extra_pos (hn : threshold ≤ N) (he : Even N) : 0 < extra N :=
  add_pos_of_nonneg_of_pos (add_nonneg (reserve_nn hn he) (carry_pos hn he).le) (mul_pos (by norm_num)
    (div_pos (P13.hpos (above hn)) (by linarith only [K15.huge hn])))

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    65.495297897683776258 * H N + A98N14.returned N + gain N + extra N <
      18 * (D12 N:ℝ) + Rows93.ranks N := by
  have h := J07a.pooled_upper N
  change (Budget64.S N + J07a.credit N - loss N (W N)) / 18 - (B b170 N:ℝ) ≤ _ at h
  have ht := V17.total_bound hn
  rw [A94N13.total_eq,A94N13.fees] at ht
  have hs := gross hn he
  unfold A93N09.gain at hs
  unfold extra gain A98N14.returned diagonal A94N09.scale
  rw [P01.split b170,Nat.cast_add]
  linarith only [h,ht,fees hn,hs,P13.hpos (above hn)]

theorem rank3 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (13.078370288864448268 * H N + A98N14.credit N + gain N + extra N -
        tailDebt N - reduced N (charge N) 3) / 18 < (D b170 N:ℝ) := by
  have h := pooled hn he
  rw [P01.split b170,Nat.cast_add,A99N13.rank_eq] at h
  unfold A98N14.credit
  linarith only [h,B95N09.two_price hn he,P13.hpos (above hn)]

#print axioms reserve_nn
#print axioms fees_exact
#print axioms fees
#print axioms extra_pos
#print axioms pooled
#print axioms rank3

/-- Reduction in the old rank deficit, in count units. -/
def rebate (N : ℕ) :=
  (0.000000052887920443284804856100985585752 * H N + extra N) / 18

theorem rebate_gt (hn : threshold ≤ N) (he : Even N) :
    0.000000052887920443284804856100985585752 * H N < 18 * rebate N := by
  unfold rebate
  linarith only [extra_pos hn he]

theorem rank_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - Gap99.ranks N + rebate N < (D b170 N:ℝ) := by
  rw [Gap99.ranks,A99N13.rank_eq,rebate]
  linarith only [rank3 hn he]

/-- This last implication still requires a pointwise bound for the actual ranks. -/
theorem article
    (h : ∀ N : ℕ, Even N → threshold ≤ N → Gap99.ranks N ≤ rebate N) : Statement312 := by
  intro N he hn
  linarith only [rank_margin hn he,h N he hn]

#print axioms rebate_gt
#print axioms rank_margin
#print axioms article

end Article169.A100N13
