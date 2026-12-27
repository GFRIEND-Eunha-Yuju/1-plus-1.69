import Close84
import A81N18
import A81N16

/-! Two windows, with a single account for the pair strip and disjoint
third and fourth order losses. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.A85N16
open Finset Real Charge55 Sift Window78
open A79N16 (fee_nn orient debit)
open A80N14.Exclusion (released)
open A81N16 (kept improvement)
open A81N18 (fresh singleBack)
open A81N18.Reserve (third spare)
open private Article169.A77N16.loss Article169.A77N16.loss_nn
  Article169.A77N16.shared Article169.A77N16.shared_nn Article169.A77N16.exact0 from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.R71A12.family from R71A12
open private Article169.A76N13.family from A76N13
open private Article169.A80N16.floor from A80N16
open private Article169.A81N16.short_raw Article169.A81N16.priced
  Article169.A81N16.booked Article169.A81N16.buffer Article169.A81N16.paid
  Article169.A81N16.strip_data Article169.A81N16.pair_price Article169.A81N16.left_short from A81N16
open private Article169.A81N18.aggregate from A81N18
variable {N : ℕ}

/-- The observed excess over the lower test is usable once in each
of the three copies of the triple count, except for the transfer to pairs. -/
def cubic (N : ℕ) := Base58.triples N -
  (0.00749985724539 * (H N + 0.99999999999 * (H N / log N)) -
    Article169.A77N16.loss N (Triple67.window N))
def thirdFree (N : ℕ) := 1.00000000000001 * A79N16.fee N 3 -
  Article169.A77N16.shared N - Article169.A77N16.loss N (Triple67.window N)
def fourthFree (N : ℕ) := 0.0018127252336441469372391 * H N +
  1.00000000000001 * A79N16.fee N 4 - Quartic70.fourth N

theorem reserves (hn : threshold ≤ N) (he : Even N) :
    0 ≤ cubic N ∧ third N ≤ thirdFree N ∧ 1.00000000000001 * spare N ≤ fourthFree N := by
  unfold cubic thirdFree fourthFree A81N18.Reserve.spare
  exact ⟨sub_nonneg.mpr (Article169.A77N16.exact0 hn he),
    by linarith only [A81N18.Reserve.third_joint hn he],
    by linarith only [A81N18.Reserve.fourth_sharp hn he]⟩

/-- Lift the 011 row rebate through the weighted pair estimate.
The quartic moment here is the actual moment, before any upper sieve. -/
private theorem lifted (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + released N + Article169.A81N16.booked N +
      (2 * cubic N + fresh N + singleBack N + 4 * fourthFree N) <
        ((Band59.short N).card : ℝ) := by
  unfold Article169.A80N16.floor Article169.A81N16.booked cubic fourthFree
  have ha := Article169.A81N16.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold debit Article169.A77N16.shared
  linarith only [ha,Article169.A81N18.aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    Article169.A81N16.priced hn he,P13.hpos (above hn),hq]

def liftGain (N : ℕ) := max (improvement N)
  (2 * cubic N + fresh N + singleBack N + 4 * fourthFree N)

theorem before (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + released N + Article169.A81N16.booked N +
      liftGain N < ((Band59.short N).card : ℝ) := by
  rw [liftGain,add_max]
  exact max_lt (A81N16.before hn he) (lifted hn he)

def common (N : ℕ) := kept N + liftGain N + 2 * thirdFree N

theorem common_lower (hn : threshold ≤ N) (he : Even N) :
    0.0000001505766002 * H N + kept N + A81N18.fromNew N + 2 * cubic N +
      1.95878 * thirdFree N + 3.97252 * fourthFree N < common N := by
  have h := A81N18.Reserve.floor hn he
  unfold A81N18.keep at h
  obtain ⟨_,ht,hf⟩ := reserves hn he
  have hg : 2 * cubic N + fresh N + singleBack N + 4 * fourthFree N ≤ liftGain N :=
    le_max_right _ _
  unfold common
  linarith only [h,hg,ht,hf]

#print axioms before
#print axioms common_lower

open A79N08 (err early earlyPrice choice shortChoice)
open private Article169.A81N16.reduce from A81N16
open private Article169.A79N08.early_price from A79N08

/-- What the simultaneous anchor and inner panel charges actually leave.
Both Anchor57.loss terms cancel, with their original rational weights. -/
def clearStrip (N : ℕ) :=
  (1.284 - 249/1698) * orient N - earlyPrice N -
  (2 * (409/566) - 249/1698) * B76N08.error N - 0.766 * err N 0.216 0.22975

theorem clear_eq (N : ℕ) :
    orient N + Article169.A81N16.booked N - Article169.A81N16.paid N =
      clearStrip N + (41/1698) * 1.00000000000001 * A79N16.fee N 2 := by
  unfold clearStrip Article169.A81N16.booked Article169.A81N16.buffer Article169.A81N16.paid
  ring

/-- The unbilled part of the interval is common to both endpoints. -/
def cutFree (N : ℕ) := 0.080518404592 * H N + 0.766 * err N 0.216 0.22975 -
  (A79N08.bill N 0.216 0.222 + choice N)

theorem cutFree_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ cutFree N :=
  sub_nonneg.mpr (A80N14.all_cuts hn he)

private theorem price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + A78N03.credit N 0.222 + choice N + A80N14.leftTotal N +
      A80N14.cornerGain N + cutFree N ≤
        Pair77.rest N + 0.54293047765611 * H N + Article169.A81N16.paid N := by
  have h := A79N08.net_pair hn
  unfold A79N08.net at h
  unfold cutFree Article169.A81N16.paid
  linarith only [h,Article169.A81N16.reduce hn he]

private theorem short_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + A78N03.credit N 0.22808 + shortChoice N + A80N14.leftTotal N +
      A80N14.cornerGain N + cutFree N ≤
        Strip77.rest N + 0.62751676772611 * H N + Article169.A81N16.paid N := by
  have h := A79N08.net_split N (by norm_num : (0.216:ℝ) ≤ 0.222) (by norm_num : (0.222:ℝ) ≤ 0.22808)
  rw [A79N08.net_pair hn,A79N08.net_short hn] at h
  unfold shortChoice A79N08.increment
  linarith only [h,price hn he]

def uncharged (N : ℕ) :=
  2.00000000000002 * A79N16.fee N 1 + 0.9999700000000099997 * A79N16.fee N 3 +
  3.00000000000004 * (totalErr N - R70A12.markedErr N) +
  4.00000000000004 * (R70A12.markedErr N -
    (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3 + A79N16.fee N 4))

theorem uncharged_ge (N : ℕ) : A80N14.unused N ≤ uncharged N := by
  unfold uncharged A80N14.unused
  linarith only [A79N16.split_marked N,R70A12.marked_le N,fee_nn N 1,fee_nn N 3]

/-- The short count alone does not pay the pair-transfer fee. -/
def separate (N : ℕ) := cubic N + thirdFree N + Article169.A77N16.shared N +
  1.00000000000001 * A79N16.fee N 1 + (totalErr N - R70A12.markedErr N)

theorem separate_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ separate N := by
  unfold separate
  obtain ⟨hc,ht,_⟩ := reserves hn he
  linarith only [hc,ht,A81N18.Reserve.third_nn N,Article169.A77N16.shared_nn N,
    fee_nn N 1,R70A12.marked_le N]

def returned (N : ℕ) := common N + cutFree N + uncharged N

def pairLeft (N : ℕ) := choice N + clearStrip N + 1.00000000000001 * A79N16.fee N 2 -
  Window79.pairGain N
def shortLeft (N : ℕ) := shortChoice N + clearStrip N + 2.00000000000002 * A79N16.fee N 2 -
  Window79.shortGain N

theorem pair (hn : threshold ≤ N) (he : Even N) :
    0.201718189794543809836547621716121422 * H N +
      6.191978599049586524147227031460674157 * (H N / log N) -
      4.00000000000005 * totalErr N - cost N + Select83.refunds N + returned N +
      pairLeft N < (D b170 N : ℝ) := by
  have h := before hn he
  unfold Article169.A80N16.floor debit at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Select83.refunds cost credit shortCredit A78N16.saved returned common kept
    uncharged pairLeft thirdFree
  linarith only [B81N20.balance hn he,A79N04.book hn,Balance78.separate hn,h,
    price hn he,clear_eq N,hp,hh,B81N19.off_diagonal hn he]

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00243795465938234 * H N + 0.63745000412080076 * (H N / log N) -
      4.00000000000004 * totalErr N - shortNet N + Window79.shortGain N +
      returned N + shortLeft N + separate N < ((Band59.short N).card : ℝ) := by
  have h := before hn he
  unfold Article169.A80N16.floor debit at h
  have hh := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  unfold shortNet shortCredit A78N16.saved returned common kept uncharged shortLeft separate
    cubic thirdFree
  linarith only [h,short_price hn he,clear_eq N,hh]

#print axioms pair
#print axioms short

/-- Keep the entire fixed strip gap. Its nonnegativity uses disjoint
pair labels in addition to the oriented slice. -/
def stripFree (N : ℕ) := clearStrip N - 0.277 * orient N +
    0.5 * (1.00000000000001 * A79N16.fee N 2 - A78N15.pairBudget N)

theorem strip_lower (hn : threshold ≤ N) (he : Even N) :
    0.18635 * early N + 0.06177 * B76N08.error N +
      0.59435 * err N 0.216 0.22975 + 0.5 * err N 0.22975 0.2945 +
      0.86035 * (orient N - early N - B76N08.error N - err N 0.216 0.22975)
      ≤ stripFree N := by
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  unfold stripFree clearStrip
  linarith only [A80N14.disjoint_price hn he,Article169.A81N16.strip_data hn,
    Article169.A79N08.early_price N,A79N08.early_nn N,hb,A79N08.err_nn N 0.216 0.22975]

private theorem strip_pos (hn : threshold ≤ N) (he : Even N) :
    0.048 * early N ≤ stripFree N := by
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [strip_lower hn he,Article169.A81N16.strip_data hn,A79N08.early_nn N,hb,
    A79N08.err_nn N 0.216 0.22975,A79N08.err_nn N 0.22975 0.2945]

def pairCredit (N : ℕ) (u : ℝ) :=
  0.500000000000005 * A79N16.fee N 2 + stripFree N - 0.048 * early N +
    min (choice N + 0.048 * early N) (0.36672 * u - 0.00006804140458 * H N)

def shortCreditAt (N : ℕ) (u : ℝ) :=
  0.777000000000015 * A79N16.fee N 2 + stripFree N + separate N +
    min (shortChoice N) (1.04172 * u - 0.00009953196635 * H N)

/-- The moving endpoint need not be priced independently of its return.
Retain at least 2.95 units of any saved global error on both branches. -/
theorem endpoints (hn : threshold ≤ N) (he : Even N) {u : ℝ} (hu : totalErr N ≤ u) :
    pairCredit N u + 2.95 * (u - totalErr N) ≤
      pairLeft N + 4.00000000000005 * (u - totalErr N) ∧
    shortCreditAt N u + 2.95 * (u - totalErr N) ≤
      shortLeft N + separate N + 4.00000000000004 * (u - totalErr N) := by
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : A79N16.fee N 2 ≤ totalErr N := by
    linarith only [A79N16.split_error N,fee_nn N 1,fee_nn N 3,fee_nn N 4]
  have ho : early N ≤ orient N := by
    linarith only [Article169.A81N16.strip_data hn,hb,A79N08.err_nn N 0.216 0.22975]
  have hD := A80N16.orient_le hn he
  have hp := A78N15.pairBudget_nn N
  constructor
  · unfold pairCredit pairLeft stripFree Window79.pairGain A79N08.returned
    rcases max_choice (0.277 * orient N + 0.5 * A78N15.pairBudget N)
      (0.00006804140458 * H N + orient N +
        (0.679 * (1.000000000001 * totalErr N - B76N08.error N) + 0.092 * early N) +
        choice N - 1.812721 * totalErr N) with h|h <;> rw [h]
    · linarith only [hu,min_le_left (choice N + 0.048 * early N)
        (0.36672 * u - 0.00006804140458 * H N)]
    · linarith only [hu,ht,hb,ho,hD,hp,Band55.total_nonneg N,
        min_le_right (choice N + 0.048 * early N) (0.36672 * u - 0.00006804140458 * H N)]
  · unfold shortCreditAt shortLeft stripFree Window79.shortGain A79N08.returned
    rcases max_choice (0.277 * orient N + 0.5 * A78N15.pairBudget N + 0.723 * A79N16.fee N 2)
      (0.00009953196635 * H N + orient N +
        (0.679 * (1.000000000001 * totalErr N - B76N08.error N) + 0.092 * early N) +
        shortChoice N - 1.812721 * totalErr N) with h|h <;> rw [h]
    · linarith only [hu,min_le_left (shortChoice N) (1.04172 * u - 0.00009953196635 * H N)]
    · linarith only [hu,ht,hb,ho,hD,hp,Band55.total_nonneg N,
        min_le_right (shortChoice N) (1.04172 * u - 0.00009953196635 * H N)]

/-- Shared refunds left after cashing the narrow 011 incidence. -/
def saved (N : ℕ) := kept N + cutFree N + uncharged N + A81N18.fromNew N +
  2 * cubic N + 1.95878 * thirdFree N + 3.97252 * fourthFree N

theorem saved_ge (hn : threshold ≤ N) (he : Even N) :
    kept N + A80N14.unused N ≤ saved N := by
  obtain ⟨hc,ht,hf⟩ := reserves hn he
  unfold saved
  linarith only [hc,ht,hf,uncharged_ge N,A81N18.Reserve.third_nn N,
    A81N18.Reserve.spare_nn N,A81N18.fromNew_nn N,cutFree_nn hn he]

theorem returned_ge (hn : threshold ≤ N) (he : Even N) :
    0.0000001505766002 * H N + saved N < returned N := by
  unfold saved returned
  linarith only [common_lower hn he]

#print axioms endpoints
#print axioms returned_ge

theorem small_tilt (hn : threshold ≤ N) (herr : totalErr N ≤ 0.000285 * H N) :
    improvement N = 0 := by
  have h4 : A79N16.fee N 4 ≤ 0.000285 * H N := by
    linarith only [herr,A79N16.split_error N,fee_nn N 1,fee_nn N 2,fee_nn N 3]
  have hp := P13.hpos (above hn)
  unfold improvement
  rw [max_eq_left (by linarith only [hp,h4] :
    0.514800000000005148 * A79N16.fee N 4 - 0.00050863738 * H N ≤ 0)]
  exact max_eq_left (by linarith only [hp,h4])

def rest (N : ℕ) (u : ℝ) := saved N + 2.95 * (u - totalErr N)

theorem credit_bounds (hn : threshold ≤ N) (he : Even N) {u : ℝ}
    (hl : 0.000186 * H N ≤ u) (hu : totalErr N ≤ u) :
    kept N + A80N14.unused N ≤ rest N u ∧
    0.500000000000005 * A79N16.fee N 2 ≤ pairCredit N u ∧
    0.777000000000015 * A79N16.fee N 2 + separate N ≤ shortCreditAt N u := by
  have hp := P13.hpos (above hn)
  have ha := strip_pos hn he
  have hb := A79N08.early_nn N
  have hc := A79N08.choice_nonneg N
  have hs := A79N08.shortChoice_nonneg N
  have h1 := le_min (show 0 ≤ choice N + 0.048 * early N by linarith only [hc,hb])
    (show 0 ≤ 0.36672 * u - 0.00006804140458 * H N by linarith only [hp,hl])
  have h2 := le_min hs
    (show 0 ≤ 1.04172 * u - 0.00009953196635 * H N by linarith only [hp,hl])
  unfold rest pairCredit shortCreditAt
  exact ⟨by linarith only [hu,saved_ge hn he],by linarith only [ha,h1],
    by linarith only [ha,h2,hb]⟩

/-- Both tests pay the target. The two lower bounds hold simultaneously
for the same count, so either cost can be used. -/
def front (N : ℕ) (u a b : ℝ) : Prop :=
  let goal := (3439258:ℝ) / 10^12 * H N
  goal + rest N u + max
    (a * H N + 6.191978599049586524147227031460674157 * (H N / log N) -
      cost N + Select83.refunds N + pairCredit N u)
    (b * H N + 0.63745000412080076 * (H N / log N) -
      shortNet N + Window79.shortGain N + shortCreditAt N u) < (D b170 N : ℝ)

private theorem cap (hn : threshold ≤ N) (he : Even N) {u a b : ℝ} (hu : totalErr N ≤ u)
    (ha : a * H N + 4.00000000000005 * u ≤ 0.201714901113144009836547621716121422 * H N)
    (hb : b * H N + 4.00000000000004 * u ≤ 0.00243466597798254 * H N) :
    front N u a b := by
  have hc : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) := Nat.cast_le.mpr
    (Band59.lower_count hn (show Band59.index ≤ b170 by norm_num [Band59.index,b170]))
  obtain ⟨h₁,h₂⟩ := endpoints hn he hu
  unfold front rest
  dsimp only
  rw [add_max]
  exact max_lt (by linarith only [pair hn he,h₁,returned_ge hn he,ha])
    (by linarith only [short hn he,h₂,returned_ge hn he,hb,hc])

theorem budgets (hn : threshold ≤ N) (he : Even N)
    (herr : totalErr N ≤ 0.000186 * H N) :
    front N (0.000186 * H N) 0.200970901113144000536547621716121422
      0.00169066597798253256 :=
  cap hn he herr (by apply le_of_eq; ring) (by apply le_of_eq; ring)

theorem medium (hn : threshold ≤ N) (he : Even N)
    (herr : totalErr N ≤ 0.000285 * H N) :
    front N (0.000285 * H N) 0.200574901113143995586547621716121422
      0.00129466597798252860 :=
  cap hn he herr (by apply le_of_eq; ring) (by apply le_of_eq; ring)

theorem plain (hn : threshold ≤ N) (he : Even N) (hc : ¬ ∃ p z, Page81.Candidate N p z) :
    front N (0.000186 * H N) 0.200970901113144000536547621716121422
      0.00169066597798253256 :=
  budgets hn he (Floor82.plain_error hn he (.inl ⟨hc,rfl⟩))

theorem alternative (hn : threshold ≤ N) (he : Even N) :
    (∃! t : A80N05.Pair × ℂ, Range83.Window N t.1 t.2) ∨
    front N (0.000285 * H N) 0.200574901113143995586547621716121422
      0.00129466597798252860 := by
  rcases Range83.unique hn he with h|h
  · exact Or.inr (medium hn he h)
  exact Or.inl h

#print axioms credit_bounds
#print axioms budgets
#print axioms medium
#print axioms plain
#print axioms alternative

section Pool
open BQ16 (countAt)
open A81N18 (fromFee fromSide fromNew fromCubic pricedError)
open A80N18 (pool poolAt)

/-- Price one and the same nonfree fee once. For k ≤ 3 there is no
withdrawal by fromFee. The largest k(4-k) is 4, at k=2. -/
theorem pool_price (N : ℕ) :
    (500/89) * (0.021125 * A80N18.pool N) + fromFee N ≤ (500/89) * A79N18.collected N := by
  rw [A80N18.pool,mul_sum,mul_sum,fromFee,← sum_add_distrib,A79N18.collected,
    A78N18.anchored,sum_filter,mul_sum]
  refine sum_le_sum fun p _ => ?_
  by_cases h0 : countAt N p 0 = 0
  · rw [A81N18.fee_support (N := N) (p := p) (by omega) (by omega)]
    simp [poolAt,h0]
  rw [ite_eq_left h0]
  by_cases h4 : 4 ≤ countAt N p 0
  · have hz : poolAt N p = 0 := by
      simp [poolAt,Nat.sub_eq_zero_of_le h4]
    have hr : (A81N18.rate (countAt N p 0) : ℝ) ≤ 1000 := by
      unfold A81N18.rate
      split_ifs <;> norm_num
    have hf : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
    rw [hz,mul_zero,mul_zero,zero_add]
    apply (min_le_right _ (A81N18.ceilingAt N p)).trans
    unfold A81N18.ceilingAt
    linarith only [mul_le_mul_of_nonneg_right hr hf]
  rw [A81N18.fee_support (N := N) (p := p) (by omega) (by omega),add_zero]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h : (4 - countAt N p 0) * countAt N p 0 ≤ 4 := by
    have : countAt N p 0 = 1 ∨ countAt N p 0 = 2 ∨ countAt N p 0 = 3 := by omega
    rcases this with h|h|h <;> rw [h] <;> decide
  have hu : ((4 - countAt N p 0) * countAt N p 0) * (countAt N p 1).choose 2 * 845 ≤
      4 * Balance78.units (countAt N p 1) (countAt N p 2) := by
    refine (Nat.mul_le_mul_right 845 (Nat.mul_le_mul_right _ h)).trans ?_
    unfold Balance78.units
    omega
  have hr := (Nat.cast_le (α := ℝ)).mpr hu
  push_cast at hr
  unfold poolAt Balance78.fee
  linarith only [hr]

theorem from_pool (hn : threshold ≤ N) (he : Even N) :
    fromSide N + fromFee N + (500/89) * A79N18.untouched N + 0.00000130061114 * H N ≤
      A78N16.rebate N + (500/89) * Balance78.rebate N +
      0.357 * thirdFree N + 0.238 * fourthFree N := by
  have h := A81N18.Reserve.bounded hn
  unfold A81N18.Reserve.hit at h
  obtain ⟨_,ht,hf⟩ := reserves hn he
  rw [A79N18.split]
  linarith only [pool_price N,(A81N18.low_caps N).2,A80N18.side_limit N,
    A81N18.Reserve.narrow hn he,(max_le_iff.mp h).1,ht,hf,A81N18.Reserve.third_nn N,
    A81N18.Reserve.spare_nn N,P13.hpos (above hn)]

private theorem reserve_rows (hn : threshold ≤ N) (he : Even N) :
    0.002119769832614 * H N + 0.002118469221472 * (H N / log N) +
      (500/89) * A79N18.untouched N + A79N13.returned N ≤
    fromNew N + A78N16.rebate N + A78N16.saved N + (500/89) * Balance78.rebate N +
      Window79.extra N + 0.357 * thirdFree N + 0.238 * fourthFree N +
      0.041258 * A79N16.fee N 2 := by
  have h := A81N18.with_cubic hn he
  unfold A81N18.keep A81N18.used at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hc : 0 ≤ A79N18.correction N := sum_nonneg fun _ _ => by positivity
  linarith only [h,from_pool hn he,A80N18.extra_exact N,A80N18.rectangle hn he,
    A80N18.other_ge hn,(A81N18.high_caps N).2,A81N18.saved_left N,
    A81N18.loss_nn N 1,A81N18.loss_nn N 2,hc,hp,hh,fee_nn N 2]

private theorem recovered (hn : threshold ≤ N) :
    0.000214187349269 * (H N + H N / log N) ≤ B81N20.recovered N := by
  have hp := P13.hpos (above hn)
  have hm : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (A81N13.extra_nonneg hn)
      (mul_nonneg (by norm_num) (A81N04.earlyRebate_nonneg N))))
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (A81N04.retainedRebate_nonneg N))) (le_max_left _ _)
  unfold B81N20.margin at hm
  linarith only [hp,hm,div_nonneg hp.le (Real.log_natCast_nonneg N)]
end Pool

#print axioms pool_price
#print axioms from_pool
#print axioms reserve_rows

/-- The two parts left to control, after removing the paid row fees. -/
def due (N : ℕ) := A80N18.bill N - B81N19.combined N

def retained (N : ℕ) :=
  kept N + cutFree N + uncharged N + 2 * cubic N +
    1.60178 * thirdFree N + 3.73452 * fourthFree N +
    A78N03.credit N 0.222 + 2 * A78N17.plus00 N + A80N13.uplift N +
    (500/89) * A79N18.untouched N + A79N13.returned N +
    choice N + stripFree N + 0.277 * orient N + 0.5 * A78N15.pairBudget N +
    0.458742000000005 * A79N16.fee N 2

theorem retained_ge (hn : threshold ≤ N) (he : Even N) :
    kept N + A80N14.unused N + 0.458742000000005 * A79N16.fee N 2 +
      A78N03.credit N 0.222 + choice N ≤ retained N := by
  obtain ⟨hc,ht,hf⟩ := reserves hn he
  unfold retained
  linarith only [hc,ht,hf,A81N18.Reserve.third_nn N,A81N18.Reserve.spare_nn N,
    cutFree_nn hn he,uncharged_ge N,A78N17.plus_nonneg N,A80N13.uplift_nonneg hn he,
    A79N18.untouched_nn N,A79N13.returned_nonneg N,strip_pos hn he,A79N08.early_nn N,
    A79N16.orient_nn N,A78N15.pairBudget_nn N]

/-- This is a second account: it exchanges the old cost and refunds for
the gross bill, after paying for the mixed cubic and the rectangle. -/
theorem settled (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ) / 10^12 * H N + 0.204048858295027009836547621716121422 * H N +
      6.194311255620327524147227031460674157 * (H N / log N) -
      4.00000000000005 * totalErr N - due N + retained N < (D b170 N : ℝ) := by
  have h := pair hn he
  have hr := returned_ge hn he
  unfold cost Select83.refunds credit shortCredit pairLeft at h
  unfold saved at hr
  unfold due A80N18.bill retained stripFree
  linarith only [h,hr,reserve_rows hn he,recovered hn]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    (∃! t : A80N05.Pair × ℂ, Range83.Window N t.1 t.2) ∨
    0.202908858295026995586547621716121422 * H N +
      6.194311255620327524147227031460674157 * (H N / log N) + retained N < due N := by
  rcases Range83.unique hn he with h|h
  · exact Or.inr (by linarith only [settled hn he,hd,h])
  exact Or.inl h

#print axioms retained_ge
#print axioms settled
#print axioms obstruction
end Article169.A85N16
