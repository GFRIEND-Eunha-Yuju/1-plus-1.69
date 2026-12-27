import Tight89
import B89N17
import B89N04
import B89N07
import B89N13

/-! R90 task 14. Keep the observed side-pair incidence through the marked
triple and quartic cuts. Each cut is charged on its own support. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A90N14
open Finset Real Charge55
open Close86 (gap)
open A86N11 (countPairs)
open A88N14 (unusedError)
open Cut87 (bill)
open C86N04 (four peak)
open A88N04 (three)
open Reduce88 (survivor)
open Volume88 (sideRows)
open B89N15 (low)
open Tight89 (extra)
variable {N : ℕ}

/-- Intersect before removing the fringe. Keep the actual peak in the panel. -/
theorem fringe (hn : threshold ≤ N) (he : Even N) :
    Close87.left N ≤ Close87.net N + bill N (peak N) + 0.0620016039864 * H N := by
  have hs : B89N17.fringe N ⊆ B86N11.thin N :=
    fun _ hp => (mem_filter.mp (mem_filter.mp (mem_inter.mp hp).2).1).1
  have hx : bill N (Cut87.tailRows N 39000) ≤ bill N (Panel87.middle N) +
      bill N (B89N17.fringe N) := by
    have h := Cut87.cut N (Cut87.tailRows N 39000) _ hs
    rw [show Cut87.tailRows N 39000 \ B89N17.fringe N = Panel87.middle N by
      ext p; simp [B89N17.fringe,Panel87.middle]] at h
    exact h
  have hi : bill N (Panel87.middle N) ≤ bill N (Panel87.remaining N) +
      bill N (C86N10.core N 0.2945) := Cut87.cut N _ _ (filter_subset _ _)
  have hr : C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N 0.45 := by
    have ht := Cut87.cut N (Cut87.plain N) (C86N05.part N (C86N05.node 39000))
      (filter_subset _ _)
    change C86N02.rest N ≤ bill N (Cut87.strip N 39000) +
      C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by norm_num; exact h
  have hp : bill N (Cut87.strip N 39000) ≤ bill N (Cut87.tailRows N 39000) +
      bill N (peak N) := Cut87.cut N _ _ (Subset.trans (filter_subset _ _) (filter_subset _ _))
  unfold Close87.left Close87.net
  linarith only [B89N17.fringe_bill hn he,h2,hx,hi,hr,hp,B89N05.Triangle.central hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + Panel87.credit N ≤
      bill N (three N) + bill N (four N) + 0.0620016039864 * H N := by
  have h := fringe hn he
  unfold Close87.net at h
  linarith only [h,B89N17.separate hn]

theorem survivor_net (hn : threshold ≤ N) (he : Even N) :
    0.096108565488897784 * H N + extra N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [Tight89.lower hn he,joint hn he,A88N04.quartic hn he,
    Reduce88.remove_prefix hn he]

theorem pair_net (hn : threshold ≤ N) (he : Even N) :
    0.173903219944191947 * H N + B89N14.rebate N <
      Bill88.net N (survivor N) + 0.178 * countPairs N + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [B89N14.direct hn he,joint hn he,A88N04.quartic hn he,
    Reduce88.remove_prefix hn he]

/-- The actual number of marked rows cut out of the triple or quartic lists. -/
def removedMarks (N : ℕ) : ℝ := ((low N).card:ℝ) + (four N).card

theorem small_cuts (hn : threshold ≤ N) (he : Even N) :
    bill N (three N) + bill N (four N) + B89N04.changeBack N ≤
    bill N (survivor N) + 0.089 * removedMarks N + 0.015029316544897607 * H N := by
  unfold removedMarks
  linarith only [B89N15.complementary N,B89N15.low_bill hn he,
    B89N04.four_identity N,B89N04.half_cost hn he]

theorem marked (hn : threshold ≤ N) (he : Even N) :
    0.310354267183996556 * H N + B89N14.rebate N + B89N04.changeBack N <
      Bill88.net N (survivor N) + 0.089 * removedMarks N +
      0.178 * countPairs N + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [B89N14.direct hn he,joint hn he,small_cuts hn he]

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : Bill88.net N (survivor N) ≤ 0.096108565488897784 * H N + extra N ∨
      Bill88.net N (survivor N) + 0.089 * removedMarks N + 0.178 * countPairs N ≤
        0.310354267183996556 * H N + B89N14.rebate N + B89N04.changeBack N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  rcases h with h|h
  · linarith only [h,survivor_net hn he]
  linarith only [h,marked hn he]


section Tilt
set_option maxHeartbeats 52000000
/- Shift both majorants on the same prime rectangles. The subtraction
is made before the upper sieve, so the unweighted mass enters with
its observed sign. Adapted from A81N13.weighted, one and ordered. -/
open Finset Real Sift Charge55 BQ16 Duo55 GoldbachBelowTwo.Sieve
open private Article169.A78N13.Grid.segment Article169.A78N13.Grid.ordinary_le
  Article169.A78N13.point Article169.A78N13.twice Article169.A78N13.debit
  Article169.A78N13.same Article169.A78N13.mixed Article169.A78N13.sieve
  Article169.A78N13.nn Article169.A78N13.cube2_local Article169.A78N13.code_nn
  Article169.A78N13.codeErr from A78N13
open private Article169.A79N13.tariff Article169.A79N13.basePrice Article169.A79N13.nonneg
  Article169.A79N13.item Article169.A79N13.marked Article169.A79N13.twice
  Article169.A79N13.sieve Article169.A79N13.weighted_count Article169.A79N13.codes
  Article169.A79N13.local_debits from A79N13
open private Article169.R66A10.edge Article169.R66A10.tile Article169.R66A10.width
  Article169.R66A10.zero Article169.R66A10.first Article169.R66A10.spanQ
  Article169.R66A10.gap Article169.R66A10.gap_bounds Article169.R66A10.tile_lower
  Article169.R66A10.limit Article169.R66A10.endpoints Article169.R66A10.tile_nonneg
  Article169.R66A10.prime Article169.R66A10.moments_bound from R66A10
open private Article169.R70A16.cells Article169.R70A16.cover Article169.R70A16.Cover
  Article169.R70A16.bandId Article169.R70A16.tile_band Article169.R70A16.beginAt
  Article169.R70A16.endAt Article169.R70A16.tri21_local Article169.R70A16.tri12_local from R70A16
open private Article169.A76N18.base_nn from A76N18
open private Article169.BP12.apart from Route59.P12
open private Article169.BQ16.keys Article169.BQ16.cross_eq Article169.BQ16.diag_eq
  Article169.BQ16.apart Article169.BQ16.inject from Route60.Q16
variable {i j k p q : ℕ}
open private Article169.A80N13.low Article169.A80N13.A Article169.A80N13.B Article169.A80N13.D2 Article169.A80N13.arg from A80N13
open private Article169.A80N13.plane Article169.A80N13.table Article169.A80N13.corner Article169.A80N13.coeffs Article169.A80N13.mass from A80N13
open private Article169.A80N13.edges Article169.A80N13.gaps Article169.A80N13.split_band Article169.A80N13.cells_info Article169.A80N13.lo_moments from A80N13
open private Article169.A80N13.piece Article169.A80N13.rectangle Article169.A80N13.base Article169.A80N13.initial Article169.A80N13.rate from A80N13
open private Article169.A80N13.rate_nn Article169.A80N13.initial_nn Article169.A80N13.diff Article169.A80N13.moment Article169.A80N13.moment_lower from A80N13
open private Article169.A80N13.budget Article169.A80N13.bill Article169.A80N13.total Article169.A80N13.base_eq Article169.A80N13.item from A80N13
open private Article169.A80N13.numeric11 Article169.A80N13.numeric12 Article169.A80N13.numeric22 Article169.A80N13.clipped11 Article169.A80N13.clipped12 from A80N13
open private Article169.A80N13.clipped22 Article169.A80N13.onPair Article169.A80N13.pair_expand Article169.A80N13.cross_expand Article169.A80N13.paid from A80N13
open private Article169.A80N13.clippedPaid Article169.A80N13.localErr Article169.A80N13.discount Article169.A80N13.estimate Article169.A80N13.direction from A80N13
open private Article169.A80N13.residual Article169.A80N13.err Article169.A80N13.fixedErr Article169.A80N13.signed_triples Article169.A80N13.spent_identity from A80N13
open A80N13 (fixedCredit switching)
open A79N13 (sideErr anchorErr)
open private Article169.BQ16.acts from Route60.Q16
open private Article169.BG08.constant_lower from Route57.G08

open private Article169.A81N13.newTotal Article169.A81N13.newBill Article169.A81N13.finePiece Article169.A81N13.cap Article169.A81N13.floor_cap Article169.A81N13.wedge Article169.A81N13.cross Article169.A81N13.cross_nn Article169.A81N13.arc Article169.A81N13.arc_nn Article169.A81N13.price_le Article169.A81N13.joint_slope Article169.A81N13.cornerDiff Article169.A81N13.jointDiff Article169.A81N13.fineRectangle Article169.A81N13.recovered Article169.A81N13.cornerMoment Article169.A81N13.corner_lower Article169.A81N13.current from A81N13
local notation "newTotal" => Article169.A81N13.newTotal
local notation "newBill" => Article169.A81N13.newBill
local notation "finePiece" => Article169.A81N13.finePiece
local notation "cap" => Article169.A81N13.cap
local notation "floor_cap" => Article169.A81N13.floor_cap
local notation "wedge" => Article169.A81N13.wedge
local notation "cross" => Article169.A81N13.cross
local notation "cross_nn" => Article169.A81N13.cross_nn
local notation "arc" => Article169.A81N13.arc
local notation "arc_nn" => Article169.A81N13.arc_nn
local notation "price_le" => Article169.A81N13.price_le
local notation "cornerDiff" => Article169.A81N13.cornerDiff
local notation "jointDiff" => Article169.A81N13.jointDiff
local notation "fineRectangle" => Article169.A81N13.fineRectangle
local notation "recovered" => Article169.A81N13.recovered
local notation "cornerMoment" => Article169.A81N13.cornerMoment
local notation "corner_lower" => Article169.A81N13.corner_lower
local notation "current" => Article169.A81N13.current

private def raised (N : ℕ) (t : Finset ℕ) :=
  (Article169.A79N13.tariff N t - 0.0405) * BG17.main N t

private theorem at_least (i j : ℕ) : 0.0405 ≤ (Article169.A80N13.base i j:ℝ) := by
  unfold Article169.A80N13.base
  split_ifs <;> norm_num

private theorem weighted (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95)
    (hp : p ∈ Article169.R66A10.tile N i) (hq : q ∈ Article169.R66A10.tile N j) :
    Article169.A80N13.onPair (raised N) p q ≤ BE11.base N *
      (((Article169.A80N13.initial i j:ℝ) - 0.0405) * finePiece N i j (p,q) - (Article169.A80N13.rate i j:ℝ) * (Article169.A80N13.A (i+j):ℝ) * cornerDiff N i j p q) := by
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  obtain ⟨a,b,d⟩ := Article169.A80N13.coeffs (k:=i+j) (by omega) (by omega)
  have hx := (Article169.A80N13.gaps hn hi hp).1
  have hy := (Article169.A80N13.gaps hn hj hq).1
  have hp0 := Article169.R66A10.tile_nonneg hp
  have hq0 := Article169.R66A10.tile_nonneg hq
  have hmin : (Article169.A80N13.A (i+j):ℝ) ≤
      cap (i+j) (Article169.R66A10.gap N i p) (Article169.R66A10.gap N j q) := by
    exact floor_cap (by omega) (by omega) hx hy
  let w := max ((Article169.A80N13.base i j):ℝ) (0.2945 - (V04.size N p + V04.size N q))
  have hw : 0 ≤ w - 0.0405 := sub_nonneg.mpr ((at_least i j).trans (le_max_left _ _))
  have eq : Article169.A80N13.onPair (raised N) p q = (w-0.0405) * Article169.A78N13.point N p q := by
    by_cases h : p = q
    · simp [Article169.A80N13.onPair,Article169.A78N13.point,h]
    rw [Article169.A80N13.onPair,Article169.A78N13.point,ite_eq_right h,ite_eq_right h,
      raised,Article169.A79N13.tariff,sum_pair h,Article169.A80N13.base_eq hn hi hj hp hq]
  obtain ⟨wl,wr⟩ := wedge i j hx (Article169.A80N13.gaps hn hi hp).2 hy (Article169.A80N13.gaps hn hj hq).2
  have hc : w ≤ (Article169.A80N13.initial i j:ℝ) - (Article169.A80N13.rate i j:ℝ) *
      (Article169.R66A10.gap N i p + Article169.R66A10.gap N j q + (cross i j:ℝ)*(arc (Article169.R66A10.gap N i p) + arc (Article169.R66A10.gap N j q))) := by
    have hh : Article169.A80N13.rate i j ≤ 1 ∧ Article169.A80N13.rate i j ≤ (Article169.A80N13.initial i j - Article169.A80N13.base i j)*1000 :=
      ⟨min_le_left _ _,min_le_right _ _⟩
    have ha := (Rat.cast_le (K:=ℝ)).mpr hh.1
    have hb := (Rat.cast_le (K:=ℝ)).mpr hh.2
    have hc := (Rat.cast_le (K:=ℝ)).mpr (show 0.2945 - Article169.R66A10.edge i -
      Article169.R66A10.edge j ≤ Article169.A80N13.initial i j from le_max_right _ _)
    push_cast at ha hb hc
    refine max_le ?_ ?_
    · linarith only [hb,wl]
    have e (r k : ℕ) : (Article169.R66A10.edge k:ℝ) + Article169.R66A10.gap N k r =
        V04.size N r := by unfold Article169.R66A10.gap V04.size; ring
    rw [← e p i,← e q j]
    linarith only [hc,wr]
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (price_le hn he hi hj hp hq) hw).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Article169.A76N18.base_nn N he)
  have h := mul_le_mul_of_nonneg_right (sub_le_sub hc (le_refl (0.0405:ℝ))) (a.trans hmin)
  have h' := mul_le_mul_of_nonneg_left
    (Article169.A81N13.joint_slope (k:=i+j) (by omega) (by omega) hx hy) (Article169.A80N13.rate_nn i j)
  have hh := mul_le_mul_of_nonneg_left hmin
    (mul_nonneg (mul_nonneg (Article169.A80N13.rate_nn i j) (cross_nn i j))
      (add_nonneg (arc_nn hx (Article169.A80N13.gaps hn hi hp).2) (arc_nn hy (Article169.A80N13.gaps hn hj hq).2)))
  simp only [Article169.A81N13.finePiece,Article169.A81N13.cornerDiff,Article169.A81N13.jointDiff,Article169.A80N13.diff]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hp0) hq0,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' hp0) hq0,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hp0) hq0]


private theorem tile_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 36 95)
    (hj : j ∈ Ico 36 95) :
    (∑ q ∈ Article169.R66A10.tile N j, ∑ p ∈ Article169.R66A10.tile N i,
      Article169.A80N13.onPair (raised N) p q) ≤
      BE11.base N * ((newBill true i j:ℝ) - 0.0405 * (newBill false i j:ℝ)) := by
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  have hr := mul_nonneg (Article169.A80N13.rate_nn i j)
    (Article169.A80N13.coeffs (k:=i+j) (by omega) (by omega)).1
  have hw : 0 ≤ (Article169.A80N13.initial i j:ℝ) - 0.0405 :=
    sub_nonneg.mpr ((at_least i j).trans (Rat.cast_le.mpr (le_max_left _ _)))
  have hp := mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left (fineRectangle hn hi hj) hw)
      (mul_le_mul_of_nonneg_left (corner_lower hn hi hj) hr)) (Article169.A76N18.base_nn N he)
  have h := sum_le_sum (s:=Article169.R66A10.tile N j) fun q hq =>
    sum_le_sum (s:=Article169.R66A10.tile N i) fun p hp => weighted hn he hi hj hp hq
  simp only [← mul_sum,sum_sub_distrib] at h
  refine h.trans (hp.trans_eq ?_)
  simp only [Article169.A81N13.newBill,Bool.false_eq_true,ite_true,ite_false]
  push_cast
  ring

private theorem ordered (hn : threshold ≤ N) (he : Even N) {a c : ℕ}
    (ha : a = 1 ∨ a = 2) (hc : c = 1 ∨ c = 2) :
    (∑ q ∈ J12a.band N c, ∑ p ∈ J12a.band N a,
      Article169.A80N13.onPair (raised N) p q) ≤
      BE11.base N * ((newTotal true a c:ℝ) - 0.0405 * (newTotal false a c:ℝ)) := by
  rw [Article169.A80N13.split_band hn hc]
  simp_rw [Article169.A80N13.split_band hn ha]
  simp only [Article169.A81N13.newTotal,Rat.cast_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun j hj ↦ ?_
  rw [sum_comm]
  exact sum_le_sum fun i hi ↦ tile_bound hn he (Article169.A80N13.cells_info ha hi).1
    (Article169.A80N13.cells_info hc hj).1

private theorem normalized (hn : threshold ≤ N) (he : Even N) {a c : ℕ}
    (ha : a = 1 ∨ a = 2) (hc : c = 1 ∨ c = 2) {r : ℚ} (hr : 0 ≤ r)
    (h : 12.902339539813 * (newTotal true a c - 0.0405 * newTotal false a c) ≤ r) :
    (∑ q ∈ J12a.band N c, ∑ p ∈ J12a.band N a,
      Article169.A80N13.onPair (raised N) p q) ≤ (r:ℝ) * H N := by
  have hx := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hx
  refine (ordered hn he ha hc).trans ?_
  rcases le_total 0 ((newTotal true a c:ℝ) - 0.0405 * (newTotal false a c:ℝ)) with hh|hh
  · have hs : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
    refine (mul_le_mul_of_nonneg_right hs hh).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hx (P13.hpos (above hn)).le
  exact (mul_nonpos_of_nonneg_of_nonpos (Article169.A76N18.base_nn N he) hh).trans
    (mul_nonneg (Rat.cast_nonneg.mpr hr) (P13.hpos (above hn)).le)

private theorem cert11 :
    12.902339539813 * (newTotal true 1 1 - 0.0405 * newTotal false 1 1) ≤
    0.007401438483076929310 := by decide +kernel

private theorem cert12 :
    12.902339539813 * (newTotal true 1 2 - 0.0405 * newTotal false 1 2) ≤
    0.0040322974253105321945 := by decide +kernel

private theorem cert22 :
    12.902339539813 * (newTotal true 2 2 - 0.0405 * newTotal false 2 2) ≤
    0.0005856926583936719850 := by decide +kernel


private theorem prices (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ Article169.A78N13.same N 1, raised N t) ≤ 0.003700719241538464655 * H N ∧
    (∑ t ∈ Article169.A78N13.mixed N, raised N t) ≤ 0.0040322974253105321945 * H N ∧
    (∑ t ∈ Article169.A78N13.same N 2, raised N t) ≤ 0.0002928463291968359925 * H N := by
  have a := normalized hn he (Or.inl rfl) (Or.inl rfl) (by norm_num) cert11
  have b := normalized hn he (Or.inl rfl) (Or.inr rfl) (by norm_num) cert12
  have c := normalized hn he (Or.inr rfl) (Or.inr rfl) (by norm_num) cert22
  rw [Article169.A80N13.pair_expand] at a c
  push_cast at a b c
  rw [Article169.A80N13.cross_expand]
  unfold Article169.A78N13.same
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩

local notation "paidAt" => Article169.A80N13.paid
local notation "errAt" => Article169.A80N13.residual
local notation "discAt" => Article169.A80N13.discount
local notation "sameAt" => Article169.A78N13.same
local notation "mixAt" => Article169.A78N13.mixed

/-- Use the signed residual on both branches. The actual pair payment
remains in the bound even when the clipped branch is selected. -/
private theorem cell (hn : threshold ≤ N) (he : Even N)
    {s : Finset (Finset ℕ)} {w r z u : ℝ} (hw : 0.0405 ≤ w)
    (hu : u ≤ z - 0.0405*r + 1e-16)
    (hr : (∑ t ∈ s, BG17.main N t) ≤ r * H N)
    (hz : (∑ t ∈ s, raised N t) ≤ u * H N) :
    (w-0.0405) * paidAt N s + max 0 (discAt N s w r z) ≤
    (w-0.0405) * (r * H N + errAt N s) + 1e-16 * H N := by
  have hp := P13.hpos (above hn)
  rw [add_max]
  refine max_le ?_ ?_
  · have h := (Article169.A80N13.estimate hn he s).trans (add_le_add hr le_rfl)
    unfold Article169.A80N13.paid
    linarith only [hp,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hw)]
  have hh : Article169.A80N13.clippedPaid N s - 0.0405 * paidAt N s ≤
      (∑ t ∈ s, raised N t) + (Article169.A80N13.localErr N s - 0.0405 * errAt N s) := by
    unfold Article169.A80N13.clippedPaid Article169.A80N13.paid
      Article169.A80N13.localErr Article169.A80N13.residual
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have ht : 0.0405 ≤ Article169.A79N13.tariff N t := by
      apply le_max_of_le_left
      unfold Article169.A79N13.basePrice
      split_ifs <;> norm_num
    unfold raised
    linarith only [mul_le_mul_of_nonneg_left (Article169.A80N13.direction hn he t)
      (sub_nonneg.mpr ht)]
  unfold Article169.A80N13.discount
  linarith only [hh,hz,mul_le_mul_of_nonneg_right hu hp.le]

private theorem signed_err (N : ℕ) (s : Finset (Finset ℕ)) :
    -errAt N s ≤ Article169.A78N13.debit N s := by
  rw [Article169.A80N13.residual,← sum_neg_distrib]
  exact sum_le_sum fun t _ => neg_le_abs (Article169.A80N13.err N t)

/-- A tilted bound on the entire common payment. The 11, 12, 22 lower
coefficients are 0.044, 0.0295, 0.015. Only the signed 222 residual is used. -/
theorem clipped_return (hn : threshold ≤ N) (he : Even N) :
    B89N14.price N - 0.0405 * countPairs N - 0.008025862996045834 * H N +
      0.044 * sideErr N ≤ B89N14.balanceReturn N := by
  obtain ⟨u,v,w⟩ := A81N13.values hn he
  obtain ⟨x,y,z⟩ := prices hn he
  have a := cell hn he (w:=0.0845) (z:=0.008653690431512845)
    (by norm_num) (by norm_num) u x
  have b := cell hn he (w:=0.070) (z:=0.013538104489437802)
    (by norm_num) (by norm_num) v y
  have c := cell hn he (w:=0.0555) (z:=0.004896070657204736)
    (by norm_num) (by norm_num) w z
  unfold B89N14.price countPairs B89N14.balanceReturn A80N13.fixedCredit
    Article169.A80N13.fixedErr Article169.A81N13.current
  rw [Article169.BQ16.diag_eq N (by decide : 1 < 3),
    Article169.BQ16.cross_eq (by decide : 1 < 3) (by decide : 2 < 3) (by decide),
    Article169.BQ16.diag_eq N (by decide : 2 < 3)]
  have d1 : (∑ t ∈ powersetCard 2 (J12a.band N 1), Article169.BQ16.acts N t) =
      paidAt N (sameAt N 1) := rfl
  have d2 : (∑ t ∈ powersetCard 2 (J12a.band N 2), Article169.BQ16.acts N t) =
      paidAt N (sameAt N 2) := rfl
  have d3 : (∑ t ∈ Article169.BQ16.keys N 1 2, Article169.BQ16.acts N t) =
      paidAt N (mixAt N) := rfl
  rw [d1,d2,d3]
  linarith only [a,b,c,Article169.A79N13.local_debits N,signed_err N (sameAt N 1),
    signed_err N (mixAt N),signed_err N (sameAt N 2),
    (Article169.A80N13.signed_triples hn he).2.2,P13.hpos (above hn)]

end Tilt

open A79N13 (sideErr anchorErr)
open A85N12 (Account)
open A81N07 (stage)
open private Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open private Article169.Next75A17.base_id Article169.Next75A17.fee from Next75A17
open private Article169.A85N06.mixed_loss from A85N06

/-- A single account for the three early fees, the signed side loss and the
anchor. The side loss is charged at 0.0845 by B89N14.early. -/
def returned (N : ℕ) := 0.038 * sideErr N + 0.178 * anchorErr N

theorem charged (a : Account N) (hn : threshold ≤ N) (he : Even N)
    (ha : Bias79.error N (Sift.modulus a.B) a.Y ≤ 1.011e-61 * H N) :
    unusedError N + returned N + 0.0845 * sideErr N ≤ 3.221088000000033e-12 * H N := by
  have h := A85N12.joint_fine a hn he
  unfold A85N12.fee at h
  have hn4 : 0 ≤ A85N12.net a 4 := sum_nonneg fun _ _ => abs_nonneg _
  unfold unusedError returned
  linarith only [h,ha,hn4,A85N12.split_net a,P13.hpos (above hn)]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.38738518771580507759 * H N + unusedError N + returned N + B89N14.rebate N <
      Close87.left N + 0.178 * countPairs N + 0.178 * gap N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  unfold Close87.left Panel87.credit Balance87.credit Balance87.productSlack C86N18.retained
    B81N20.margin gap B89N14.rebate
  linarith only [B89N14.early a hn he,charged a hn he ha,hs,C86N02.net_identity hn,
    A88N17.sum_fee N,A88N12.tight_account a hn he ha,A79N04.book hn,Balance78.separate hn,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem tilt_floor (hn : threshold ≤ N) (he : Even N) :
    0.0019017124413609 * H N + 0.044 * sideErr N ≤ B89N14.balanceReturn N := by
  have hf : (∑ k ∈ ({2,5,8} : Finset ℕ), Article169.Next75A17.fee N k) ≤
      Next75A17.pairErr N := by
    unfold Article169.Next75A17.fee Next75A17.pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  norm_num [sum_insert] at hf
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hx : 0 ≤ B81N10.extraErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  have hc := clipped_return hn he
  unfold B89N14.price countPairs at hc
  linarith only [hc,hf,hs,ht,hx,hfee 5,hfee 8,Article169.A85N06.mixed_loss hn he,
    Article169.A77N17.new11 hn he,Article169.A77N17.new12 hn he,
    Article169.A77N17.new22 hn he,Article169.Next75A17.base_id N,R71A08.base_tight hn he,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms tilt_floor

/-- The three counts have disjoint supports. Low and high are disjoint by
construction, and the quartics have a different factor-list length. -/
def marks (N : ℕ) := ((sideRows N).card:ℝ) + removedMarks N
def excessMarks (N : ℕ) := ((B89N15.other N).card:ℝ) - (four N).card

theorem excess_nn (hn : threshold ≤ N) : 0 ≤ excessMarks N :=
  sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card (B89N15.quartic_sub hn)))

theorem distinct (hn : threshold ≤ N) :
    marks N + excessMarks N = ((B89N15.singles N).card:ℝ) := by
  have h := B89N15.idle_split hn
  unfold B89N15.idle at h
  have hc := Nat.cast_add (R:=ℝ) (B89N15.singles N \ sideRows N).card (sideRows N).card
  rw [card_sdiff_add_card_eq_card (B89N15.side_sub hn)] at hc
  unfold marks removedMarks excessMarks
  linarith only [hc,h]

/-- No replacement of countPairs by its numerical lower bound. -/
theorem incidence (hn : threshold ≤ N) (he : Even N) :
    0.089 * marks N + 0.178 * countPairs N + B89N15.retained N +
      0.089 * excessMarks N ≤ 0.23966844404011105 * H N + Panel87.credit N := by
  unfold B89N15.retained marks excessMarks removedMarks Panel87.credit
  linarith only [B89N15.projection hn,B89N15.idle_split hn,C86N08.singles_upper hn he,
    A86N11.incidence hn he,C86N03.cube_upper hn he]

def change (N : ℕ) := B89N04.changeBack N + 0.089 * excessMarks N

theorem change_nn (hn : threshold ≤ N) : 0 ≤ change N :=
  add_nonneg (sum_nonneg fun _ _ => le_max_right _ _)
    (mul_nonneg (by norm_num) (excess_nn hn))

theorem all_marks (hn : threshold ≤ N) (he : Even N) :
    bill N (three N) + bill N (four N) + B89N04.changeBack N ≤
    bill N (A88N10.target N) + 0.089 * marks N + 0.196709055342975811 * H N := by
  have h := small_cuts hn he
  rw [Volume88.split hn] at h
  unfold marks
  linarith only [h,B89N15.shifted_bill hn he]

theorem net_price (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + bill N (peak N) + Tight89.credit N + change N +
      0.178 * countPairs N ≤ 0.833799961383086861 * H N := by
  unfold Close87.net Tight89.credit change
  linarith only [B89N17.separate hn,all_marks hn he,incidence hn he,Tight89.zero hn he]

theorem left_price (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + Tight89.credit N + change N + 0.178 * countPairs N ≤
      0.895801565369486861 * H N := by
  linarith only [net_price hn he,fringe hn he]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Tight89.credit N ≤ 0.776104303759086861 * H N ∧
    Close87.left N + Tight89.credit N ≤ 0.838105907745486861 * H N := by
  have hp : 0 ≤ bill N (peak N) :=
    sum_nonneg fun _ hx => (mem_filter.mp (mem_filter.mp (mem_filter.mp
      (mem_filter.mp hx).1).1).1).2.le
  constructor
  · linarith only [net_price hn he,hp,change_nn hn,C86N08.pairs_lower hn he]
  linarith only [left_price hn he,change_nn hn,C86N08.pairs_lower hn he]

/-- The positive part left after all early-account corrections. -/
def credit (N : ℕ) := returned N + B89N14.rebate N - 0.0019017124413609 * H N

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N := by
  unfold credit returned B89N14.rebate
  linarith only [tilt_floor hn he,A88N14.stage_price hn he,
    A79N13.sideErr_nonneg N,A79N13.anchorErr_nonneg N]

theorem marked_count (hn : threshold ≤ N) (he : Even N) :
    0.13057624082779016659 * H N + credit N + B89N04.changeBack N <
      Bill88.net N (A88N10.target N) + 0.089 * marks N +
        0.178 * countPairs N + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve credit
  linarith only [direct hn he,joint hn he,all_marks hn he]

theorem refund (hn : threshold ≤ N) (he : Even N) :
    Tight89.credit N + unusedError N + credit N + change N <
      0.50651466521232088341 * H N + 0.178 * gap N := by
  unfold credit
  linarith only [left_price hn he,direct hn he]

theorem receipts (hn : threshold ≤ N) (he : Even N) :
    Tight89.receipts N + change N + 0.178 * countPairs N <
      0.586211032109486861 * H N + 0.178 * gap N := by
  unfold Tight89.receipts
  linarith only [left_price hn he,Tight89.lower hn he]

def prefixCredit (N : ℕ) := B89N07.surplus N (Prefix88.active N 350000)

theorem prefix_nn (hn : threshold ≤ N) : 0 ≤ prefixCredit N :=
  (B89N07.rebate_nn N _).trans (B89N07.rebate_le hn _)

theorem cut (hn : threshold ≤ N) (he : Even N) :
    bill N (three N) + prefixCredit N ≤ bill N (survivor N) + 0.077079303891386061 * H N := by
  have hs : Prefix88.cut N 350000 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h : bill N (three N) ≤ bill N (survivor N) + bill N (Prefix88.cut N 350000) :=
    Cut87.cut N _ _ hs
  unfold prefixCredit
  linarith only [h,B89N07.prepaid hn he]

theorem survivor_bound (hn : threshold ≤ N) (he : Even N) :
    0.096318130382213939 * H N + extra N + prefixCredit N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [joint hn he,cut hn he,A88N04.quartic hn he,Tight89.lower hn he]

theorem survivor_pairs (hn : threshold ≤ N) (he : Even N) :
    0.17601449727937991659 * H N + credit N + prefixCredit N <
      Bill88.net N (survivor N) + 0.178 * countPairs N + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve credit
  linarith only [joint hn he,cut hn he,A88N04.quartic hn he,direct hn he]

#print axioms distinct
#print axioms absolute

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.544609122760548634 * H N + (500/89) * (extra N + prefixCredit N + unusedError N +
      A88N02.markedLate N) + B89N13.units N + B89N05.waste N / 2 <
      ((survivor N).card:ℝ) + gap N := by
  have hs : survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset (filter_subset _ _)
  have h := survivor_bound hn he
  unfold Bill88.net at h
  linarith only [h,Reduce88.subset_price hn hs,B89N13.reserve hn he,B89N13.units_lower hn,
    B89N05.credit_floor hn he,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : Bill88.net N (survivor N) ≤ 0.096318130382213939 * H N + extra N + prefixCredit N ∨
      Bill88.net N (survivor N) + 0.178 * countPairs N ≤
        0.17601449727937991659 * H N + credit N + prefixCredit N ∨
      0.50651466521232088341 * H N ≤
        Tight89.credit N + unusedError N + credit N + change N ∨
      0.586211032109486861 * H N ≤ Tight89.receipts N + change N + 0.178 * countPairs N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  rcases h with h|h|h|h
  · linarith only [h,survivor_bound hn he]
  · linarith only [h,survivor_pairs hn he]
  · linarith only [h,refund hn he]
  linarith only [h,receipts hn he]

#print axioms density
#print axioms point

/-- Same receipts as R89. The exact price is retained in receipts above. -/
theorem same_receipts (hn : threshold ≤ N) (he : Even N) :
    Tight89.receipts N < 0.528515374485486861 * H N + 0.178 * gap N := by
  unfold Tight89.receipts
  linarith only [(absolute hn he).2,Tight89.lower hn he]

theorem test (hn : threshold ≤ N) (he : Even N)
    (h : Bill88.net N (survivor N) ≤ 0.096318130382213939 * H N + extra N ∨
      Bill88.net N (survivor N) + 0.178 * countPairs N ≤ 0.17601449727937991659 * H N ∨
      0.528515374485486861 * H N ≤ Tight89.receipts N ∨
      Bill88.net N (A88N10.target N) + 0.089 * marks N + 0.178 * countPairs N ≤
        0.13057624082779016659 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < gap N from sub_pos.mp this
  rcases h with h|h|h|h
  · linarith only [h,survivor_bound hn he,prefix_nn hn]
  · linarith only [h,survivor_pairs hn he,prefix_nn hn,credit_nn hn he]
  · linarith only [h,same_receipts hn he]
  have hb : 0 ≤ B89N04.changeBack N := sum_nonneg fun _ _ => le_max_right _ _
  linarith only [h,marked_count hn he,hb,credit_nn hn he]

#print axioms test
end Article169.A90N14
