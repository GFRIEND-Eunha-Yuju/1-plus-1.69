import Close84

/-! Keep the actual cost of the two strips until after the choice of endpoint.
The pair and short estimates share one surplus. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.A85N13
open Real Finset Charge55 Window78
open A79N08 (choice returned shortChoice early earlyPrice err err_nn)
open A79N16 (orient fee_nn)
open A81N16 (kept improvement)
open private Article169.A80N16.floor from A80N16
open private Article169.A81N16.paid Article169.A81N16.booked Article169.A81N16.buffer Article169.A81N16.pair_price Article169.A81N16.strip_data from A81N16
open private Article169.A77N16.shared Article169.A77N16.loss Article169.A77N16.exact0 Article169.A77N16.shared_nn from A77N16
open private Article169.A80N14.settle from A80N14
open private Article169.A79N08.early_price from A79N08

variable {N : ℕ}

def raw (N : ℕ) := orient N + Article169.A81N16.booked N - Article169.A81N16.paid N

def surplus (N : ℕ) :=
  Pair77.rest N + 0.54293047765611 * H N + Article169.A81N16.paid N -
    (Short76.cost N + A78N03.credit N 0.222 + choice N +
      A80N14.leftTotal N + A80N14.cornerGain N)

theorem surplus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ surplus N :=
  sub_nonneg.mpr (Article169.A81N16.pair_price hn he)

theorem surplus_short (hn : threshold ≤ N) :
    surplus N = Strip77.rest N + 0.62751676772611 * H N + Article169.A81N16.paid N -
      (Short76.cost N + A78N03.credit N 0.22808 + shortChoice N +
        A80N14.leftTotal N + A80N14.cornerGain N) := by
  have h := A79N08.net_split N (by norm_num : (0.216:ℝ) ≤ 0.222)
    (by norm_num : (0.222:ℝ) ≤ 0.22808)
  rw [A79N08.net_pair hn,A79N08.net_short hn] at h
  unfold surplus shortChoice A79N08.increment
  linarith only [h]

def free3 (N : ℕ) := 1.00000000000001 * A79N16.fee N 3 -
  (Article169.A77N16.shared N + Article169.A77N16.loss N (Triple67.window N))

theorem free3_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ free3 N :=
  sub_nonneg.mpr (A79N16.lower_error hn he)

def core (N : ℕ) := A80N16.pairBill N + 0.00000000000001 * R70A12.markedErr N - improvement N

/-- The signed charge against the unchanged Close83 limit. -/
def charge (N : ℕ) := core N - 0.00006919178258 * H N - kept N -
  (raw N + choice N - Window79.pairGain N) - surplus N - 2 * free3 N

theorem pair (hn : threshold ≤ N) (he : Even N) :
    Close83.pairLimit N + (3439258:ℝ)/10^12 * H N - cost N - charge N < (D b170 N:ℝ) := by
  have h := A81N16.before hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Close83.pairLimit Select83.refunds cost credit shortCredit A78N16.saved
    charge core raw A80N16.pairBill kept surplus free3
  linarith only [B81N20.balance hn he,A79N04.book hn,Balance78.separate hn,h,
    B81N19.off_diagonal hn he,hp,hh]

def shortCharge (N : ℕ) := A80N16.shortBill N - improvement N - raw N - shortChoice N -
  kept N - surplus N - 3 * free3 N - Article169.A77N16.shared N

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00243795465938234 * H N + 0.63745000412080076 * (H N / log N) -
      shortNet N - shortCharge N < ((Band59.short N).card:ℝ) := by
  have h := A81N16.before hn he
  unfold Article169.A80N16.floor at h
  have hh := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  unfold shortCharge
  rw [surplus_short hn]
  unfold shortNet shortCredit A78N16.saved raw A80N16.shortBill kept free3
  linarith only [h,Article169.A77N16.exact0 hn he,hh]

theorem difference (hn : threshold ≤ N) :
    cost N - credit N - Window79.pairGain N + charge N =
      shortNet N + shortCharge N + A79N08.higher N + 0.08451709828742 * H N +
      1.00000000000001 * (totalErr N + A79N16.fee N 1 + A79N16.fee N 2) -
      R70A12.markedErr N + free3 N + Article169.A77N16.shared N := by
  have h := A79N08.common_identity hn
  unfold A79N08.commonNet at h
  unfold charge core shortCharge A80N16.pairBill A80N16.shortBill
  linarith only [h]

#print axioms pair
#print axioms short
#print axioms difference

/-! Quantitative comparison with the two old endpoints.  The fixed
calculation uses disjointness of the half-pair and the three strips.
In the moving calculation, the orientation outside the strips and the
part of fee 2 outside the orientation can be saved separately. -/

def fixedSave (N : ℕ) := 0.06177 * orient N + 0.12458 * early N +
  0.53258 * err N 0.216 0.22975 + 0.5 * err N 0.22975 0.2945 +
  0.5 * (1.00000000000001 * A79N16.fee N 2 -
    (A78N15.pairBudget N + B76N08.error N + err N 0.216 0.22975 + err N 0.22975 0.2945))

def moveSave (N : ℕ) := 0.00150294 * A79N16.fee N 2 + 0.14641 * B76N08.error N +
  0.62864 * (1.00000000000001 * A79N16.fee N 2 - orient N) +
  0.766 * (orient N - (early N + (B76N08.error N + err N 0.216 0.22975))) +
  0.00000099999 * totalErr N

private theorem bnn (N : ℕ) : 0 ≤ B76N08.error N :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem fixed_save (hn : threshold ≤ N) (he : Even N) :
    0.06177 * orient N ≤ fixedSave N := by
  unfold fixedSave
  linarith only [A80N14.disjoint_price hn he,A79N08.early_nn N,err_nn N 0.216 0.22975,
    err_nn N 0.22975 0.2945]

theorem move_save (hn : threshold ≤ N) (he : Even N) :
    0.00150294 * A79N16.fee N 2 + 0.00000099999 * totalErr N ≤ moveSave N := by
  unfold moveSave
  linarith only [bnn N,Article169.A81N16.strip_data hn,A80N16.orient_le hn he]

def fixed (N : ℕ) := 0.277 * orient N + 0.5 * A78N15.pairBudget N
def moving (N : ℕ) :=
  0.00006804140458 * H N + orient N + returned N + choice N - 1.812721 * totalErr N
def left (N : ℕ) := (0.500000000000005 - (41/1698)*1.00000000000001) *
  A79N16.fee N 2 - 0.00054417634920 * H N
def right (N : ℕ) :=
  0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N

theorem fixed_price (hn : threshold ≤ N) :
    fixed N + choice N + fixedSave N ≤
      raw N + choice N + left N + 0.00054417634920 * H N := by
  unfold fixed fixedSave raw left Article169.A81N16.paid Article169.A81N16.booked Article169.A81N16.buffer
  linarith only [Article169.A81N16.strip_data hn,Article169.A79N08.early_price N,
    A79N08.early_nn N,bnn N,err_nn N 0.216 0.22975]

theorem moving_price (hn : threshold ≤ N) (he : Even N) :
    moving N + moveSave N ≤ raw N + choice N + right N + 0.00054417634920 * H N := by
  unfold moving moveSave raw right Article169.A81N16.paid Article169.A81N16.booked
    Article169.A81N16.buffer returned
  linarith only [Article169.A79N08.early_price N,bnn N,A80N16.orient_le hn he,
    fee_nn N 2,Band55.total_nonneg N]

/-- This gain keeps the endpoint choice even on the fixed branch.
Each branch returns its own unneeded error allowance as well. -/
def pairGain (N : ℕ) :=
  max (fixed N + choice N + fixedSave N) (moving N + moveSave N)
def shortGain (N : ℕ) :=
  max (fixed N + 0.723 * A79N16.fee N 2 + shortChoice N + fixedSave N)
    (moving N + 0.00003149056177 * H N - choice N + shortChoice N + moveSave N)

theorem pair_gain (N : ℕ) :
    Window79.pairGain N + min (choice N + fixedSave N) (moveSave N) ≤ pairGain N := by
  change max (fixed N) (moving N) + _ ≤ _
  rw [max_add]
  exact max_le_max (by rw [add_assoc]; exact add_le_add_right (min_le_left _ _) _)
    (add_le_add_right (min_le_right _ _) _)

theorem short_gain (N : ℕ) :
    Window79.shortGain N + min (shortChoice N + fixedSave N) (moveSave N) ≤ shortGain N := by
  unfold Window79.shortGain shortGain
  rw [max_add]
  apply max_le_max
  · unfold fixed
    linarith only [min_le_left (shortChoice N + fixedSave N) (moveSave N)]
  · unfold moving
    linarith only [min_le_right (shortChoice N + fixedSave N) (moveSave N)]

theorem tilted (hn : threshold ≤ N) (he : Even N) :
    charge N + surplus N + 2 * free3 N + (pairGain N - Window79.pairGain N) ≤
      A81N16.pairErr N + 0.00047498456662 * H N - kept N := by
  change _ ≤ core N + max (left N) (right N) + _ - _
  have h : pairGain N ≤ raw N + choice N + max (left N) (right N) + 0.00054417634920 * H N :=
    max_le (by linarith only [fixed_price hn,le_max_left (left N) (right N)])
      (by linarith only [moving_price hn he,le_max_right (left N) (right N)])
  unfold charge
  linarith only [h]

def excludeSave (N : ℕ) := 0.000001150378 * H N + improvement N + 0.284 * orient N +
  (249/1698) * (1.00000000000001 * A79N16.fee N 2 - orient N + B76N08.error N)

theorem excluded (N : ℕ) :
    charge N + surplus N + 2 * free3 N + excludeSave N ≤
      4.00000000000005 * totalErr N - A80N14.bonus N := by
  unfold charge core raw A80N16.pairBill kept excludeSave A80N14.bonus A80N14.simultaneous
    A80N14.paid Article169.A81N16.booked Article169.A81N16.buffer Article169.A81N16.paid
  linarith only [Article169.A80N14.settle N]

theorem comparison (hn : threshold ≤ N) (he : Even N) :
    charge N + surplus N + 2 * free3 N +
      min (excludeSave N) (pairGain N - Window79.pairGain N) ≤ Select83.charge N := by
  unfold Select83.charge
  rw [add_min]
  exact min_le_min (excluded N) (tilted hn he)

#print axioms comparison

section Price

open Sift GoldbachBelowTwo.Sieve
open A79N08 (weight bill slice sides box ceilingAt Valid increment extra)
open A78N08 (Mesh anchor kernel denom nume)
open A78N03 (gap)
open A77N08 (jointFee)
open private Article169.A79N08.subset Article169.A79N08.price_formula
  Article169.A79N08.qpos Article169.A79N08.rectangle Article169.A79N08.tile
  Article169.A79N08.raised from A79N08
open private Article169.BN15.local_pos from Route58.N15
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.A81N16.reduce from A81N16
variable {a b t : ℝ}

/-- Only a positive excess over the analytic envelope costs anything.
The cap matters on the unused suffix beyond .22821. -/
def spill (N : ℕ) (a b : ℝ) := ∑ z ∈ slice N a b,
  min (weight N z) 0.766 * max 0 (Anchor57.actual N z + gap N z - ceilingAt N z)

theorem spill_le (hn : threshold ≤ N) (he : Even N) (h : Valid a b) :
    spill N a b ≤ min (jointFee b) 0.766 * err N a b := by
  unfold spill err
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  have hz' := Article169.A79N08.subset hn h hz
  obtain ⟨hr,hq⟩ := mem_product.mp hz'
  obtain ⟨hq',ha,hb⟩ := mem_filter.mp hq
  have e := Article169.A79N08.raised hn he hr hq' (h.1.trans ha) (hb.trans_le h.2.2)
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2 (Article169.A79N08.qpos hn hq)
  have hw := (Article169.A79N08.price_formula h hz').2
  exact mul_le_mul (min_le_min hw.2 le_rfl)
    (max_le (abs_nonneg _) (sub_le_iff_le_add'.mpr e)) (le_max_left _ _)
    (le_min (hw.1.trans hw.2) (by norm_num))

theorem spill_extra (hn : threshold ≤ N) (h : Valid t 0.22975) :
    extra N t ≤ spill N t 0.22975 := by
  refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (sub_le_sub (le_add_of_nonneg_right (show 0 ≤ gap N z from le_max_left _ _)) le_rfl))
    (le_min (Article169.A79N08.price_formula h (Article169.A79N08.subset hn h hz)).2.1
      (by norm_num))

/-- Use the original mesh integrals for the ceiling and the observed
positive part for the rest. No uniform replacement of the weight. -/
private theorem clipped_of_rect (hn : threshold ≤ N) (h : Valid a b) (hu' : b ≤ 0.22821) {s m : Mesh}
    (rect : (∑ z ∈ box N a b, Article169.A79N08.tile N z) ≤ m.sumQ (fun x ↦ s.sumQ (kernel x)))
    {v : ℚ} (hv : Mesh.integral m s ≤ v) {c : ℝ}
    (hc : 12.900735856423 * (v:ℝ) ≤ 12.902353 * c) :
    bill N a b ≤ c * H N + spill N a b := by
  have hpos := (P13.hpos (above hn)).le
  have hp : 0 ≤ 12.900735856423 * H N := mul_nonneg (by norm_num) hpos
  have sub := Article169.A79N08.subset hn h
  have eq : ∀ z ∈ box N a b, weight N z * ceilingAt N z =
      12.900735856423 * H N * Article169.A79N08.tile N z := by
    intro z hz
    rw [(Article169.A79N08.price_formula h hz).1]
    unfold ceilingAt Article169.A79N08.tile kernel denom nume
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hm : (∑ z ∈ slice N a b, weight N z * ceilingAt N z) ≤ c * H N := by
    refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans ?_
    · intro z hz _
      obtain ⟨hr,hq⟩ := mem_product.mp hz
      have hb := (mem_filter.mp hq).2.2.trans_le h.2.2
      exact mul_nonneg (Article169.A79N08.price_formula h hz).2.1 (mul_nonneg
        (mul_nonneg (mul_nonneg hp (div_nonneg (by norm_num)
          (by linarith only [(BM19.band_size hr).2,hb]))) (Article169.BN15.local_pos hn hr))
            (Article169.A79N08.qpos hn hq))
    rw [sum_congr rfl eq,← mul_sum]
    refine (mul_le_mul_of_nonneg_left rect hp).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [Mesh.checkIntegral hv,hc]) hpos
  refine le_trans ?_ (add_le_add hm (le_refl (spill N a b)))
  unfold spill bill
  rw [← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  have hw := (Article169.A79N08.price_formula h (sub hz)).2
  have hcap : jointFee b ≤ 0.766 := by
    rw [jointFee,div_le_iff₀ (by norm_num)]
    linarith only [hu']
  rw [min_eq_left (hw.2.trans hcap),← mul_add]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp (le_max_right _ _)) hw.1

private theorem clipped (hn : threshold ≤ N) (h : Valid a b) (hu' : b ≤ 0.22821) {s : Mesh}
    (hs : s.Bounds N (sides N a b)) (hl : 0.1953125 ≤ s.X 0) (hu : s.X s.n ≤ 0.22975)
    {v : ℚ} (hv : Mesh.integral anchor s ≤ v) {c : ℝ}
    (hc : 12.900735856423 * (v:ℝ) ≤ 12.902353 * c) :
    bill N a b ≤ c * H N + spill N a b := by
  exact clipped_of_rect hn h hu' (Article169.A79N08.rectangle hn h hs hl hu) hv hc

open private Article169.A80N08.Valid Article169.A80N08.rectangle Article169.A80N08.anchor from A80N08
attribute [local irreducible] Mertens52.eps
open private Article169.A78N08.side222 Article169.A78N08.side222_bounds Article169.A78N08.side222_rate
  Article169.A78N08.side22808 Article169.A78N08.side22808_bounds Article169.A78N08.side22808_rate
  Article169.A78N08.side223612 Article169.A78N08.side223612_bounds Article169.A78N08.side223612_rate
  Article169.A78N08.side2235 Article169.A78N08.side2235_bounds Article169.A78N08.side2235_rate from A78N08
open private Article169.A79N08.side225 Article169.A79N08.side225_bounds Article169.A79N08.side225_rate
  Article169.A79N08.side22821 Article169.A79N08.side22821_bounds Article169.A79N08.side22821_rate from A79N08
open private Article169.A80N08.fine Article169.A80N08.fine_bounds Article169.A80N08.fine_rate from A80N08

private theorem price222 (hn : threshold ≤ N) :
    bill N 0.216 0.222 ≤ 0.080518404592 * H N + spill N 0.216 0.222 := by
  exact clipped hn (by norm_num [Valid]) (by norm_num) (Article169.A78N08.side222_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side222]) (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side222])
    Article169.A78N08.side222_rate (by norm_num)

private theorem price2235 (hn : threshold ≤ N) :
    bill N 0.216 0.2235 ≤ 0.101099362011 * H N + spill N 0.216 0.2235 := by
  exact clipped hn (by norm_num [Valid]) (by norm_num) (Article169.A78N08.side2235_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side2235]) (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side2235])
    Article169.A78N08.side2235_rate (by norm_num)

private theorem price223612 (hn : threshold ≤ N) :
    bill N 0.216 0.223612 ≤ 0.102643507648 * H N + spill N 0.216 0.223612 := by
  exact clipped hn (by norm_num [Valid]) (by norm_num) (Article169.A78N08.side223612_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side223612]) (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side223612])
    Article169.A78N08.side223612_rate (by norm_num)

private theorem price225 (hn : threshold ≤ N) :
    bill N 0.216 0.225 ≤ 0.121866345261 * H N + spill N 0.216 0.225 := by
  exact clipped hn (by norm_num [Valid]) (by norm_num) (Article169.A79N08.side225_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,Article169.A79N08.side225]) (by norm_num [Mesh.X,Mesh.knot,Article169.A79N08.side225])
    Article169.A79N08.side225_rate (by norm_num)

private theorem price22808 (hn : threshold ≤ N) :
    bill N 0.216 0.22808 ≤ 0.165104694662 * H N + spill N 0.216 0.22808 := by
  exact clipped hn (by norm_num [Valid]) (by norm_num) (Article169.A78N08.side22808_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side22808]) (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side22808])
    Article169.A78N08.side22808_rate (by norm_num)

private theorem price22821 (hn : threshold ≤ N) :
    bill N 0.216 0.22821 ≤ 0.166947103701 * H N + spill N 0.216 0.22821 := by
  exact clipped hn (by norm_num [Valid]) (by norm_num) (Article169.A79N08.side22821_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,Article169.A79N08.side22821]) (by norm_num [Mesh.X,Mesh.knot,Article169.A79N08.side22821])
    Article169.A79N08.side22821_rate (by norm_num)

private theorem pricefine (hn : threshold ≤ N) :
    bill N 0.1953125 0.216 ≤ 0.257383835840 * H N + spill N 0.1953125 0.216 := by
  exact clipped_of_rect hn (by norm_num [Valid]) (by norm_num)
    (m := Article169.A80N08.anchor) (s := Article169.A80N08.fine)
    (Article169.A80N08.rectangle hn
      (by norm_num [Article169.A80N08.Valid] : Article169.A80N08.Valid 0.1953125 0.216)
      (Article169.A80N08.fine_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,Article169.A80N08.fine]) (by norm_num [Mesh.X,Mesh.knot,Article169.A80N08.fine]))
    Article169.A80N08.fine_rate (by norm_num)

private theorem cut (hn : threshold ≤ N) {c : ℝ} (hl : 0.222 ≤ t) (hu : t ≤ 0.22821)
    (hp : bill N 0.216 t ≤ c * H N + spill N 0.216 t) :
    increment N t c + extra N t ≤
      0.080518404592 * H N + spill N 0.216 0.22975 - bill N 0.216 0.222 := by
  have ha : 0.216 ≤ t := le_trans (by norm_num) hl
  have hb : bill N 0.216 t = bill N 0.216 0.222 + bill N 0.222 t :=
    A79N08.split_sum (by norm_num : (0.216:ℝ) ≤ 0.222) hl N _
  have hs : spill N 0.216 0.22975 = spill N 0.216 t + spill N t 0.22975 :=
    A79N08.split_sum ha (by linarith only [hu]) N _
  have h := spill_extra hn (show Valid t 0.22975 from
    ⟨le_trans (by norm_num) ha, hu.trans (by norm_num), le_rfl⟩)
  unfold increment
  linarith only [hb,hs,hp,h]

theorem cuts (hn : threshold ≤ N) :
    bill N 0.216 0.222 + choice N ≤
      0.080518404592 * H N + spill N 0.216 0.22975 := by
  rw [add_comm,← le_sub_iff_add_le]
  unfold choice
  refine max_le ?_ (max_le (cut hn (by norm_num) (by norm_num) (price2235 hn))
    (max_le (cut hn (by norm_num) (by norm_num) (price223612 hn))
      (max_le (cut hn (by norm_num) (by norm_num) (price225 hn))
        (max_le (cut hn (by norm_num) (by norm_num) (price22808 hn))
          (cut hn (by norm_num) (by norm_num) (price22821 hn))))))
  have h := cut hn (le_refl 0.222) (by norm_num) (price222 hn)
  have hz : slice N 0.222 0.222 = ∅ := by
    ext z
    simp only [A79N08.slice,mem_filter,notMem_empty,iff_false]
    exact fun hh => hh.2.2.not_ge hh.2.1
  have hi : increment N 0.222 0.080518404592 = 0 := by simp [increment,bill,hz]
  rwa [hi,zero_add] at h

open A78N03 (refund)
open A80N14 (leftTotal cornerGain left_actual)
open Next75A18 (tailFrom)
open private Article169.A81N16.inner_price from A81N16

private theorem common (hn : threshold ≤ N) :
    B76N08.amount N false + B76N08.amount N true + refund N (B76N08.strip N) ≤
      0.257383835840 * H N + spill N 0.1953125 0.216 := by
  have h := pricefine hn
  refine le_trans (le_of_eq ?_) h
  change B76N08.amount N false + B76N08.amount N true + refund N (slice N 0.1953125 0.216) =
    bill N 0.1953125 0.216
  unfold B76N08.amount B76N08.strip refund A79N08.bill A79N08.slice
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun z _ ↦ by norm_num [A79N08.weight,B76N08.charge]; ring

private theorem through216 (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + tailFrom N 0.1345 + leftTotal N + A76N11.missed N true +
      B76N03.missed N + B76N08.missed N + refund N (B76N08.strip N) +
        max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
    B76N08.outside N + 0.45125986229411 * H N +
      earlyPrice N + spill N 0.1953125 0.216 + tailFrom N 0.216 := by
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have benefit : max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
      0.370396 * B76N03.bandError N + 0.000000000000001 * H N := by
    refine max_le (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) ?_
    linarith only [A77N03.Left.base_price hn he,hb,P13.hpos (above hn)]
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,B76N03.split]
  unfold earlyPrice leftTotal
  linarith only [benefit,left_actual hn he,common hn,hb,P13.hpos (above hn),
    B76N08.split_bill hn,B76N08.split_tail N,A80N14.Head.price hn he]

open Middle76 (charge region)
private theorem reduce (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + leftTotal N + cornerGain N + refund N (B76N08.strip N) +
      max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
       Middle76.charge N + 0.46241207306411 * H N + (59/1698) * Anchor57.loss N 1 + (149/1698) * Anchor57.loss N 2 +
       earlyPrice N + spill N 0.1953125 0.216 := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hx : Next75A18.tailFrom N 0.216 ≤
      (∑ x ∈ region N, Panel74.residue N x * BP03.orderedActual N x) +
        Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom region
    rw [← sum_filter_add_sum_filter_not _ (fun x => R70A01.level N x < 0.55249),
      filter_filter]
    refine add_le_add le_rfl ?_
    unfold Side75A05.highTail
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hd]⟩,hb⟩
  unfold Short76.cost Count75.cost Reduction74.cost Middle76.charge
  unfold cornerGain A78N05.corner
  linarith only [h,hx,Article169.A81N16.inner_price hn he,through216 hn he]

/-- The unused part of the two old discrepancy charges. -/
def stripSave (N : ℕ) :=
  (409/566 * B76N08.error N - spill N 0.1953125 0.216) +
  (0.766 * err N 0.216 0.22975 - spill N 0.216 0.22975)

theorem stripSave_le (hn : threshold ≤ N) (he : Even N) : stripSave N ≤ surplus N := by
  have h := A79N08.net_pair hn
  unfold A79N08.net at h
  unfold stripSave surplus Article169.A81N16.paid
  linarith only [h,cuts hn,reduce hn he]

#print axioms stripSave_le

private theorem split_spill {c : ℝ} (N : ℕ) (ha : a ≤ b) (hb : b ≤ c) :
    spill N a c = spill N a b + spill N b c := A79N08.split_sum ha hb N _

private theorem split_err {c : ℝ} (N : ℕ) (ha : a ≤ b) (hb : b ≤ c) :
    err N a c = err N a b + err N b c := A79N08.split_sum ha hb N _

def saving (N : ℕ) :=
  0.038869 * err N 0.1953125 0.205 + 0.021201 * err N 0.205 0.21 +
  0.022183 * err N 0.216 0.222 + 0.011583 * err N 0.222 0.225 +
  0.00024 * err N 0.225 0.22821

theorem saving_nn (N : ℕ) : 0 ≤ saving N := by
  unfold saving
  linarith only [err_nn N 0.1953125 0.205,err_nn N 0.205 0.21,err_nn N 0.216 0.222,
    err_nn N 0.222 0.225,err_nn N 0.225 0.22821]

theorem strip_saving (hn : threshold ≤ N) (he : Even N) : saving N ≤ stripSave N := by
  have h (a b c : ℝ) (hv : Valid a b) (hc : min (jointFee b) 0.766 ≤ c) :
      spill N a b ≤ c * err N a b :=
    (spill_le hn he hv).trans (mul_le_mul_of_nonneg_right hc (err_nn N a b))
  unfold stripSave saving
  change _ ≤ (409/566 * err N 0.1953125 0.216 - _) + _
  rw [split_err (b := 0.205) (a := 0.1953125) (c := 0.216) N (by norm_num) (by norm_num),
      split_spill (b := 0.205) (a := 0.1953125) (c := 0.216) N (by norm_num) (by norm_num)]
  rw [split_err (b := 0.21) (a := 0.205) (c := 0.216) N (by norm_num) (by norm_num),
      split_spill (b := 0.21) (a := 0.205) (c := 0.216) N (by norm_num) (by norm_num)]
  rw [split_err (b := 0.222) (a := 0.216) (c := 0.22975) N (by norm_num) (by norm_num),
      split_spill (b := 0.222) (a := 0.216) (c := 0.22975) N (by norm_num) (by norm_num)]
  rw [split_err (b := 0.225) (a := 0.222) (c := 0.22975) N (by norm_num) (by norm_num),
      split_spill (b := 0.225) (a := 0.222) (c := 0.22975) N (by norm_num) (by norm_num)]
  rw [split_err (b := 0.22821) (a := 0.225) (c := 0.22975) N (by norm_num) (by norm_num),
      split_spill (b := 0.22821) (a := 0.225) (c := 0.22975) N (by norm_num) (by norm_num)]
  linarith only [
    h 0.1953125 0.205 (409/566 - 0.038869) (by norm_num [Valid]) (by norm_num [jointFee,min_def]),
    h 0.205 0.21 (409/566 - 0.021201) (by norm_num [Valid]) (by norm_num [jointFee,min_def]),
    h 0.21 0.216 (409/566) (by norm_num [Valid]) (by norm_num [jointFee,min_def]),
    h 0.216 0.222 (0.766-0.022183) (by norm_num [Valid]) (by norm_num [jointFee,min_def]),
    h 0.222 0.225 (0.766-0.011583) (by norm_num [Valid]) (by norm_num [jointFee,min_def]),
    h 0.225 0.22821 (0.766-0.00024) (by norm_num [Valid]) (by norm_num [jointFee,min_def]),
    h 0.22821 0.22975 (0.766) (by norm_num [Valid]) (by norm_num [jointFee,min_def])]

end Price

/-- The two alternative proofs of the old bound each allow this much
to be removed.  The pair and short proofs use the same strip refund. -/
def deduction (N : ℕ) := stripSave N + 2 * free3 N +
  min (excludeSave N) (pairGain N - Window79.pairGain N)

theorem deduction_lower (hn : threshold ≤ N) (he : Even N) :
    saving N + 2 * free3 N +
      min (0.000001150378 * H N + 0.284 * orient N)
        (min (choice N + 0.06177 * orient N)
          (0.00150294 * A79N16.fee N 2 + 0.00000099999 * totalErr N)) ≤ deduction N := by
  have hi : 0 ≤ improvement N := (le_max_left _ _).trans (le_max_left _ _)
  refine add_le_add (add_le_add (strip_saving hn he) le_rfl) (min_le_min ?_ ?_)
  · unfold excludeSave
    linarith only [hi,A80N16.orient_le hn he,bnn N]
  have hm := min_le_min (add_le_add (le_refl (choice N)) (fixed_save hn he)) (move_save hn he)
  linarith only [hm,pair_gain N]

theorem deduction_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ deduction N := by
  have hp := (P13.hpos (above hn)).le
  have hq := A79N16.orient_nn N
  have hf := fee_nn N 2
  have ht := Band55.total_nonneg N
  have hc := A79N08.choice_nonneg N
  have hu := free3_nn hn he
  have hs := saving_nn N
  refine le_trans ?_ (deduction_lower hn he)
  exact add_nonneg (by positivity) (le_min (by positivity) (le_min (by positivity) (by positivity)))

theorem charge_le (hn : threshold ≤ N) (he : Even N) :
    charge N + deduction N ≤ Select83.charge N := by
  unfold deduction
  linarith only [stripSave_le hn he,comparison hn he]

/-- Same cost, charge and limit as the R83 pair test. -/
theorem pair_limit (hn : threshold ≤ N) (he : Even N) :
    Close83.pairLimit N + deduction N <
      cost N + Select83.charge N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [pair hn he,charge_le hn he]

theorem short_limit (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      A81N16.shortErr N - shortNet N + shortGain N + kept N + stripSave N +
        3 * free3 N + Article169.A77N16.shared N < ((Band59.short N).card:ℝ) := by
  let L := (1.223000000000005 - (41/1698)*1.00000000000001) *
    A79N16.fee N 2 - 0.00057566691097 * H N
  have h : shortGain N ≤ raw N + shortChoice N + max L (right N) + 0.00057566691097 * H N := by
    have hl := le_max_left L (right N)
    have hr := le_max_right L (right N)
    have hp := fixed_price hn
    unfold left at hp
    refine max_le ?_ ?_
    · unfold L at hl ⊢
      linarith only [hl,hp]
    linarith only [hr,moving_price hn he]
  have hc := short hn he
  unfold shortCharge at hc
  change _ - (A80N16.shortBill N - improvement N + max L (right N)) - _ + _ + _ + _ + _ + _ < _
  linarith only [hc,h,stripSave_le hn he]

/-- A bound with the *full* choice credit, even when the left price
wins. The moving branch pays less for each unit of total error. -/
def cash (N : ℕ) := kept N + A80N14.unused N + improvement N + 0.5 * A79N16.fee N 2 +
  stripSave N + 2 * free3 N

def due (N : ℕ) := min
  (4.00000000000005 * totalErr N - 0.00006919178258 * H N -
    (fixed N + choice N + fixedSave N))
  (2.996427 * totalErr N - 0.000001150378 * H N - (moving N + moveSave N))

theorem net_charge (hn : threshold ≤ N) (he : Even N) :
    charge N + cash N - Window79.pairGain N ≤ due N := by
  have h := fixed_price hn
  have m := moving_price hn he
  unfold left at h
  unfold right at m
  have hi := A79N16.split_marked N
  have hm := R70A12.marked_le N
  have hu := stripSave_le hn he
  unfold charge cash core A80N16.pairBill A79N16.debit A80N14.unused due
  apply le_min
  · linarith only [h,hu,hi,hm,fee_nn N 1,fee_nn N 2,fee_nn N 3,fee_nn N 4,Band55.total_nonneg N]
  linarith only [m,hu,hi,hm,fee_nn N 1,fee_nn N 2,fee_nn N 3,fee_nn N 4,Band55.total_nonneg N]

#print axioms pair_limit
#print axioms short_limit
#print axioms deduction_nn

theorem paid (hn : threshold ≤ N) (he : Even N) :
    Close83.pairLimit N - Window79.pairGain N + cash N - due N <
      cost N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [pair hn he,net_charge hn he]

/-- Keep all refunds other than the two terms spent below.
The off-diagonal correction is carried with its original sign. -/
def reserve (N : ℕ) :=
  Select83.refunds N - Window79.pairGain N - B81N20.delta N

theorem reserve_le (N : ℕ) :
    credit N + A80N13.uplift N + B81N19.combined N + A80N04.extra N +
      A81N13.extra N + (500/89) * (A81N04.earlyRebate N + A81N04.rebate N) ≤ reserve N := by
  unfold reserve Select83.refunds B81N20.recovered
  linarith only [le_max_right
    (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
    (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N)]

def receipts (N : ℕ) :=
  reserve N + cash N + fixed N + choice N + fixedSave N

theorem settle_fixed (hn : threshold ≤ N) (he : Even N) :
    0.2027097481323865 * H N + 6.19297359664542 * (H N / Real.log N) +
      receipts N - 4.00000000000005 * totalErr N <
      cost N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := paid hn he
  have hd : due N ≤ 4.00000000000005 * totalErr N - 0.00006919178258 * H N -
      (fixed N + choice N + fixedSave N) := min_le_left _ _
  have hp := P13.hpos (above hn)
  unfold Close83.pairLimit at h
  unfold receipts reserve B81N20.delta
  linarith only [h,hd,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem plain (hn : threshold ≤ N) (he : Even N)
    (hc : ¬ ∃ p z, Page81.Candidate N p z) :
    0.2019657481323864 * H N + 6.19297359664542 * (H N / Real.log N) + receipts N <
      cost N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [settle_fixed hn he,Floor82.plain_error hn he (.inl ⟨hc,rfl⟩),P13.hpos (above hn)]

theorem alternative (hn : threshold ≤ N) (he : Even N) :
    (∃! t : A80N05.Pair × ℂ, Range83.Window N t.1 t.2) ∨
    0.2015697481323864 * H N + 6.19297359664542 * (H N / Real.log N) + receipts N <
      cost N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  rcases Range83.unique hn he with herr|hs
  · exact Or.inr (by linarith only [settle_fixed hn he,herr,P13.hpos (above hn)])
  exact Or.inl hs

#print axioms net_charge
#print axioms paid
#print axioms plain
#print axioms alternative
#print axioms reserve_le
#print axioms deduction_lower
#print axioms short_gain
#print axioms settle_fixed
#print axioms strip_saving

end Article169.A85N13
