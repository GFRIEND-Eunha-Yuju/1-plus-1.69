import Close80

/-! A stronger fourth moment tilt for both windows.  On six anchors and
four side primes the product constraint improves the reciprocal sum.
We use the left strip at its actual R80 price and book its credit once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.A81N16
open Finset Sift Charge55 GoldbachBelowTwo.Sieve
open A79N16 (fee_nn orient orient_nn)
open A80N14.Exclusion (released)
open private Article169.A80N14.Exclusion.narrow Article169.A80N14.Exclusion.aggregate from A80N14
open private Article169.B76N16.sizes from B76N16
variable {N : ℕ}

section Tilt
open Anchor57 Base59 Duo55 R70A15
open Base60 (b off)
open BQ16 (countAt)
open B76N16 (demand)
open A78N16 (refund rebate)
open A77N16 (mixed incidence incidence_eq gap gap_bounds)
open Side75A15 (collisions)
open private Article169.A78N16.cover from A78N16
open private Article169.B76N16.sides Article169.B76N16.Y Article169.B76N16.d5
  Article169.B76N16.js Article169.B76N16.limits Article169.B76N16.paid
  Article169.B76N16.panel Article169.B76N16.actual Article169.B76N16.bounds
  Article169.B76N16.mass Article169.B76N16.revenue from B76N16
open private Article169.A76N16.pair11 Article169.A76N16.kept11
  Article169.A76N16.choose_cap from A76N16
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
open private Article169.Incidence75.cap Article169.Incidence75.kept
  Article169.Incidence75.bound Article169.Incidence75.separate Article169.Incidence75.item
  Article169.Incidence75.price from Incidence75
open private Article169.R70A15.budget from R70A15
open private Article169.A77N16.margin Article169.A77N16.bonus_cap Article169.A77N16.w_max from A77N16
variable {p : ℕ}
local notation "sideSet" => Article169.B76N16.sides

/-- The two price schedules meet in the six-anchor row.
At rank five and four sides the increment is exactly zero in both. -/
def fourthCut (t : Bool) : ℝ := if t then 0.52648 else 0.5148
def thirdCut (t : Bool) : ℝ := if t then 0.14622 else 0.1287
def sideCut (t : Bool) : ℝ := if t then 0.029255 else 0.032175

def adjusted (t : Bool) (k j v w u z : ℕ) : ℝ :=
  demand k j v w u z + fourthCut t*(k.choose 4:ℝ) - thirdCut t*(k.choose 3:ℝ)
    - sideCut t*(k.choose 2:ℝ)*j

set_option maxHeartbeats 26000000 in
theorem finite (t : Bool) {k j v w u z : ℕ} (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148)
    (hc : v+w+u+z ≤ j) (he : ¬ (k = 5 ∧ 4 ≤ j)) (hs : ¬ (k = 6 ∧ j = 4)) :
    0.283 * (adjusted t k j v w u z + refund k j v) ≤ (k:ℝ) *
      (589/1500*j - (0.1345*j - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z)) := by
  have hk' : k ≤ 11 := by omega
  have hu : 100 * (k:ℝ) + 120 * j ≤ 1148 := by exact_mod_cast hb
  have hv : (v:ℝ) + w + u + z ≤ j := by exact_mod_cast hc
  have h0 := Nat.cast_nonneg (α := ℝ) v
  have h3 := Nat.cast_nonneg (α := ℝ) w
  have h4 := Nat.cast_nonneg (α := ℝ) u
  have h5 := Nat.cast_nonneg (α := ℝ) z
  have hf : k = 5 → (j:ℝ) ≤ 3 := fun _ ↦ by exact_mod_cast (show j ≤ 3 by omega)
  have h6 : k = 6 → (j:ℝ) ≤ 3 := fun _ ↦ by exact_mod_cast (show j ≤ 3 by omega)
  have ht := Article169.A76N16.choose_cap (show v ≤ 11 by omega)
  cases t <;> interval_cases k <;> norm_num [adjusted,fourthCut,thirdCut,sideCut,demand,refund,Nat.choose] at hu ⊢ <;>
    (first | linarith only [hu,hv,h0,h3,h4,h5,ht] | linarith only [h6 rfl,hv,h0,h3,h4,h5,ht] | linarith only [hf rfl,hv,h0,h3,h4,h5,ht])


local notation "Y" => Article169.B76N16.Y
local notation "mass" => Article169.B76N16.mass
local notation "revenue" => Article169.B76N16.revenue

/-- A common tangent to the six reciprocals.  Its error is paid by the
product bound Y ≤ .478 and the minimum size .105 of each side prime. -/
private theorem dense (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : (start N p).card = 6) (hj : (sideSet N p).card = 4) :
    27.464 - 5.7 * Y N p ≤ revenue N p := by
  have h0 := sum_le_sum (s := start N p) fun r hr ↦ (BM19.start_size hr).1
  have h1 := sum_le_sum (s := sideSet N p) fun q hq ↦ (Article169.B76N16.limits hq).1
  rw [sum_const,nsmul_eq_mul,hk] at h0
  rw [sum_const,nsmul_eq_mul,hj] at h1
  push_cast at h0 h1
  have hs := Article169.B76N16.sizes hn hp
  unfold ordinary at h0
  have hl : 0.42 ≤ Y N p := by unfold Article169.B76N16.Y; linarith only [h1]
  have hu : Y N p ≤ 0.478 := by linarith only [hs,h0]
  have hm : 0 ≤ mass N p := by
    unfold Article169.B76N16.mass
    rw [hj]
    push_cast
    linarith only [hu]
  have aux (r : ℕ) (hr : r ∈ start N p) :
      mass N p * (2 * 0.265 - (0.178 + V04.size N r)) ≤
      0.265^2 * (mass N p / (0.178 + V04.size N r)) := by
    have hb := (BM19.start_size hr).1
    unfold ordinary at hb
    rw [← mul_div_assoc,le_div_iff₀ (by linarith only [hb] : 0 < 0.178 + V04.size N r)]
    linarith only [mul_nonneg hm (sq_nonneg (0.265 - (0.178 + V04.size N r)))]
  have h := sum_le_sum aux
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,hk] at h
  push_cast at h
  have ht := mul_le_mul_of_nonneg_left hs hm
  have hv : mass N p * (1.112 + Y N p) ≤ 0.265^2 * revenue N p := by
    unfold Article169.B76N16.revenue
    linarith only [h,ht]
  unfold Article169.B76N16.mass at hv
  rw [hj] at hv
  push_cast at hv
  linarith only [hv,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl,hu]

private theorem dense_price (t : Bool) {v w u z : ℕ} {y g : ℝ} (hc : v+w+u+z ≤ 4)
    (hf : y + g ≤ 0.1345 * 4 - 0.015 * v + 0.00825 * w + 0.01725 * u + 0.03225 * z) :
    adjusted t 6 4 v w u z + 0.38 * (Nat.choose 6 2 : ℝ) * g +
      refund 6 4 v ≤ 27.464 - 5.7*y := by
  have hv : (v:ℝ) ≤ 4 := by exact_mod_cast (show v ≤ 4 by omega)
  have ht := Article169.A76N16.choose_cap (show v ≤ 11 by omega)
  cases t <;> norm_num [adjusted,fourthCut,thirdCut,sideCut,demand,refund,Nat.choose] <;>
    linarith only [hv,ht,hf,Nat.cast_nonneg (α := ℝ) w,Nat.cast_nonneg (α := ℝ) u,
    Nat.cast_nonneg (α := ℝ) z]

private theorem cover (t : Bool) (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : 2 ≤ (start N p).card) :
    adjusted t (start N p).card (sideSet N p).card (countAt N p 1) (countAt N p 3) (countAt N p 4) (countAt N p 5) +
      0.38 * ((start N p).card.choose 2:ℝ) * gap N p +
      refund (start N p).card (sideSet N p).card (countAt N p 1) ≤
      Article169.B76N16.revenue N p := by
  obtain ⟨hb,hy,hm⟩ := Article169.B76N16.bounds hn hp
  have hv := Next75A15.one_le_side hp
  have hc : countAt N p 1 + countAt N p 3 + countAt N p 4 + countAt N p 5 ≤ (sideSet N p).card := by
    rw [Article169.B76N16.js hp]; omega
  have hf := Article169.A77N16.margin hp
  obtain ⟨hd,hg⟩ := gap_bounds hp
  by_cases hdense : (start N p).card = 6 ∧ (sideSet N p).card = 4
  · obtain ⟨hk6,hj⟩ := hdense
    rw [hj] at hc hf
    push_cast at hf
    rw [hk6,hj]
    exact (dense_price t hc hf).trans (dense hn hp hk6 hj)
  by_cases he : (start N p).card = 5 ∧ 4 ≤ (sideSet N p).card
  · have hh := Article169.A78N16.cover hn hp hk
    have hj : (4:ℝ) ≤ (sideSet N p).card := by exact_mod_cast he.2
    unfold adjusted
    rw [he.1] at hh ⊢
    cases t <;> norm_num [Nat.choose,fourthCut,thirdCut,sideCut] at hh ⊢ <;>
      linarith only [hh,hj]
  · have hm0 : 0 ≤ Article169.B76N16.mass N p := le_trans (by positivity) hm
    have h := sum_le_sum (s := start N p) fun r hr ↦
      div_le_div_of_nonneg_left hm0
        (show 0 < 0.178 + V04.size N r by
          have hh := (BM19.start_size hr).1
          unfold ordinary at hh
          linarith only [hh])
        (show 0.178 + V04.size N r ≤ 0.283 by linarith only [(BM19.start_size hr).2])
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at h
    refine le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.283)).mpr ?_) h
    rw [mul_comm _ (0.283:ℝ)]
    have h1 := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (start N p).card)
    have h2 := mul_le_mul_of_nonneg_right (Article169.A77N16.bonus_cap (show (start N p).card ≤ 11 by omega)) hd
    unfold Article169.B76N16.mass
    linarith only [h1,h2,finite t hk hb hc he hdense]

local notation "pair11" => Article169.A76N16.pair11
local notation "item" => Article169.Incidence75.item
local notation "narrow" => Article169.A80N14.Exclusion.narrow
private theorem row_price (t : Bool) (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    (1-sideCut t*16224/9773) * incidence N p + (2999/5094-sideCut t) * item N p 3 +
      (2891/5094-sideCut t) * item N p 4 + (2711/5094-sideCut t) * item N p 5 + 0.00003 * pair11 N p +
      (2.4 - thirdCut t) * ((start N p).card.choose 3:ℝ) - (4 - fourthCut t) * ((start N p).card.choose 4:ℝ) +
      refund (start N p).card (sideSet N p).card (countAt N p 1) ≤
        Recovery67.extra N p + narrow N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  rw [incidence_eq hv,Article169.B76N16.js hv]
  unfold Article169.Incidence75.item Article169.A76N16.pair11 Article169.A80N14.Exclusion.narrow
  by_cases hk : 2 ≤ (start N p).card
  · have hr := cover t hn hv hk
    rw [Article169.B76N16.js hv,adjusted,demand,Article169.B76N16.revenue] at hr
    push_cast at hr
    simp only [← Article169.B76N16.actual,sum_add_distrib] at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦ sub_le_sub_left (Article169.B76N16.paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    have hg := mul_nonneg (Nat.cast_nonneg (α:=ℝ) ((start N p).card.choose 2)) (gap_bounds hv).1
    have hv1 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) ((start N p).card.choose 2))
      (Nat.cast_nonneg (α:=ℝ) (countAt N p 1))
    cases t <;> simp only [fourthCut,thirdCut,sideCut,Bool.false_eq_true,ite_true,ite_false] at hr ⊢ <;>
      linarith only [hr,hi,h,hg,hv1]
  · have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
    have hz : (start N p).card = 0 := by omega
    have hz' : start N p = ∅ := card_eq_zero.mp hz
    simpa [hz',Nat.choose,refund] using Recovery67.nonnegative hn hc

/-- A single charge on each of 001, 002, 003, 004, 005 and 011. The 011 coefficient
on a singleton is 0.106, of which 0.00003 funds the unrestricted moment. -/
theorem aggregate (t : Bool) (hn : threshold ≤ N) :
    (1-sideCut t*16224/9773) * (mixed N - 1210 * (H N / 10^150)) +
      (2999/5094-sideCut t) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094-sideCut t) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094-sideCut t) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      (2.4 - thirdCut t) * (Base58.triples N - 330 * (H N / 10^150)) -
      (4 - fourthCut t) * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + rebate N + released N ≤
      Finish67.spill N + Panel74.unused N := by
  have hw : mixed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, incidence N p := by
    refine Article169.Incidence75.kept hn (incidence N) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      refine le_trans ?_ (Article169.Incidence75.bound hp (show b N p ≤ 11 by omega))
      unfold incidence
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := sum_le_sum (s := off N p) fun q hq =>
        (Article169.A77N16.w_max (mem_filter.mp hq).1).2.trans (show (0.6142:ℝ) ≤ 1 by norm_num)
      simpa only [sum_const,nsmul_eq_mul,mul_one,← BQ01.card hp] using h
    · simp [incidence,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  change Side75A13.missed003 N - _ ≤ _ at h3
  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have ht := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at ht
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    row_price t hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold released rebate
  have hs' := A76N16.single_refund hn
  unfold outside at hs'
  cases t <;> simp only [fourthCut,thirdCut,sideCut,Bool.false_eq_true,ite_true,ite_false] at hv ⊢ <;>
    linarith only [hw,h3,h04,h05,ht,h4,hv,Article169.A76N16.kept11 hn,hs']


end Tilt

#print axioms finite
#print axioms dense
#print axioms aggregate
open A79N16 (debit lower_error)
open private Article169.A77N16.loss Article169.A77N16.loss_nn
  Article169.A77N16.shared Article169.A77N16.shared_nn Article169.A77N16.exact0 from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.R71A12.family from R71A12
open private Article169.A76N13.family from A76N13

private theorem qsmall (hn : threshold ≤ N) :
    H N / Real.log N ≤ H N / 10^16 :=
  div_le_div_of_nonneg_left (P13.hpos (above hn)).le (by norm_num) (Sector.at_tower hn)


section Reprice
open Real Anchor57 BM19
open A79N16 (anchors localized)
open private Article169.A79N16.bag_card from A79N16
open private Article169.BM15.discrepancy Article169.BM15.weighted from Route57.M15
open private Article169.R64A03.price_pair from R64A03
open private Article169.R66A11.model Article169.R66A11.cost Article169.R66A11.fee_bounds from R66A11
open private Article169.R70A13.bag_label from R70A13
open private Article169.A76N04.combined_model from A76N04
variable {i : ℕ}

/-- Only band zero can see unit price.  On every other band the
numerator is at most .1895 and the denominator exceeds .265. -/
private def rate (i : ℕ) : ℝ := if i = 0 then 1 else 0.716

private theorem compare_rate (hn : threshold ≤ N) (he : Even N) (_hi : i < 16) :
    Article169.R66A11.debit N i ≤ BE11.base N * (∑ x ∈ pairs N i, Article169.R66A11.model N i x) +
      rate i * (∑ z ∈ pairs N i, Article169.BM15.discrepancy N {z.1,z.2}) := by
  rw [Article169.R66A11.debit,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  let T : Finset ℕ := {x.1,x.2}
  have hlev : Kernel53.factor true N ordinary (BE07.radius N T) ≤ BN15.actual N x.1 x.2 := by
    unfold T
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have hc := Article169.R64A03.price_pair he pr pq hne hlev
  have ha : actual N x ≤
      Ideal53.price true N (modulus T) ordinary (BE07.radius N T) (T09.X N) +
      Article169.BM15.discrepancy N T := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus T) (BE07.radius N T)).2.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  have hf := (Article169.R66A11.fee_bounds i x.2 hr).1
  have ht : Article169.R66A11.fee N i x.1 x.2 ≤ rate i := by
    by_cases hi : i = 0
    · simp [R66A11.fee,rate,hi]
    have hq' := (mem_filter.mp hq).2
    have hs := (V18.le_level_iff (N := N) (q := x.2) (j := 1) (by decide) (by decide)).mp
      (show 1 ≤ Tables.level N x.2 by omega)
    change (((21/200:ℚ):ℝ)) ≤ V04.size N x.2 at hs
    norm_num at hs
    have hl := (band_size hr).1
    unfold ordinary at hl
    rw [R66A11.fee,ite_eq_right hi,rate,ite_eq_right hi,
      div_le_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N x.1)]
    unfold Base57.pay Base57.y
    exact max_le (by linarith only [hl]) (by linarith only [hl,hs])
  refine (mul_le_mul_of_nonneg_left ha hf).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left hc hf).trans_eq (by unfold Article169.R66A11.model Article169.R66A11.cost Z13.a; ring)

open private Article169.A77N03.right_error from A77N03
private abbrev labelErr (N j : ℕ) := ∑ t ∈ bag N j, Article169.BM15.discrepancy N t

/-- The target label and the .1953125 strip use different orientations. -/
private theorem outside (hn : threshold ≤ N) {j : ℕ} (hj : j = 1 ∨ j = 2) :
    labelErr N j + B76N08.error N ≤ orient N := by
  let S : Finset ℕ := {j,8,9,10}
  have hi (i : ℕ) (h : i ∈ S) : i < 16 ∧ i ≠ 0 := by
    simp only [S,mem_insert,mem_singleton] at h
    omega
  have h : (∑ i ∈ S, labelErr N i) ≤ orient N := by
    unfold orient
    refine le_trans (b := ∑ i ∈ S, if i = 0 then (0:ℝ) else
      ∑ t ∈ bag N i, Article169.BM15.discrepancy N t) ?_ ?_
    · exact le_of_eq (sum_congr rfl fun i hj => (ite_eq_right (hi i hj).2).symm)
    · refine sum_le_sum_of_subset_of_nonneg (fun i h => mem_range.mpr (hi i h).1) ?_
      intro i _ _
      split
      · exact le_rfl
      · exact sum_nonneg fun _ _ => abs_nonneg _
  have hb : B76N08.error N ≤ labelErr N 8 + labelErr N 9 + labelErr N 10 := by
    unfold labelErr bag
    rw [sum_image (R70A01.pair_inj (by decide : 8 ≠ 0)),
      sum_image (R70A01.pair_inj (by decide : 9 ≠ 0)),
      sum_image (R70A01.pair_inj (by decide : 10 ≠ 0))]
    exact Article169.A77N03.right_error hn
  rcases hj with rfl|rfl <;> simp [S] at h <;> linarith only [h,hb]

/-- Change the radius only on label j before applying the sieve.
On the other fifteen labels the old discrepancies survive unchanged. -/
theorem exchange (hn : threshold ≤ N) (he : Even N) {j : ℕ} (hj : j = 1 ∨ j = 2) :
    (∑ i ∈ range 16, labelErr N i) + Anchor57.loss N j + B76N08.error N ≤
      1.00000000000001 * A79N16.fee N 2 + orient N := by
  let S := (range 16).erase j
  let T := S.biUnion (bag N)
  let D := fun t ↦ if t ∈ bag N j then levelD N j else BE07.radius N t
  have hj' : j < 16 := by omega
  have hd : (↑(range 16) : Set ℕ).PairwiseDisjoint (bag N) := by
    intro i hi k hk hik
    refine disjoint_left.mpr fun t ht ht' ↦ hik ?_
    have a := Article169.R70A13.bag_label hn (mem_range.mp hi) ht
    have b := Article169.R70A13.bag_label hn (mem_range.mp hk) ht'
    simpa using a.symm.trans b
  have ds : (↑S : Set ℕ).PairwiseDisjoint (bag N) := fun i hi k hk hik =>
    hd (mem_erase.mp hi).2 (mem_erase.mp hk).2 hik
  have dt : Disjoint (bag N j) T := by
    refine disjoint_left.mpr fun t ht h ↦ ?_
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (hd (mem_range.mpr hj') (mem_erase.mp hi).2
      (Ne.symm (mem_erase.mp hi).1)) ht hi'
  have sub (t : Finset ℕ) (ht : t ∈ bag N j ∪ T) : ∃ i, i < 16 ∧ t ∈ bag N i := by
    rcases mem_union.mp ht with h|h
    · exact ⟨j,hj',h⟩
    obtain ⟨i,hi,h'⟩ := mem_biUnion.mp h
    exact ⟨i,mem_range.mp (mem_erase.mp hi).2,h'⟩
  have h := localized (s := bag N j ∪ T) (D := D) (k := 2) hn he
    (by norm_num [ordinary]) le_rfl
    (by
      intro t ht
      obtain ⟨i,hi,h⟩ := sub t ht
      exact ⟨[0,i],BM06.eligible hn hi h⟩)
    (by
      intro t ht
      obtain ⟨i,hi,h⟩ := sub t ht
      exact Article169.A79N16.bag_card hn hi h)
    (by
      intro t ht
      unfold D
      split
      · next h => exact BM07.size hn hj' h
      · obtain ⟨i,hi,h⟩ := sub t ht
        exact BM15.support hn hi h) true
  rw [sum_union dt] at h
  have h' : Anchor57.loss N j + (∑ i ∈ S, labelErr N i) ≤
      1.00000000000001 * A79N16.fee N 2 := by
    refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) h
    · rw [show Anchor57.loss N j = ∑ t ∈ bag N j, Anchor57.err N j t by
        rw [bag,sum_image (R70A01.pair_inj (show j ≠ 0 by omega))]
        rfl]
      exact sum_congr rfl fun t ht => by rw [show D t = levelD N j by simp [D,ht]]; rfl
    · unfold T
      rw [sum_biUnion ds]
      refine sum_congr rfl fun i hi => sum_congr rfl fun t ht => ?_
      have ht' : t ∉ bag N j :=
        fun h => disjoint_left.mp dt h (mem_biUnion.mpr ⟨i,hi,ht⟩)
      rw [show D t = BE07.radius N t by simp [D,ht']]
      rfl
  have ht : (∑ i ∈ S, labelErr N i) + labelErr N j = ∑ i ∈ range 16, labelErr N i :=
    sum_erase_add _ _ (mem_range.mpr hj')
  linarith only [h',ht,outside hn hj]

private def buffer (N : ℕ) :=
  (100/1698) * Anchor57.loss N 1 + (149/1698) * Anchor57.loss N 2 -
    (249/1698) * (orient N - B76N08.error N)

#print axioms exchange
private theorem weighted_error (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, rate i * ∑ z ∈ pairs N i, Article169.BM15.discrepancy N {z.1,z.2}) ≤
      2.00000000000002 * A79N16.fee N 2 - 1.284 * orient N - buffer N := by
  have hd : (↑(range 16) : Set ℕ).PairwiseDisjoint (bag N) := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun t ht ht' ↦ hij ?_
    have a := Article169.R70A13.bag_label hn (mem_range.mp hi) ht
    have b := Article169.R70A13.bag_label hn (mem_range.mp hj) ht'
    simpa using a.symm.trans b
  have h : (∑ t ∈ (range 16).biUnion (bag N), Article169.BM15.discrepancy N t) ≤
      1.00000000000001 * A79N16.fee N 2 := by
    refine localized (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl ?_ ?_ ?_ true
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact ⟨[0,i],BM06.eligible hn (mem_range.mp hi) ht⟩
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact Article169.A79N16.bag_card hn (mem_range.mp hi) ht
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact BM15.support hn (mem_range.mp hi) ht
  rw [sum_biUnion hd] at h
  have hb : 2 * (∑ i ∈ range 16, labelErr N i) ≤ 2.00000000000002 * A79N16.fee N 2 - buffer N := by
    change (∑ i ∈ range 16, labelErr N i) ≤ _ at h
    unfold buffer
    linarith only [h,exchange hn he (Or.inl rfl : 1 = 1 ∨ 1 = 2),
      exchange hn he (Or.inr rfl : 2 = 1 ∨ 2 = 2)]
  rw [sub_right_comm,le_sub_iff_add_le, orient, mul_sum, ← sum_add_distrib]
  refine le_trans (b := 2 * ∑ i ∈ range 16, ∑ t ∈ bag N i, Article169.BM15.discrepancy N t)
    ?_ hb
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hz : i = 0
  · rw [rate,ite_eq_left hz,ite_eq_left hz,one_mul,mul_zero,add_zero]
    exact Article169.BM15.weighted N i (Article169.BM15.discrepancy N) (fun _ => abs_nonneg _)
  · rw [rate,ite_eq_right hz,ite_eq_right hz,bag,sum_image (R70A01.pair_inj hz)]
    exact le_of_eq (by ring)

private theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, R66A11.debit N i) ≤
      BE11.base N * 0.139869777641510 + (2.00000000000002 * A79N16.fee N 2 - 1.284 * orient N - buffer N) := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (sum_le_sum fun i hi ↦ compare_rate hn he (mem_range.mp hi)) ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (Article169.A76N04.combined_model hn) hb) (weighted_error hn he)

open Base59 Finish67
open private Article169.Recovery67.active_extra from Recovery67
private theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.04697083843134451 * BE11.base N - 1.00000000000001 * A79N16.fee N 1 - 2.00000000000002 * A79N16.fee N 2 + 1.284 * orient N + buffer N - 2 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,anchors hn he,pair_bound hn he,BN09.exceptional_card hn]

/-- Use the full lower mass after debiting the pairs, retaining the
logarithmic contribution from R71A08. -/
private theorem normalized_lower (hn : threshold ≤ N) (he : Even N) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) -
      1.00000000000001 * A79N16.fee N 1 - 2.00000000000002 * A79N16.fee N 2 + 1.284 * orient N + buffer N + 198 * (H N / 10^150) <
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hb : 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  linarith only [clean_lower hn he,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

private theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) + 0.6 * Base58.triples N - 1.00000000000001 * A79N16.fee N 1 - 2.00000000000002 * A79N16.fee N 2 + 1.284 * orient N + buffer N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := Coupled69.clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,normalized_lower hn he,R66A11.accounting N]

private theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) + 0.6 * Base58.triples N - 1.00000000000001 * A79N16.fee N 1 - 2.00000000000002 * A79N16.fee N 2 + 1.284 * orient N + buffer N - Finish67.charge N <
      ((Band59.short N).card:ℝ) := by
  have h := positive hn he
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [Finish67.charge,spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [h,BQ19.support_card hn]

end Reprice

#print axioms short_raw


/- Keep the actual band-dependent losses in the estimates of the inner
strips. These tests have constant radius on a label, unlike the radius
used in the anchor pair estimate. -/
section Panel
open R70A01 (panel)
open Real
open private Article169.BM04.price_pair from Route57.M04
open private Article169.BP11.rect_sub from Route59.P11
open private Article169.R70A01.low_subset Article169.R70A01.rect_cap from R70A01
open Anchor57 in
private theorem injective_sieve (hn : threshold ≤ N) (he : Even N) {T : Finset (ℕ × ℕ)}
    (ht : T ⊆ pairs N 1) (w : ℕ × ℕ → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x ∧ w x ≤ 1) :
    (∑ x ∈ T, w x * Anchor57.actual N x) ≤
      15.321936 * H N * (∑ x ∈ T, w x * Z13.a x.1 * Z13.a x.2) +
        Anchor57.loss N 1 := by
  have hi : 1 < 16 := by decide
  have hcap : (BM10.cap 1 : ℝ) ≤ 1.18753034 := by
    have h : BM10.cap 1 ≤ (1.18753034:ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have hC : 12.902353 * H N * (BM10.cap 1 : ℝ) ≤ 15.321936 * H N := by
    linarith only [mul_le_mul_of_nonneg_left hcap (P13.hpos (above hn)).le,P13.hpos (above hn)]
  have hsub : (∑ x ∈ T, err N 1 {x.1,x.2}) ≤ Anchor57.loss N 1 :=
    sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ abs_nonneg _
  refine le_trans ?_ (add_le_add le_rfl hsub)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp (ht hx)
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have ps := (Prime55.facts hn (mem_filter.mp hs).1).1
  have ha : Anchor57.actual N x ≤
      Ideal53.price true N (modulus {x.1,x.2}) ordinary (levelD N 1) (T09.X N) +
      err N 1 {x.1,x.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {x.1,x.2}) (levelD N 1)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  obtain ⟨h0,h1⟩ := hw x hx
  refine (mul_le_mul_of_nonneg_left ha h0).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) h1)
  have hr0 : 0 ≤ Z13.a x.1 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  have hs0 : 0 ≤ Z13.a x.2 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast ps.one_le))
  have hm' := Article169.BM04.price_pair hn he pr ps hne (BM10.factor hn hi) (BM10.cap0 hi)
  refine (mul_le_mul_of_nonneg_left hm' h0).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hr0) hs0) h0).trans_eq ?_
  ring

private theorem panel_strip (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ panel N with V04.size N x.2 < 0.1165,
      Panel74.residue N x * BP03.orderedActual N x) ≤
      0.000244380801652 * H N + (41/1698) * Anchor57.loss N 1 := by
  let T := (panel N).filter fun x => V04.size N x.2 < 0.1165
  have sub : T ⊆ Anchor57.pairs N 1 :=
    (Article169.R70A01.low_subset hn).trans (Article169.BP11.rect_sub hn)
  have hw : ∀ x ∈ T, 0 ≤ (1698/41) * Panel74.residue N x ∧
      (1698/41) * Panel74.residue N x ≤ 1 := by
    intro x hx
    refine ⟨mul_nonneg (by norm_num) (le_max_left _ _),?_⟩
    have hc := Article169.R70A01.rect_cap hn (Article169.R70A01.low_subset hn hx)
    linarith only [hc,Panel74.small hn (mem_filter.mp hx).1 (mem_filter.mp hx).2]
  have h := injective_sieve hn he sub
    (fun x => (1698/41) * Panel74.residue N x) hw
  have hm := mul_le_mul_of_nonneg_right (Next75A04.mass hn) (P13.hpos (above hn)).le
  simp only [T,mul_assoc,← mul_sum] at h hm
  refine le_trans (b := ∑ x ∈ T, Panel74.residue N x * Anchor57.actual N x) ?_ ?_
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
      (le_max_left _ _)
  unfold T
  linarith only [h,hm]

private theorem priced (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N +
      Panel74.unused N ≤ Reduction74.cost N +
      0.000244380801652 * H N + (41/1698) * Anchor57.loss N 1 := by
  have h := Panel74.common hn
  rw [← sum_filter_add_sum_filter_not (R70A01.panel N)
    (fun x => V04.size N x.2 < 0.1165)] at h
  unfold Reduction74.cost Panel74.tail
  linarith only [h,panel_strip hn he]

end Panel

section Inner
open private Article169.BM04.price_pair from Route57.M04
open R70A01 (level)
open Real
open Anchor57 in
private theorem second_sieve (hn : threshold ≤ N) (he : Even N) {T : Finset (ℕ × ℕ)}
    (ht : T ⊆ pairs N 2) (w : ℕ × ℕ → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x ∧ w x ≤ 1) :
    (∑ x ∈ T, w x * Anchor57.actual N x) ≤
      15.363 * H N * (∑ x ∈ T, w x * Z13.a x.1 * Z13.a x.2) +
        Anchor57.loss N 2 := by
  have hi : 2 < 16 := by decide
  have hcap : (BM10.cap 2 : ℝ) ≤ 1.19071171 := by
    have h : BM10.cap 2 ≤ (1.19071171:ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have hC : 12.902353 * H N * (BM10.cap 2 : ℝ) ≤ 15.363 * H N := by
    linarith only [mul_le_mul_of_nonneg_left hcap (P13.hpos (above hn)).le,P13.hpos (above hn)]
  have hsub : (∑ x ∈ T, err N 2 {x.1,x.2}) ≤ Anchor57.loss N 2 :=
    sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ abs_nonneg _
  refine le_trans ?_ (add_le_add le_rfl hsub)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp (ht hx)
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have ps := (Prime55.facts hn (mem_filter.mp hs).1).1
  have ha : Anchor57.actual N x ≤
      Ideal53.price true N (modulus {x.1,x.2}) ordinary (levelD N 2) (T09.X N) +
      err N 2 {x.1,x.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {x.1,x.2}) (levelD N 2)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  obtain ⟨h0,h1⟩ := hw x hx
  refine (mul_le_mul_of_nonneg_left ha h0).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) h1)
  have hr0 : 0 ≤ Z13.a x.1 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  have hs0 : 0 ≤ Z13.a x.2 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast ps.one_le))
  have hm' := Article169.BM04.price_pair hn he pr ps hne (BM10.factor hn hi) (BM10.cap0 hi)
  refine (mul_le_mul_of_nonneg_left hm' h0).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hr0) hs0) h0).trans_eq ?_
  ring

open private Article169.Side75A01.live Article169.Side75A01.support Article169.Side75A01.point Article169.Side75A01.mass from Side75A01
open Side75A01 (strip) in
private theorem strip_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ strip N, Panel74.residue N x * BP03.orderedActual N x) ≤
      0.00057433 * H N + (59/1698) * Anchor57.loss N 1 := by
  have hsub : Article169.Side75A01.live N ⊆ Anchor57.pairs N 1 := fun _ hx => (Article169.Side75A01.support hn hx).1
  have hs := injective_sieve hn he hsub
    (fun x => (1698/59) * Panel74.residue N x)
    (fun x hx => ⟨mul_nonneg (by norm_num) (le_max_left _ _), (Article169.Side75A01.point hx).1⟩)
  have eq : (∑ x ∈ Article169.Side75A01.live N, Panel74.residue N x * BP03.orderedActual N x) =
      ∑ x ∈ strip N, Panel74.residue N x * BP03.orderedActual N x := by
    refine sum_subset (filter_subset _ _) ?_
    intro x hx ho
    have hv : level N x ≤ 161/750 := le_of_not_gt fun h => ho (mem_filter.mpr ⟨hx,h⟩)
    rw [Panel74.zero (mem_filter.mp hx).1 hv,zero_mul]
  rw [← eq]
  refine le_trans (b := ∑ x ∈ Article169.Side75A01.live N, Panel74.residue N x * Anchor57.actual N x)
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
      (le_max_left _ _)) ?_
  have hm := mul_le_mul_of_nonneg_right (Article169.Side75A01.mass hn) (P13.hpos (above hn)).le
  simp only [mul_assoc,← mul_sum] at hs hm
  linarith only [hs,hm]

open private Article169.Next75A01.rect Article169.Next75A01.pairs Article169.Next75A01.subset Article169.Next75A01.point Article169.Next75A01.mass Article169.Next75A01.split from Next75A01
open Next75A01 (strip missed joint)
variable {u : ℝ}
private theorem bound (hn : threshold ≤ N) (he : Even N) (hu : u ≤ 0.1345)
    {C : ℝ} (hmass : 15.363 * (∑ x ∈ Article169.Next75A01.rect N u,
      Panel74.residue N x * Z13.a x.1 * Z13.a x.2) ≤ C) :
    (∑ x ∈ strip N u, Panel74.residue N x * BP03.orderedActual N x) + missed N u ≤
      C * H N + (149/1698) * Anchor57.loss N 2 := by
  have hs := second_sieve hn he (Article169.Next75A01.pairs hn hu)
    (fun x => (1698/149) * Panel74.residue N x)
    (fun x hx => ⟨mul_nonneg (by norm_num) (le_max_left _ _),(Article169.Next75A01.point hn hu hx).1⟩)
  have hm := mul_le_mul_of_nonneg_right hmass (P13.hpos (above hn)).le
  unfold missed
  simp only [mul_sub,sum_sub_distrib]
  rw [add_comm,sub_add_cancel]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.Next75A01.subset hn u) ?_) ?_
  · exact fun x _ _ => mul_nonneg (le_max_left _ _)
      ((Nat.cast_nonneg _).trans (BP03.primeActual_le_actual N x))
  simp only [mul_assoc,← mul_sum] at hs hm
  linarith only [hs,hm]

private theorem second_saved (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ strip N 0.1345, Panel74.residue N x * BP03.orderedActual N x) + missed N 0.1345 ≤
      0.01057771 * H N + (149/1698) * Anchor57.loss N 2 := by
  refine bound hn he (by norm_num) (Article169.Next75A01.mass hn (by norm_num) (by norm_num)
    (L := 0.118247827) (U := 0.118247828) ?_ ?_ (by norm_num) (by norm_num))
  · rw [le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  · rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial]

private theorem inner_price (hn : threshold ≤ N) (he : Even N) :
    joint N 0.1345 + missed N 0.1345 ≤
      0.01115204 * H N + (59/1698) * Anchor57.loss N 1 + (149/1698) * Anchor57.loss N 2 := by
  rw [Article169.Next75A01.split N (by norm_num)]
  linarith only [strip_upper hn he,second_saved hn he]

end Inner

private def booked (N : ℕ) :=
  0.284 * orient N + buffer N +
    (41/1698) * (1.00000000000001 * A79N16.fee N 2 - Anchor57.loss N 1)

open private Article169.A80N16.floor from A80N16
theorem tilted (t : Bool) (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + released N + booked N +
      (if t then (0.5264800000000052648 * A79N16.fee N 4 - 0.0005756094 * H N) else (0.514800000000005148 * A79N16.fee N 4 - 0.00050863738 * H N)) <
      ((Band59.short N).card:ℝ) := by
  unfold Article169.A80N16.floor booked
  have ha := short_raw hn he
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
  have h := aggregate t hn
  cases t <;> simp only [fourthCut,thirdCut,sideCut,Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;>
    linarith only [ha,h,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    A79N16.fourth hn he,priced hn he,P13.hpos (above hn),hq,qsmall hn,
    Article169.A77N16.loss_nn N (Article169.R71A12.family N),
    Article169.A77N16.loss_nn N (Triple67.window N),Article169.A77N16.exact0 hn he]

#print axioms tilted

private theorem initial (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + released N + booked N <
      ((Band59.short N).card:ℝ) := by
  unfold Article169.A80N16.floor booked
  have ha := short_raw hn he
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
  linarith only [ha,Article169.A80N14.Exclusion.aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    A79N16.fourth hn he,priced hn he,P13.hpos (above hn),hq,qsmall hn,
    Article169.A77N16.loss_nn N (Article169.R71A12.family N),
    Article169.A77N16.loss_nn N (Triple67.window N),Article169.A77N16.exact0 hn he]

/-- Both endpoints retain the same unused part of the left panel. -/
def improvement (N : ℕ) :=
  max (max 0 (0.514800000000005148 * A79N16.fee N 4 - 0.00050863738 * H N))
    (0.5264800000000052648 * A79N16.fee N 4 - 0.0005756094 * H N)

theorem before (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + released N + booked N + improvement N <
      ((Band59.short N).card:ℝ) := by
  rw [improvement,add_max,add_max,add_zero]
  exact max_lt (max_lt (initial hn he) (tilted false hn he)) (tilted true hn he)

#print axioms before

section Strips
open A79N08 (early earlyPrice choice err err_nn returned shortChoice)
open A80N14 (leftTotal cornerGain)
open private Article169.A79N08.early_price from A79N08
open Window78 (cost credit shortCredit shortNet)
open Window79 (pairGain shortGain)
open Select80 (refunds)
open A80N16 (pairBill shortBill)
open private Article169.A77N04.tailFee from A77N04


section Left
open Next75A18 (tailFrom)
open A78N03 (refund)
open A80N14 (left_actual all_cuts)
open A79N08 (bill)

private theorem through216 (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + tailFrom N 0.1345 + leftTotal N + A76N11.missed N true +
      B76N03.missed N + B76N08.missed N + refund N (B76N08.strip N) +
        max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
    B76N08.outside N + 0.45125986229411 * H N +
      earlyPrice N + 409/566 * B76N08.error N + tailFrom N 0.216 := by
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have benefit : max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
      0.370396 * B76N03.bandError N + 0.000000000000001 * H N := by
    refine max_le (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) ?_
    linarith only [A77N03.Left.base_price hn he,hb,P13.hpos (above hn)]
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,B76N03.split]
  unfold earlyPrice leftTotal
  linarith only [benefit,left_actual hn he,A80N08.common hn he,hb,P13.hpos (above hn),
    B76N08.split_bill hn,B76N08.split_tail N,A80N14.Head.price hn he]

open Middle76 (charge region)
private theorem reduce (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + leftTotal N + cornerGain N + refund N (B76N08.strip N) +
      max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
       Middle76.charge N + 0.46241207306411 * H N + (59/1698) * Anchor57.loss N 1 + (149/1698) * Anchor57.loss N 2 +
       earlyPrice N + 409/566 * B76N08.error N := by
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
  linarith only [h,hx,inner_price hn he,through216 hn he]
private def paid (N : ℕ) :=
  earlyPrice N + 2*(409/566) * B76N08.error N + 0.766 * err N 0.216 0.22975 +
    (59/1698) * Anchor57.loss N 1 + (149/1698) * Anchor57.loss N 2

private theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + A78N03.credit N 0.222 + choice N + leftTotal N + cornerGain N ≤
      Pair77.rest N + 0.54293047765611 * H N + paid N := by
  have h := A79N08.net_pair hn
  unfold A79N08.net at h
  unfold paid
  linarith only [h,all_cuts hn he,reduce hn he]


end Left
private theorem strip_data (hn : threshold ≤ N) :
    early N + (B76N08.error N + err N 0.216 0.22975) ≤ orient N := by
  have h := A80N16.labels hn (show A79N08.Valid 0.1953125 0.22975 by norm_num [A79N08.Valid])
  rw [A79N08.err,A79N08.split_sum (by norm_num : (0.1953125:ℝ) ≤ 0.216)
    (by norm_num) N] at h
  exact h

/-- At the fixed endpoint the extra orientation pays the high
coefficient of the .1953125 strip, leaving only the half pair. -/
theorem fixed (hn : threshold ≤ N) (he : Even N) :
    paid N + 0.277 * orient N + 0.5 * A78N15.pairBudget N ≤
      orient N + booked N + (0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 := by
  have hc : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  unfold paid booked buffer
  linarith only [strip_data hn,Article169.A79N08.early_price N,A79N08.early_nn N,
    A80N14.disjoint_price hn he,hc,err_nn N 0.216 0.22975,err_nn N 0.22975 0.2945,fee_nn N 2]

theorem moving (hn : threshold ≤ N) (he : Even N) :
    paid N + returned N ≤ booked N + 0.606 * A79N16.fee N 2 +
      0.679000000000679 * totalErr N := by
  have hc : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  unfold paid booked buffer returned
  linarith only [strip_data hn,Article169.A79N08.early_price N,A79N08.early_nn N,
    A80N16.orient_le hn he,hc,err_nn N 0.216 0.22975,fee_nn N 2]

private theorem left_short (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + A78N03.credit N 0.22808 + shortChoice N + leftTotal N + cornerGain N ≤
      Strip77.rest N + 0.62751676772611 * H N + paid N := by
  have h := A79N08.net_split N (by norm_num : (0.216:ℝ) ≤ 0.222) (by norm_num : (0.222:ℝ) ≤ 0.22808)
  rw [A79N08.net_pair hn,A79N08.net_short hn] at h
  unfold shortChoice A79N08.increment
  linarith only [h,pair_price hn he]

def kept (N : ℕ) := released N + leftTotal N + cornerGain N

theorem kept_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ kept N :=
  add_nonneg (add_nonneg (A80N14.Exclusion.released_nn N) (A80N14.leftTotal_nn N))
    (A80N14.cornerGain_nn hn he)

/-- The two error prices below use the original R80 short limit and
the tilted branch of Select80 respectively. Both include the left savings. -/
def shortErr (N : ℕ) :=
  shortBill N - improvement N + max
    ((1.223000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00057566691097 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)

def pairErr (N : ℕ) :=
  pairBill N + 0.00000000000001 * R70A12.markedErr N - improvement N + max
    ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)

theorem short_precise (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      shortErr N - shortNet N + shortGain N + kept N < ((Band59.short N).card:ℝ) := by
  have h := before hn he
  unfold Article169.A80N16.floor at h
  have hh := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have hl := le_max_left ((1.223000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00057566691097 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  have hr := le_max_right ((1.223000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00057566691097 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  unfold shortErr shortBill shortNet shortCredit A78N16.saved kept
  rw [shortGain,add_max, max_add]
  apply max_lt
  · linarith only [h,Article169.A77N16.exact0 hn he,Article169.A77N16.shared_nn N,lower_error hn he,
      left_short hn he,fixed hn he,hl,hh,A79N08.shortChoice_nonneg N]
  · linarith only [h,Article169.A77N16.exact0 hn he,Article169.A77N16.shared_nn N,lower_error hn he,
      left_short hn he,moving hn he,hr,hh,Band55.total_nonneg N]

theorem effective_precise (hn : threshold ≤ N) (he : Even N) :
    0.1989054529938687624 * H N + 6.18971045742329664 * (H N / Real.log N) -
      pairErr N - cost N + refunds N + kept N < (D b170 N:ℝ) := by
  have h := before hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hl := le_max_left ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  have hr := le_max_right ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  unfold refunds pairErr pairBill cost credit shortCredit A78N16.saved kept
  unfold Window79.pairGain
  rcases max_choice (0.277 * orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + orient N + returned N + choice N -
      1.812721 * totalErr N) with hh'|hh' <;> rw [hh']
  · linarith only [Select80.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      lower_error hn he,pair_price hn he,fixed hn he,hl,hp,hh,
      A79N08.choice_nonneg N,A80N19.off_diagonal hn he]
  · linarith only [Select80.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      lower_error hn he,pair_price hn he,moving hn he,hr,hp,hh,
      Band55.total_nonneg N,A80N19.off_diagonal hn he]

private theorem saved (N : ℕ) : 0 ≤ improvement N ∧
    0.514800000000005148 * A79N16.fee N 4 - 0.00050863738 * H N ≤ improvement N :=
  ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _)⟩

private theorem deep (N : ℕ) :
    0.5264800000000052648 * A79N16.fee N 4 - 0.0005756094 * H N ≤ improvement N :=
  le_max_right _ _

theorem short_budget (hn : threshold ≤ N) :
    shortErr N ≤ 3.47352000000004 * totalErr N := by
  unfold shortErr shortBill debit
  rw [add_max]
  apply max_le <;> linarith only [A79N16.split_error N,fee_nn N 1,fee_nn N 2,
    fee_nn N 3,fee_nn N 4,(saved N).1,deep N,P13.hpos (above hn),Band55.total_nonneg N]

theorem pair_budget (hn : threshold ≤ N) :
    pairErr N ≤ 3.50000000000005 * totalErr N := by
  unfold pairErr pairBill debit
  rw [add_max]
  apply max_le <;> linarith only [A79N16.split_marked N,R70A12.marked_le N,fee_nn N 1,
    fee_nn N 2,fee_nn N 3,fee_nn N 4,(saved N).1,(saved N).2,P13.hpos (above hn),Band55.total_nonneg N]

theorem full_budget (N : ℕ) :
    pairErr N + 0.00047498456662 * H N ≤ 3.9299699 * totalErr N := by
  unfold pairErr pairBill debit
  rw [add_max,max_add]
  apply max_le <;> linarith only [A79N16.split_marked N,R70A12.marked_le N,fee_nn N 1,
    fee_nn N 2,fee_nn N 3,fee_nn N 4,(saved N).1,(saved N).2,Band55.total_nonneg N]

#print axioms short_precise
#print axioms effective_precise
#print axioms short_budget
#print axioms pair_budget
#print axioms full_budget

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      3.47352000000004 * totalErr N - shortNet N + shortGain N + kept N <
      ((Band59.short N).card:ℝ) := by
  linarith only [short_precise hn he,short_budget hn]

theorem tilted_window (hn : threshold ≤ N) (he : Even N) :
    0.1989054529938687624 * H N + 6.18971045742329664 * (H N / Real.log N) -
      3.50000000000005 * totalErr N - cost N + refunds N + kept N < (D b170 N:ℝ) := by
  linarith only [effective_precise hn he,pair_budget hn]

/-- Retain the entire R80 exclusion option as well as both improved
prices, at the larger common main term. -/
def charge (N : ℕ) := min (Select80.charge N)
  (pairErr N + 0.00047498456662 * H N - kept N)

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.1993804375604887624 * H N + 6.18971045742329664 * (H N / Real.log N) -
      charge N - cost N + refunds N < (D b170 N:ℝ) := by
  unfold charge
  rcases min_choice (Select80.charge N) (pairErr N + 0.00047498456662 * H N - kept N)
    with h|h <;> rw [h]
  · exact Select80.effective hn he
  linarith only [effective_precise hn he]

theorem charge_le (hn : threshold ≤ N) :
    charge N ≤ min (Select80.charge N)
      (min (3.9299699 * totalErr N)
        (3.50000000000005 * totalErr N + 0.00047498456662 * H N) - kept N) := by
  unfold charge
  exact min_le_min le_rfl (sub_le_sub_right (le_min (full_budget N) (add_le_add (pair_budget hn) le_rfl)) _)
#print axioms short
#print axioms tilted_window
#print axioms effective
#print axioms charge_le
end Strips
end Article169.A81N16
