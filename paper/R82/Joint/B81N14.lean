import A81N14
import A81N16
import A81N20
import A81N18

/-! Charge active singles before taking the ordered projection.
The multi-anchor rows use the complementary incidences at the very
same radii. Their side payment and residue have a common lower bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1250000
open scoped Classical
namespace Article169.B81N14
open Finset Sift Charge55 Base59 Anchor57
open A81N14 (gross signed shortfall paidKeys)
open A79N16 (orient fee_nn)
open private Article169.A81N14.paid_nn Article169.A81N14.lower Article169.A81N14.part
  Article169.A81N14.add_part Article169.A81N14.part_eq Article169.A81N14.middle
  Article169.A81N14.gross_eq from A81N14
open private Article169.A81N16.short_raw Article169.A81N16.buffer Article169.A81N16.strip_data
  Article169.A81N16.injective_sieve Article169.A81N16.second_saved from A81N16
open private Article169.A79N08.early_price from A79N08
open private Article169.A76N03.ep Article169.A76N03.err from A76N03
variable {N p r q : ℕ} {x : ℕ × ℕ}

section Actual
open R70A01 (panel level)
open private Article169.BP11.rect_sub from Route59.P11
open private Article169.R70A01.low_subset Article169.R70A01.rect_cap from R70A01
open private Article169.Side75A01.live Article169.Side75A01.support Article169.Side75A01.point
  Article169.Side75A01.mass from Side75A01

private theorem panel_strip (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ panel N with V04.size N x.2 < 0.1165,
      Panel74.residue N x * Anchor57.actual N x) ≤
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
  have h := Article169.A81N16.injective_sieve hn he sub
    (fun x => (1698/41) * Panel74.residue N x) hw
  have hm := mul_le_mul_of_nonneg_right (Next75A04.mass hn) (P13.hpos (above hn)).le
  simp only [T,mul_assoc,← mul_sum] at h hm
  linarith only [h,hm]

open Side75A01 (strip) in
private theorem strip_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ strip N, Panel74.residue N x * Anchor57.actual N x) ≤
      0.00057433 * H N + (59/1698) * Anchor57.loss N 1 := by
  have hsub : Article169.Side75A01.live N ⊆ Anchor57.pairs N 1 := fun _ hx => (Article169.Side75A01.support hn hx).1
  have hs := Article169.A81N16.injective_sieve hn he hsub
    (fun x => (1698/59) * Panel74.residue N x)
    (fun x hx => ⟨mul_nonneg (by norm_num) (le_max_left _ _), (Article169.Side75A01.point hx).1⟩)
  have eq : (∑ x ∈ Article169.Side75A01.live N, Panel74.residue N x * Anchor57.actual N x) =
      ∑ x ∈ strip N, Panel74.residue N x * Anchor57.actual N x := by
    refine sum_subset (filter_subset _ _) ?_
    intro x hx ho
    have hv : level N x ≤ 161/750 := le_of_not_gt fun h => ho (mem_filter.mpr ⟨hx,h⟩)
    rw [Panel74.zero (mem_filter.mp hx).1 hv,zero_mul]
  rw [← eq]
  have hm := mul_le_mul_of_nonneg_right (Article169.Side75A01.mass hn) (P13.hpos (above hn)).le
  simp only [mul_assoc,← mul_sum] at hs hm
  linarith only [hs,hm]

private theorem early (hn : threshold ≤ N) (he : Even N) :
    Article169.A81N14.lower N 0.1345 ≤ 0.011396420801652 * H N +
      (100/1698) * Anchor57.loss N 1 + (149/1698) * Anchor57.loss N 2 := by
  have ha := panel_strip hn he
  have hb := strip_upper hn he
  have hc := Article169.A81N16.second_saved hn he
  have h₂ : Article169.A81N14.part N 0.1165 0.1195 =
      ∑ x ∈ Side75A01.strip N, Panel74.residue N x * Anchor57.actual N x := by
    simp only [Article169.A81N14.part,A79N08.slice,Side75A01.strip,not_lt]
  have h₃ : Article169.A81N14.part N 0.1195 0.1345 =
      (∑ x ∈ Next75A01.strip N 0.1345, Panel74.residue N x * BP03.orderedActual N x) +
        Next75A01.missed N 0.1345 := by
    rw [Article169.A81N14.part_eq]
    simp only [A77N14.ordered,A77N14.missed,A77N14.strip,Next75A01.missed,Next75A01.strip,not_lt]
  change Article169.A81N14.lower N 0.1165 ≤ _ at ha
  rw [Article169.A81N14.add_part (by norm_num : (0.1195:ℝ) ≤ 0.1345),
    Article169.A81N14.add_part (by norm_num : (0.1165:ℝ) ≤ 0.1195),h₂,h₃]
  linarith only [ha,hb,hc]

/-- This refund uses actual side errors, with no second copy of the
early strip error and no payment at the .222 corner. -/
def carry (N : ℕ) :=
  0.371356 * orient N + 0.46336 * A79N08.early N + 0.190019 * B76N08.error N

private theorem actual_bound (hn : threshold ≤ N) (he : Even N) :
    gross N + A78N03.credit N 0.222 + A79N08.choice N + shortfall N + carry N ≤
      0.543174687687732 * H N + 1.284 * orient N + Article169.A81N16.buffer N := by
  have hc := A80N08.bill_fine hn he
  rw [show A77N08.jointFee 0.216 = 409/566 by norm_num [A77N08.jointFee]] at hc
  change A79N08.bill N 0.1953125 0.216 ≤ _ + (409/566) * B76N08.error N at hc
  rw [Article169.A81N14.gross_eq,Article169.A81N14.add_part (by norm_num : (0.1345:ℝ) ≤ 0.1953125)]
  have hl : A79N08.earlyPrice N - 0.370396 * B76N03.bandError N ≤ 0.30264 * A79N08.early N := by
    have h6 : 0 ≤ A76N11.bandError N := sum_nonneg fun _ _ => abs_nonneg _
    have h7 : 0 ≤ B76N03.bandError N := sum_nonneg fun _ _ => abs_nonneg _
    unfold A79N08.earlyPrice A79N08.early
    linarith only [h6,h7,Article169.A76N03.ep N 3,Article169.A76N03.ep N 4,Article169.A76N03.ep N 5]
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  unfold carry Article169.A81N16.buffer
  linarith only [early hn he,Article169.A81N14.middle hn he,hc,A80N14.all_cuts hn he,
    hl,hb,Article169.A81N16.strip_data hn,A79N16.orient_nn N,A79N08.early_nn N,A79N08.err_nn N 0.216 0.22975]

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.062858989659594 * H N + 0.606033677346720 * (H N / Real.log N) +
      0.6 * Base58.triples N - 1.00000000000001 * A79N16.fee N 1 -
      2.00000000000002 * A79N16.fee N 2 + carry N + A78N03.credit N 0.222 +
      A79N08.choice N + shortfall N - A81N14.signed N + A81N14.unused N + Finish67.spill N <
        ((Band59.short N).card:ℝ) := by
  have h := Article169.A81N16.short_raw hn he
  unfold Finish67.charge at h
  linarith only [h,A81N14.exact_ranks hn,actual_bound hn he]

#print axioms before
end Actual

section Rows
open BQ16 (countAt)
open Base60 (b off)
open private Article169.B76N16.sides Article169.B76N16.js Article169.B76N16.limits
  Article169.B76N16.paid Article169.B76N16.bounds Article169.B76N16.fee
  Article169.B76N16.pair from B76N16
open private Article169.A80N03.key_panel from A80N03
open private Article169.A77N16.w_max from A77N16
open private Article169.Incidence75.item Article169.Incidence75.kept
  Article169.Incidence75.cap Article169.Incidence75.bound from Incidence75
open private Article169.R70A15.budget from R70A15
local notation "sideSet" => Article169.B76N16.sides
local notation "item" => Article169.Incidence75.item

def rows (N : ℕ) := Base57.clean N \ single N
def deposit (N p : ℕ) := ∑ r ∈ start N p, ∑ q ∈ sideSet N p, Panel74.residue N (r,q)

private theorem row_sub (hp : p ∈ rows N) : p ∈ V20.survivors N \ R66A13.both N := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  refine mem_sdiff.mpr ⟨(mem_inter.mp hc).1,fun h => hs ?_⟩
  exact (mem_filter.mp (show p ∈ BQ19.positive N from
    (mem_union.mp h).elim R64A06.active_positive R64A06.active_positive)).1

private theorem member (hv : p ∈ V20.survivors N) (hr : r ∈ start N p) (hq : q ∈ sideSet N p) :
    (r,q) ∈ paidKeys N := by
  have hz : (r,q) ∈ A79N01.keys N := (Article169.B76N16.pair hv hr hq).1
  have hu : V04.size N q < 0.222 := (Article169.B76N16.limits hq).2.trans (by norm_num)
  exact mem_filter.mpr ⟨Article169.A80N03.key_panel hz,hu⟩

private theorem realizes (hv : p ∈ V20.survivors N) (hr : r ∈ start N p) (hq : q ∈ sideSet N p) :
    Panel74.residue N (r,q) =
      (if Sift.modulus {r,q} ∣ N-p then A81N14.paid N (r,q) else 0) := by
  have hd : Sift.modulus {r,q} ∣ N-p := (Article169.B76N16.pair hv hr hq).2.1
  have hu : V04.size N q < 0.1953125 := (Article169.B76N16.limits hq).2.trans (by norm_num)
  simp only [ite_eq_left hd,A81N14.paid,ite_eq_left hu]

theorem deposit_le (hv : p ∈ V20.survivors N) :
    deposit N p ≤ A81N14.incidence N p := by
  let S := start N p ×ˢ sideSet N p
  have hs : S ⊆ paidKeys N := by
    rintro ⟨r,q⟩ hx
    exact member hv (mem_product.mp hx).1 (mem_product.mp hx).2
  let f := fun x : ℕ × ℕ => if Sift.modulus {x.1,x.2} ∣ N-p then A81N14.paid N x else 0
  have eq : deposit N p = ∑ x ∈ S, f x := by
    rw [deposit,show S = start N p ×ˢ sideSet N p from rfl,sum_product]
    exact sum_congr rfl fun r hr => sum_congr rfl fun q hq => realizes hv hr hq
  rw [eq]
  change (∑ x ∈ S, f x) ≤ ∑ x ∈ paidKeys N, f x
  exact sum_le_sum_of_subset_of_nonneg hs (fun x hx _ =>
    ite_nonneg (Article169.A81N14.paid_nn hx) le_rfl)

def free (N : ℕ) := A81N14.unused N - ∑ p ∈ rows N, deposit N p

theorem free_nn (N : ℕ) : 0 ≤ free N := by
  apply sub_nonneg.mpr
  refine (sum_le_sum fun p hp => deposit_le (mem_sdiff.mp (row_sub hp)).1).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (fun _ hp => row_sub hp)
    (fun _ _ _ => sum_nonneg fun _ hx => ite_nonneg (Article169.A81N14.paid_nn hx) le_rfl)

private theorem combine (hr : r ∈ start N p) (_hq : q ∈ sideSet N p) :
    0.629604757 ≤ Article169.B76N16.fee N r q + Panel74.residue N (r,q) := by
  have h1 := (BM19.start_size hr).1
  unfold ordinary at h1
  have hd : 0 < 0.178 + V04.size N r := by linarith only [h1]
  have hp : R70A04.price N (r,q) ≤ 0.370395243 := by
    rw [R70A04.price,div_le_iff₀ hd,R70A04.share]
    dsimp only
    have h0 : 0 ≤ R66A12.high N q := le_max_left _ _
    exact max_le (by linarith only [h1]) (by linarith only [h1,h0])
  have hu : Article169.B76N16.fee N r q + R70A01.fee N (r,q) = 1 := by
    unfold Article169.B76N16.fee R70A01.fee BN11.price
    dsimp only
    rw [← add_div,add_sub_cancel,div_self hd.ne']
  have h : R70A01.fee N (r,q) - R70A04.price N (r,q) ≤ Panel74.residue N (r,q) := le_max_right _ _
  linarith only [hp,hu,h]

/-- The normalized slack and the paid residue cover every incidence on
labels 1 to 5, without buying its old base price. -/
theorem revenue (_hp : p ∈ rows N) :
    let k := (start N p).card
    let j := (sideSet N p).card
    (k:ℝ)*(k-2:ℝ) + 0.629604757*k*j ≤ R66A11.slack N p + deposit N p := by
  dsimp only
  have h := sum_le_sum (s := start N p) fun r hr => sub_le_sub_left (Article169.B76N16.paid hr) (1:ℝ)
  rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
  have hi : 0 ≤ (if p ∈ BQ19.positive N then (1:ℝ) else 0) := by split <;> norm_num
  have hc := sum_le_sum (s := start N p) fun r hr =>
    sum_le_sum (s := sideSet N p) fun q hq => combine hr hq
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib] at hc
  unfold R66A11.slack deposit
  linarith only [h,hi,hc]


/-- The first option books only mixed triples and a small pure triple
coefficient. The second uses three copies of the restricted fourth budget. -/
def third (t : Bool) : ℝ := if t then 2 else 0.18969
def side (t : Bool) : ℝ := if t then 0.3948 else 0.42194
def fourth (t : Bool) : ℝ := if t then 3 else 0

def demand (t : Bool) (k j : ℕ) : ℝ :=
  (1 + third t)*(k.choose 3:ℝ) - fourth t*(k.choose 4:ℝ) +
    side t * (k.choose 2:ℝ)*j

set_option maxHeartbeats 6000000 in
theorem schedule (t : Bool) {k j : ℕ} (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148) :
    demand t k j ≤ (k:ℝ)*(k-2:ℝ) + 0.629604757*k*j + ((k-1).choose 3:ℝ) := by
  have hu : k ≤ 11 := by omega
  have hj : j ≤ (1148-100*k)/120 := by omega
  have h0 := Nat.cast_nonneg (α:=ℝ) j
  cases t <;> interval_cases k <;>
    norm_num [demand,third,side,fourth,Nat.choose] at hj ⊢ <;>
    (first
    | (have hh := (Nat.cast_le (α:=ℝ)).mpr hj; push_cast at hh; linarith only [hh,h0])
    | (have hh : (j:ℝ) ≤ 0 := by simp [hj]
       linarith only [hh,h0]))

def anchor (N p : ℕ) := (((start N p).card-1).choose 3:ℝ)
def draw (N : ℕ) := ∑ p ∈ rows N, anchor N p
def rent (N : ℕ) := (500/89) * A79N04.reserve N - draw N

theorem rent_nn (N : ℕ) : 0 ≤ rent N := by
  apply sub_nonneg.mpr
  unfold draw A79N04.reserve
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun p => (500/89:ℝ) * A79N04.Estimate.reserveAt N p)
    (fun p hp => ?_)) (sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_sdiff.mp (row_sub hp)).1)
      (fun p _ _ => mul_nonneg (by norm_num) (A79N04.Estimate.reserveAt_nonneg _ _)))
  have hc : BQ16.countAt N p 0 = (start N p).card := rfl
  have hpay (i : ℕ) : 0 ≤ A79N04.Estimate.rowPay N p i :=
    sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have ha : 0 ≤ ∑ i ∈ A79N04.Estimate.ids, A79N04.Estimate.rowPay N p i *
      A79N04.Estimate.unused (A79N04.Estimate.hitsA N i p) := by
    refine sum_nonneg fun i _ => mul_nonneg (hpay i) ?_
    unfold A79N04.Estimate.unused
    split <;> positivity
  have hb := sum_nonneg (s:=Ico 12 16) fun i _ => hpay i
  rw [A79N04.Estimate.reserveAt,hc,anchor]
  split
  · rename_i h
    simp [h]
  linarith only [ha,hb]

def excess (t : Bool) (N : ℕ) :=
  ∑ p ∈ rows N, (R66A11.slack N p + deposit N p + anchor N p -
    demand t (start N p).card (sideSet N p).card)

private theorem excess_row (t : Bool) (hn : threshold ≤ N) (hp : p ∈ rows N) :
    0 ≤ R66A11.slack N p + deposit N p + anchor N p -
    demand t (start N p).card (sideSet N p).card := by
  apply sub_nonneg.mpr
  have hv := (mem_sdiff.mp (row_sub hp)).1
  by_cases hk : 2 ≤ (start N p).card
  · exact (schedule t hk (Article169.B76N16.bounds hn hv).1).trans
      (add_le_add (revenue hp) le_rfl)
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hh : (start N p).card ≠ 1 := fun h => hs (mem_filter.mpr ⟨hc,h⟩)
  have hz : (start N p).card = 0 := by omega
  have he : start N p = ∅ := card_eq_zero.mp hz
  have h := Recovery67.nonnegative hn hc
  rw [Recovery67.extra,hz] at h
  simp only [Nat.choose,Nat.cast_zero,mul_zero,sub_zero] at h
  simpa [demand,anchor,deposit,he,Nat.choose] using h

theorem excess_nn (t : Bool) (hn : threshold ≤ N) : 0 ≤ excess t N :=
  sum_nonneg fun _ hp => excess_row t hn hp

#print axioms schedule
#print axioms excess_nn
#print axioms rent_nn
private theorem levy (t : Bool) (hp : p ∈ rows N) :
    (0.4 + third t)*((start N p).card.choose 3:ℝ) - fourth t*((start N p).card.choose 4:ℝ) +
      (side t/0.6142) * A77N16.incidence N p +
      side t * (item N p 3 + item N p 4 + item N p 5) +
      (R66A11.slack N p + deposit N p + anchor N p -
        demand t (start N p).card (sideSet N p).card) ≤
      Recovery67.extra N p + deposit N p + anchor N p := by
  have hv := (mem_sdiff.mp (row_sub hp)).1
  have hw : A77N16.incidence N p ≤ ((start N p).card.choose 2:ℝ) * ((b N p:ℝ)*0.6142) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := sum_le_sum (s := off N p) fun q hq =>
      (Article169.A77N16.w_max (mem_filter.mp hq).1).2
    simpa only [sum_const,nsmul_eq_mul,← BQ01.card hv] using h
  rw [Article169.B76N16.js hv]
  unfold Article169.Incidence75.item Recovery67.extra demand
  push_cast
  cases t <;> norm_num [side,third,fourth] <;> linarith only [hw]

def singles (N : ℕ) := 0.13074 * ((Side75A15.collisions N).card:ℝ) +
    0.106 * Next75A15.singlePairs N

set_option maxHeartbeats 4200000 in
theorem aggregate (t : Bool) (hn : threshold ≤ N) :
    (0.4 + third t) * (Base58.triples N - 330 * (H N / 10^150)) - fourth t * Quartic70.fourth N +
      (side t/0.6142) * (A77N16.mixed N - 1210 * (H N / 10^150)) +
      side t * (Side75A13.missed003 N + Next75A02.missed004 N + A76N13.missed005 N -
        3630 * (H N / 10^150)) + excess t N + free N + singles N ≤
      Finish67.spill N + A81N14.unused N + draw N := by
  have hw : A77N16.mixed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, A77N16.incidence N p := by
    refine Article169.Incidence75.kept hn (A77N16.incidence N) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      refine le_trans ?_ (Article169.Incidence75.bound hp (show b N p ≤ 11 by omega))
      unfold A77N16.incidence
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := sum_le_sum (s := off N p) fun q hq =>
        (Article169.A77N16.w_max (mem_filter.mp hq).1).2.trans (show (0.6142:ℝ) ≤ 1 by norm_num)
      simpa only [sum_const,nsmul_eq_mul,mul_one,← BQ01.card hp] using h
    · simp [A77N16.incidence,(mem_filter.mp hp).2]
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
  have hv := sum_le_sum (s := rows N) fun p hp => levy t hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  have hs := A76N16.single_refund hn
  unfold R70A15.outside at hs
  unfold rows at hv
  unfold excess free singles draw rows
  simp only [sum_sub_distrib,sum_add_distrib]
  cases t <;> norm_num [side,third,fourth] at hv ⊢ <;>
    linarith only [hw,h3,h04,h05,ht,h4,hv,hs]

#print axioms aggregate

section Low
open private Article169.A76N15.localCount Article169.A76N15.extra_eq from A76N15
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.B76N15.lc_le from B76N15
open private Article169.A76N16.pair11 from A76N16
open private Article169.A81N18.Reserve.claim Article169.A81N18.Reserve.claim_small from A81N18
local notation "lc" => Article169.A76N15.localCount
local notation "piece" => Article169.A81N18.Reserve.claim

private theorem one_price (hn : threshold ≤ N) (hp : p ∈ single N) :
    (0.106/0.04122) * piece N p ≤ 0.106 * ((countAt N p 1).choose 2:ℝ) := by
  have h := Article169.B76N15.lc_le hn p
  rw [Article169.A76N16.pair11] at h
  change _ ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) at h
  have hk : countAt N p 0 = 1 := (mem_filter.mp hp).2
  norm_num [Article169.A81N18.Reserve.claim,hk] at h ⊢
  linarith only [(Nat.cast_le (α:=ℝ)).mpr h]

private theorem many_price (hn : threshold ≤ N) (hp : p ∈ rows N) :
    (0.106/0.04122) * piece N p ≤ R66A11.slack N p + deposit N p + anchor N p -
      demand true (start N p).card (sideSet N p).card := by
  have hv := (mem_sdiff.mp (row_sub hp)).1
  have h := Article169.B76N15.lc_le hn p
  rw [Article169.A76N16.pair11] at h
  change _ ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) at h
  have he : (start N p).card = countAt N p 0 := rfl
  have hs : countAt N p 1 ≤ (sideSet N p).card := by
    rw [Article169.B76N16.js hv,Article169.BQ16.side_eq hv]
    omega
  have hc : countAt N p 0 ≠ 1 := fun ha =>
    (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,ha⟩)
  by_cases hk : countAt N p 0 = 2 ∨ countAt N p 0 = 3
  · have hb := (Article169.B76N16.bounds hn hv).1
    have hv7 : countAt N p 1 ≤ 7 := by omega
    have hv' : (countAt N p 1).choose 2 ≤ 3 * (sideSet N p).card := by
      refine le_trans ?_ (Nat.mul_le_mul_left 3 hs)
      interval_cases (countAt N p 1) <;> decide
    have hy := (Nat.cast_le (α:=ℝ)).mpr hv'
    push_cast at hy
    have hr := revenue hp
    unfold anchor
    rcases hk with hk|hk <;>
      norm_num [he,hk,demand,third,side,fourth,Nat.choose,Article169.A81N18.Reserve.claim] at hr ⊢ <;>
      rw [hk] at h <;> push_cast at h <;>
      linarith only [h,hy,hr,Nat.cast_nonneg (α:=ℝ) (sideSet N p).card]
  refine le_trans ?_ (excess_row true hn hp)
  unfold Article169.A81N18.Reserve.claim
  by_cases hz : countAt N p 0 = 0
  · rw [hz] at h ⊢
    push_cast at h ⊢
    linarith only [h]
  have h4 : (4:ℝ) ≤ countAt N p 0 := by exact_mod_cast (show 4 ≤ countAt N p 0 by omega)
  linarith only [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℝ) (lc N p))]

/-- Pay the 011 lower bound from the single-pair terms and the
remaining slack in rows with two or three anchors. -/
theorem low_price (hn : threshold ≤ N) (he : Even N) :
    0.00000038721784624599 * H N ≤
      0.106 * Next75A15.singlePairs N + excess true N +
      0.106 * A81N18.Reserve.third N + 0.070666666666668 * A81N18.Reserve.spare N := by
  have eq : 0.01374 * (3 * A76N15.raw N - A76N15.extra N (J12a.band N 0)) =
      ∑ p ∈ V20.survivors N, piece N p := by
    have ha : A76N15.raw N = ∑ p ∈ V20.survivors N, (lc N p:ℝ) := by
      simp only [A76N15.raw,A76N15.actual,← Prime55.count_eq,S14.count,Article169.A76N15.localCount,← sum_boole]
      rw [sum_comm]
    rw [ha,Article169.A76N15.extra_eq hn (A76N15.low_sub hn) (Subset.refl _),mul_sum,← sum_sub_distrib,mul_sum]
    rfl
  have h1 := sum_le_sum (s:=single N) fun p hp => one_price hn hp
  have h2 := sum_le_sum (s:=rows N) fun p hp => many_price hn hp
  have h3 : (∑ p ∈ V20.survivors N \ Base57.clean N, piece N p) ≤
      ∑ _p ∈ V20.survivors N \ Base57.clean N, (605:ℝ) :=
    sum_le_sum fun p hp => Article169.A81N18.Reserve.claim_small hn (mem_sdiff.mp hp).1
  rw [← mul_sum,← mul_sum,← Next75A15.singlePairs] at h1
  rw [← mul_sum,← excess,rows,
    sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at h2
  rw [sum_sdiff_eq_sub (show Base57.clean N ⊆ V20.survivors N from inter_subset_left),
    sum_const,nsmul_eq_mul] at h3
  linarith only [h1,h2,h3,eq,A81N18.Reserve.narrow hn he,BN09.exceptional_card hn,
    A81N18.Reserve.spare_nn N,P13.hpos (above hn)]
#print axioms low_price
end Low
end Rows

section Joint
open private Article169.A77N16.loss Article169.A77N16.loss_nn Article169.A77N16.shared
  Article169.A77N16.shared_nn Article169.A77N16.exact0 from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.R71A12.family from R71A12
open private Article169.A76N13.family from A76N13

def common (N : ℕ) := carry N + A78N03.credit N 0.222 + A79N08.choice N + shortfall N +
    (Window79.extra N - draw N) + A80N13.uplift N + A81N20.recovered N +
    singles N + free N

def cost (N : ℕ) := A81N14.signed N + A79N08.higher N - A80N19.offGain80 N

def baseErr (N : ℕ) := 2.00000000000002 * A79N16.fee N 1 +
    3.00000000000003 * A79N16.fee N 2 + 1.00000000000001 * A79N16.fee N 3 +
    1.00000000000001 * totalErr N - R70A12.markedErr N

set_option maxHeartbeats 4000000 in
private theorem weighted (t : Bool) (hn : threshold ≤ N) (he : Even N) :
    0.1834381896396816777 * H N + 6.1664479460155414766 * (H N / Real.log N) +
    third t * Base58.triples N - fourth t * Quartic70.fourth N +
    (side t / 0.6142) * A77N16.mixed N +
    side t * (Side75A13.missed003 N + Next75A02.missed004 N + A76N13.missed005 N)
    - baseErr N - cost N + common N + excess t N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have ha := aggregate t hn
  unfold baseErr cost common A79N08.higher
  cases t <;> norm_num [third,fourth,side] at ha ⊢ <;>
    linarith only [ha,A81N20.balance hn he,A79N04.book hn,Balance78.separate hn,
      before hn he,A80N19.off_diagonal hn he,hp,hh]

private theorem mixed_price (hn : threshold ≤ N) (he : Even N) :
    0.01453528832489872806939171458 * (H N + 0.99999999999 * (H N / Real.log N)) ≤
      (1/0.6142) * A77N16.mixed N +
      (Side75A13.missed003 N + Next75A02.missed004 N + A76N13.missed005 N) +
      Article169.A77N16.shared N := by
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Article169.A77N16.shared
  linarith only [Article169.A78N16.mixed_exact hn he,h3,h4,h5,hp,hh]

/-- Joint pure and mixed estimate. The shared third-order error is
charged at two, with its unspent mixed part returned explicitly. -/
theorem sharp (hn : threshold ≤ N) (he : Even N) :
    0.1987382602601992547 * H N + 6.1871861923367841119 * (H N / Real.log N) -
      (baseErr N + 2.00000000000002 * A79N16.fee N 3 + 3.00000000000003 * A79N18.fourthBudget N)
      - cost N + common N + excess true N + 1.6052 * Article169.A77N16.shared N +
      2 * A81N18.Reserve.third N < (D b170 N:ℝ) := by
  have h := weighted true hn he
  norm_num [third,side,fourth] at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  linarith only [h,mixed_price hn he,Article169.A77N16.exact0 hn he,
    A81N18.Reserve.third_joint hn he,A81N18.Reserve.fourth_sharp hn he,hp,hh]

/-- An alternative without any quartic budget. -/
theorem no_four (hn : threshold ≤ N) (he : Even N) :
    0.1909938571163674761 * H N + 6.174003613492151718 * (H N / Real.log N) -
      (baseErr N + 0.4219400000000042194 * A79N16.fee N 3)
      - cost N + common N + excess false N +
      0.23225 * Article169.A77N16.loss N (Triple67.window N) +
      0.42194 * A81N18.Reserve.third N < (D b170 N:ℝ) := by
  have h := weighted false hn he
  norm_num [third,side,fourth] at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  linarith only [h,mixed_price hn he,Article169.A77N16.exact0 hn he,
    A81N18.Reserve.third_joint hn he,hp,hh]

#print axioms sharp
#print axioms no_four

theorem common_ge (hn : threshold ≤ N) (he : Even N) :
    0.106 * Next75A15.singlePairs N ≤ common N := by
  have hr := rent_nn N
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  unfold rent at hr
  unfold common carry Window79.extra singles
  linarith only [A79N16.orient_nn N,A79N08.early_nn N,hb,hs,A78N03.credit_nonneg N 0.222,
    A79N08.choice_nonneg N,A79N13.returned_nonneg N,A79N13.anchorErr_nonneg N,
    A79N13.gain_nonneg N,hr,A79N04.Estimate.fee_nonneg N,A80N13.uplift_nonneg hn he,
    A81N20.recovered_nonneg N,Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,free_nn N]

theorem common_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ common N :=
  le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.106) (show 0 ≤ Next75A15.singlePairs N from sum_nonneg fun _ _ => Nat.cast_nonneg _)) (common_ge hn he)

/-- Separate the positive active rows from the signed higher contribution.
Only the first summand is a residual on ranks three and four. -/
def remaining (N : ℕ) := A81N14.residual N + A79N08.higher N - A80N19.offGain80 N

def refund (N : ℕ) := A81N14.returned N + common N + excess true N +
    1.6052 * Article169.A77N16.shared N + A79N16.fee N 1 + 3 * A81N18.Reserve.spare N +
    2 * A81N18.Reserve.third N

theorem refund_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ refund N := by
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  unfold refund
  linarith only [ht,common_nn hn he,excess_nn true hn,Article169.A77N16.shared_nn N,
    fee_nn N 1,A81N18.Reserve.spare_nn N,A81N18.Reserve.third_nn N]

private theorem grouped (N : ℕ) :
    baseErr N + 2.00000000000002 * A79N16.fee N 3 + 3.00000000000003 * A79N18.fourthBudget N +
      A79N16.fee N 1 + 3 * A81N18.Reserve.spare N ≤ 3.00000000000004 * totalErr N := by
  have hs := A81N18.Reserve.spare_nn N
  unfold A81N18.Reserve.spare at hs
  unfold baseErr A81N18.Reserve.spare
  linarith only [A79N16.split_marked N,R70A12.marked_le N,hs,fee_nn N 1]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.1987382602601992547 * H N + 6.1871861923367841119 * (H N / Real.log N) -
      3.00000000000004 * totalErr N - remaining N + refund N < (D b170 N:ℝ) := by
  have h := sharp hn he
  unfold cost at h
  unfold remaining refund
  linarith only [h,grouped N,A81N14.signed_eq N]

/-- Net refund after the 011 contribution has been cashed once. -/
def kept (N : ℕ) := refund N - (0.106 * Next75A15.singlePairs N + excess true N +
      0.106 * A81N18.Reserve.third N + 0.070666666666668 * A81N18.Reserve.spare N)

theorem kept_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ kept N := by
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  unfold kept refund
  linarith only [ht,common_ge hn he,Article169.A77N16.shared_nn N,
    fee_nn N 1,A81N18.Reserve.spare_nn N,A81N18.Reserve.third_nn N]

theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.19873864747804550069 * H N + 6.1871861923367841119 * (H N / Real.log N) -
      3.00000000000004 * totalErr N - remaining N + kept N < (D b170 N:ℝ) := by
  unfold kept
  linarith only [effective hn he,low_price hn he]

#print axioms kept_nn
#print axioms improved
#print axioms common_nn
#print axioms refund_nn
#print axioms effective

end Joint
end Article169.B81N14
