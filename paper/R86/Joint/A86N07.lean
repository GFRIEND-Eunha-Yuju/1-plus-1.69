import A85N04
import Close85
import A85N07
import A85N01

/-! Corrected short charges. The signed progression error is removed
before measuring any of the four layers. The measured cubic and quartic
returns are retained on both the .222 and .22808 cuts. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.A86N07
open Finset Real Sift Charge55
open A85N12 (Account)
open A85N15 (pairs)
open A85N07 (owed unused negative)
open A81N18 (fresh singleBack)
open A81N18.Reserve (third)
open private Article169.A85N15.single_le from A85N15
open private Article169.A77N16.shared Article169.A77N16.loss Article169.A77N16.loss_nn
  Article169.A77N16.shared_nn Article169.A77N16.exact0 from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.A76N13.family from A76N13
open private Article169.R71A12.family from R71A12
open private Article169.A81N18.aggregate from A81N18
open private Article169.B81N14.mixed_price from B81N14
variable {N : ℕ}

def f (a : Account N) (k : ℕ) := 1.00000000000001 * A85N12.fee a k

/-- Use the same response for the root and all four layers. -/
theorem schedule (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    A85N15.Schedule N (f a) := by
  have hp := P13.hpos (above hn)
  refine ⟨fun k => mul_nonneg (by norm_num) (A85N12.fee_nn a hn k),?_,?_,?_⟩
  · unfold f
    linarith only [A85N12.split_fee a,hp]
  · have hr := A85N12.root a hn he
    unfold A85N12.full at hr
    unfold f A85N12.fee
    linarith only [hr,a.cost,A85N12.split_marked a,A85N12.split_net a,hp]
  intro k s c D hl hc hs hk hu up
  exact A85N12.flagged a hn he hl hc hs hk hu up

def shared (N : ℕ) := Article169.A77N16.shared N
def loss0 (N : ℕ) := Article169.A77N16.loss N (Triple67.window N)
def triples (N : ℕ) := max (A85N15.triples N) (shared N + loss0 N + third N)
def main3 (N : ℕ) := 0.00749985724539 * (H N + 0.99999999999 * (H N / log N))
def main4 (N : ℕ) := 0.0018127252336441469372391 * H N

theorem prices (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    A78N17.singleCost N ≤ f a 1 ∧ pairs N ≤ f a 2 ∧ triples N ≤ f a 3 ∧
    Quartic70.fourth N ≤ main4 N + f a 4 := by
  have hs := schedule a hn he
  exact ⟨Article169.A85N15.single_le hn hs,A85N15.pairs_le hn hs,
    max_le (A85N15.triples_le hn hs) (A85N12.lower_error a hn he),A85N12.quartic a hn he⟩

/-- The third and fourth returns below are expressed solely in measured
counts and losses. No choice of conductor occurs in these definitions. -/
def cubic (N : ℕ) := 3 * (Base58.triples N + triples N - main3 N - shared N - third N)
def quartic (N : ℕ) := 4 * max 0 (main4 N - Quartic70.fourth N)
def layers (N : ℕ) := 3 * A78N17.singleCost N + 2 * pairs N + triples N

theorem returns_nn (hn : threshold ≤ N) (he : Even N) :
    0 ≤ layers N ∧ 0 ≤ cubic N ∧ 0 ≤ quartic N := by
  have ht : shared N + loss0 N + third N ≤ triples N := le_max_right _ _
  have hs : 0 ≤ A78N17.singleCost N := sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 ≤ pairs N := (A79N16.orient_nn N).trans (le_max_left _ _)
  have hh : 0 ≤ shared N := Article169.A77N16.shared_nn N
  have hl : 0 ≤ loss0 N := Article169.A77N16.loss_nn N _
  refine ⟨?_,?_,mul_nonneg (by norm_num) (le_max_left _ _)⟩
  · unfold layers
    linarith only [hs,hp,ht,hh,hl,A81N18.Reserve.third_nn N]
  have h0 : main3 N - loss0 N ≤ Base58.triples N := Article169.A77N16.exact0 hn he
  unfold cubic
  linarith only [ht,h0]

/-- Charge actual third and fourth moments, keeping all unspent
multiplicities on the first three layers. -/
theorem account (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    3 * main3 N - 4 * main4 N + layers N + cubic N + quartic N + 3 * (f a 3 - triples N) +
      3 * shared N + 3 * third N - 0.00074400009651200745 * H N ≤
      3 * Base58.triples N - 4 * Quartic70.fourth N - f a 1 - 2 * f a 2 := by
  obtain ⟨hs,hp,ht,hq⟩ := prices a hn he
  have hu : max 0 (main4 N - Quartic70.fourth N) ≤ main4 N - Quartic70.fourth N + f a 4 :=
    max_le (by linarith only [hq]) (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (A85N12.fee_nn a hn 4)))
  have hb : f a 1 + f a 2 + f a 3 + f a 4 ≤ 0.000186000024128001862 * H N := by
    unfold f
    linarith only [A85N12.split_fee a,P13.hpos (above hn)]
  unfold cubic quartic layers
  linarith only [hb,hs,hp,ht,hu,P13.hpos (above hn)]

#print axioms schedule
#print axioms returns_nn
#print axioms account

open private Article169.A85N12.short_raw from A85N12
open private Article169.A81N16.paid Article169.A81N16.buffer Article169.A81N16.strip_data
  Article169.A81N16.qsmall from A81N16
open private Article169.A79N08.early_price from A79N08
open A79N16 (orient)
open A79N08 (early shortChoice)
open Window78 (shortNet)

/-- Only the .1953125 to .216 strip has a double price. Preserve the
difference between its error and all oriented pairs. -/
def stripGain (N : ℕ) :=
  0.5325 * (orient N - B76N08.error N) + 0.092 * early N - 0.16123 * orient N

theorem strip_price (hn : threshold ≤ N) :
    Article169.A81N16.paid N + (41/1698) * Anchor57.loss N 1 + stripGain N ≤
      1.284 * orient N + Article169.A81N16.buffer N := by
  unfold Article169.A81N16.paid stripGain Article169.A81N16.buffer
  linarith only [Article169.A81N16.strip_data hn,Article169.A79N08.early_price N,
    A79N08.early_nn N,A79N08.err_nn N 0.216 0.22975,A79N16.orient_nn N,
    show 0 ≤ B76N08.error N from sum_nonneg fun _ _ => abs_nonneg _]

def credit (N : ℕ) := shortChoice N + A81N16.kept N + A81N14.saved N +
    fresh N + singleBack N + shared N + 3 * third N + cubic N + quartic N +
    (layers N - 0.00003 * triples N + stripGain N)

theorem credit_lower (hn : threshold ≤ N) (he : Even N) :
    shortChoice N + A81N16.kept N + A81N14.saved N + fresh N + singleBack N +
      shared N + 3 * third N + 3 * A78N17.singleCost N + 1.83877 * pairs N +
      0.99997 * triples N + 0.092 * early N ≤ credit N := by
  have h : orient N ≤ pairs N := le_max_left _ _
  unfold credit stripGain layers
  linarith only [h,Article169.A81N16.strip_data hn,A79N08.early_nn N,
    A79N08.err_nn N 0.216 0.22975,(returns_nn hn he).2.1,(returns_nn hn he).2.2]

private theorem priced (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    0.00243795465938234 * H N + 0.63745000412080076 * (H N / log N) -
      shortNet N + shortChoice N + A81N16.kept N + A81N14.saved N + fresh N +
      singleBack N + stripGain N - 2 * shared N - 0.00003 * f a 3 +
      3 * (Base58.triples N - main3 N) - 4 * (Quartic70.fourth N - main4 N) -
      f a 1 - 2 * f a 2 < ((Band59.short N).card:ℝ) := by
  have ha := Article169.A85N12.short_raw a hn he
  unfold Finish67.charge at ha
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  have ht := A85N15.lower011 hn he (schedule a hn he)
  unfold f at ht
  unfold f shared main3 main4 A81N16.kept shortNet Window78.shortCredit A78N16.saved
    Article169.A77N16.shared
  have hm := A85N07.remaining hn he
  unfold Rank75.credit at hm
  linarith only [ha,ht,Article169.A81N18.aggregate hn,hm,strip_price hn,
    Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),
    Article169.A77N16.loss_nn N (Article169.R71A12.family N),Article169.A81N16.qsmall hn,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- No raw total-error term or exceptional-zero alternative remains. -/
theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00169395456287033255 * H N + 0.63745000412080076 * (H N / log N) +
      credit N - shortNet N < ((Band59.short N).card:ℝ) := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  unfold credit
  linarith only [priced a hn he,account a hn he,(prices a hn he).2.2.1]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.00169051530487033255 * H N + 0.63745000412080076 * (H N / log N) +
      credit N - shortNet N < (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N := by
  have hc : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) := Nat.cast_le.mpr
    (Band59.lower_count hn (show Band59.index ≤ b170 by norm_num [Band59.index,b170]))
  linarith only [hc,short hn he]

#print axioms credit_lower
#print axioms short
#print axioms margin

/-- Eliminate the projected short bill and the entire middle strip. -/
def receipts (N : ℕ) := negative N + unused N + (A85N07.legacy N - A78N16.rebate N) +
  0.319209514 * A81N01.two N + A85N07.highReturn N + shortChoice N +
    fresh N + singleBack N + shared N + 3 * third N + cubic N + quartic N +
    (layers N - 0.00003 * triples N + stripGain N)

theorem geometric (hn : threshold ≤ N) (he : Even N) :
    0.00169051530487033255 * H N + 0.63745000412080076 * (H N / log N) +
      receipts N - owed N - A85N07.load N <
        (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N := by
  have h := margin hn he
  unfold credit at h
  unfold receipts
  linarith only [h,A85N07.exact_net hn,A85N07.multi_price hn]

#print axioms geometric

section Mixed
open Anchor57 Base59
open Base60 (b off)
open B81N14 (rows demand anchor deposit draw)
open private Article169.B76N16.fee Article169.B76N16.paid Article169.B76N16.sides
  Article169.B76N16.bounds Article169.B76N16.js Article169.B76N16.sizes
  Article169.B76N16.Y from B76N16
open private Article169.A77N16.W Article169.A77N16.w_max Article169.A77N16.side_bounds from A77N16
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.B81N14.combine Article169.B81N14.excess_row from B81N14
open private Article169.A76N16.sides from A76N16
open private Article169.Incidence75.item Article169.Incidence75.kept
  Article169.Incidence75.cap Article169.Incidence75.bound from Incidence75
open private Article169.R70A15.budget from R70A15
local notation "sideSet" => Article169.B76N16.sides
local notation "item" => Article169.Incidence75.item
local notation "W" => Article169.A77N16.W
local notation "unitPay" => Article169.B76N16.fee
variable {p q r : ℕ}

/-- Simultaneous lower envelope of the actual cofactor payment and the
residue. The intersection is at cap = pay + 589/6000. -/
private theorem meet (hr : r ∈ start N p) {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hvq : u * (589/6000) ≤ (1-u) * (0.2945 - V04.size N q)) :
    u ≤ unitPay N r q + Panel74.residue N (r,q) := by
  have hl := (BM19.start_size hr).1
  unfold ordinary at hl
  have hd : 0 < 0.178 + V04.size N r := by linarith only [hl]
  have he : unitPay N r q + R70A01.fee N (r,q) = 1 := by
    unfold Article169.B76N16.fee R70A01.fee BN11.price
    dsimp only
    rw [← add_div,add_sub_cancel,div_self hd.ne']
  have hx : R70A04.price N (r,q) ≤ (589/6000) / (0.178 + V04.size N r) := by
    unfold R70A04.price R70A04.share R66A12.high
    dsimp only
    exact div_le_div_of_nonneg_right (max_le (by norm_num)
      (by linarith only [le_max_left (0:ℝ) (V04.size N q - 0.2945)])) hd.le
  have hl' : R70A01.fee N (r,q) - R70A04.price N (r,q) ≤ Panel74.residue N (r,q) :=
    le_max_right _ _
  rcases le_total (0.178 + V04.size N r) (0.2945 - V04.size N q + 589/6000) with ha|ha
  · refine le_add_of_le_of_nonneg ?_ (le_max_left _ _)
    unfold Article169.B76N16.fee
    rw [le_div_iff₀ hd]
    exact le_trans (by unfold Base57.y; linarith only [hvq,mul_le_mul_of_nonneg_left ha hu]) (le_max_right _ _)
  have hb : (589/6000)/(0.178 + V04.size N r) ≤ 1-u := by
    rw [div_le_iff₀ hd]
    linarith only [hvq,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hv)]
  linarith only [hb,hx,he,hl']
/-- For label one use the intersection estimate up to .1195. On
label two the linear weight falls below the fixed floor at .127. -/
theorem mixed_unit (hr : r ∈ start N p) (hq : q ∈ off N p) :
    1.04 * W N q ≤ unitPay N r q + Panel74.residue N (r,q) := by
  have hother := (mem_filter.mp hq).1
  have hw := (Article169.A77N16.w_max hother).2
  have hs : q ∈ sideSet N p := mem_union_left _ (mem_union_left _ hq)
  by_cases ha : V04.size N q ≤ 0.1195
  · exact le_trans (by linarith only [hw])
      (meet (q := q) (u := 0.6388) hr (by norm_num) (by norm_num) (by linarith only [ha]))
  have h2 : Tables.level N q = 2 := by
    rw [Article169.BQ01.other_eq] at hother
    rcases mem_union.mp hother with h|h
    · have hu := (mem_filter.mp h).2
      have hlt := lt_of_not_ge (fun hh => (show Tables.level N q < 2 by omega).not_ge
        ((V18.le_level_iff (N := N) (q := q) (j := 2) (by decide) (by decide)).mpr hh))
      change V04.size N q < ((239/2000:ℚ):ℝ) at hlt
      norm_num at hlt
      linarith only [hlt,ha]
    exact (mem_filter.mp h).2
  unfold Article169.A77N16.W
  rw [h2]
  norm_num [A77N16.weight]
  by_cases hb : V04.size N q ≤ 0.125
  · linarith only [ha,meet (q := q) (u := 0.6325) hr (by norm_num) (by norm_num)
      (by linarith only [hb])]
  by_cases hc : V04.size N q ≤ 0.127
  · linarith only [hb,meet (q := q) (u := 0.6303) hr (by norm_num) (by norm_num)
      (by linarith only [hc])]
  linarith only [hc,Article169.B81N14.combine hr hs]

private theorem four_anchor (hp : p ∈ rows N) (hr : r ∈ start N p) :
    1.04 * (∑ q ∈ off N p, W N q) +
      0.629604757 * ((BQ16.countAt N p 3:ℝ) + BQ16.countAt N p 4 + BQ16.countAt N p 5) ≤
      (∑ q ∈ sideSet N p, unitPay N r q) + ∑ q ∈ sideSet N p, Panel74.residue N (r,q) := by
  have hv := (mem_inter.mp (mem_sdiff.mp hp).1).1
  have hsub : off N p ⊆ sideSet N p := fun _ h => mem_union_left _ (mem_union_left _ h)
  have hside := sum_le_sum (s := sideSet N p \ off N p) fun _ hq =>
    Article169.B81N14.combine hr (mem_sdiff.mp hq).1
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),
    Article169.B76N16.js hv,BQ01.card hv] at hside
  push_cast at hside
  have hlow := sum_le_sum (s := off N p) fun _ hq => mixed_unit hr hq
  rw [← mul_sum] at hlow
  rw [← sum_add_distrib,← sum_sdiff hsub]
  linarith only [hside,hlow]

theorem four (hp : p ∈ rows N) (hk : (start N p).card = 4) :
    8 + (52/75) * A77N16.incidence N p + 0.4197365 * (item N p 3 + item N p 4 + item N p 5) ≤
      R66A11.slack N p + deposit N p := by
  have h := sum_le_sum (s := start N p) fun r hr =>
    sub_le_sub_left (Article169.B76N16.paid hr) (1:ℝ)
  rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,hk] at h
  have hf := sum_le_sum (s := start N p) fun r hr => four_anchor hp hr
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,hk] at hf
  have hi : 0 ≤ (if p ∈ BQ19.positive N then (1:ℝ) else 0) := by split <;> norm_num
  unfold R66A11.slack deposit A77N16.incidence Article169.Incidence75.item
  norm_num [hk,Nat.choose] at hf h ⊢
  linarith only [h,hf,hi,Nat.cast_nonneg (α := ℝ) (BQ16.countAt N p 3),
    Nat.cast_nonneg (α := ℝ) (BQ16.countAt N p 4),Nat.cast_nonneg (α := ℝ) (BQ16.countAt N p 5)]

#print axioms mixed_unit
#print axioms four

/-- In the dense corner the five denominators cannot all attain their
upper bound while the five side payments attain their lower bound. -/
theorem five (hn : threshold ≤ N) (hp : p ∈ rows N)
    (hk : (start N p).card = 5) (hj : (sideSet N p).card = 5) :
    31.295 ≤ R66A11.slack N p + deposit N p := by
  have hv := (mem_inter.mp (mem_sdiff.mp hp).1).1
  have hs := Article169.B76N16.sizes hn hv
  have h0 := sum_le_sum (s := start N p) fun r hr => (BM19.start_size hr).1
  have h1 := sum_le_sum (s := sideSet N p) fun q _ =>
    (le_max_right (0:ℝ) (0.2945 - V04.size N q))
  rw [sum_const,nsmul_eq_mul,hk] at h0
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hj] at h1
  unfold ordinary at h0
  unfold Article169.B76N16.Y at hs
  push_cast at h0 h1
  have hm : 0.4725 + (∑ r ∈ start N p, V04.size N r) ≤
      ∑ q ∈ sideSet N p, Base57.pay N q := by
    unfold Base57.pay Base57.y
    linarith only [hs,h1]
  have hd (r : ℕ) (hr : r ∈ start N p) : 0 < 0.178 + V04.size N r := by
    have h := (BM19.start_size hr).1
    unfold ordinary at h
    linarith only [h]
  have htot : 16.295 ≤ ∑ r ∈ start N p, ∑ q ∈ sideSet N p, unitPay N r q := by
    by_cases ha : 0.45 ≤ ∑ r ∈ start N p, V04.size N r
    · have hf (r : ℕ) (hr : r ∈ start N p) : 3.259 ≤ ∑ q ∈ sideSet N p, unitPay N r q := by
        unfold Article169.B76N16.fee
        rw [← sum_div,le_div_iff₀ (hd r hr)]
        linarith only [hm,ha,(BM19.start_size hr).2]
      refine le_trans ?_ (sum_le_sum hf)
      rw [sum_const,nsmul_eq_mul,hk]
      norm_num
    have hf (r : ℕ) (hr : r ∈ start N p) :
        4.5 - 12.5 * V04.size N r ≤ ∑ q ∈ sideSet N p, unitPay N r q := by
      unfold Article169.B76N16.fee
      rw [← sum_div,le_div_iff₀ (hd r hr)]
      linarith only [hm,h0,sq_nonneg (V04.size N r - 0.091)]
    refine le_trans ?_ (sum_le_sum hf)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hk,← mul_sum]
    push_cast
    linarith only [ha]
  have h := sum_le_sum (s := start N p) fun r hr =>
    sub_le_sub_left (Article169.B76N16.paid hr) (1:ℝ)
  rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,hk] at h
  push_cast at h
  have hi : 0 ≤ (if p ∈ BQ19.positive N then (1:ℝ) else 0) := by split <;> norm_num
  have hdep : 0 ≤ deposit N p := sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_left _ _
  unfold R66A11.slack
  linarith only [h,htot,hi,hdep]


/-- Guaranteed residual at a given multiplicity, in addition to the
new mixed charge. -/
def back (k j : ℕ) : ℝ :=
  if k = 2 then 0.83336*j else if k = 3 then 0.61127*j else
  if k = 5 then 0.0005*j else if 6 ≤ k then 13 else 0

private theorem tariff {k j : ℕ} (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148)
    (h4 : k ≠ 4) (h5 : ¬ (k = 5 ∧ j = 5)) :
    3 * (k.choose 3:ℝ) - 4 * (k.choose 4:ℝ) +
      (52/75) * 0.6142 * (k.choose 2:ℝ) * j + back k j ≤
      (k:ℝ)*(k-2:ℝ) + 0.629604757*k*j := by
  have hu : k ≤ 11 := by omega
  have hj : j ≤ (if k = 5 then 4 else (1148-100*k)/120) := by split <;> omega
  have h0 := Nat.cast_nonneg (α := ℝ) j
  interval_cases k <;> try contradiction
  all_goals norm_num [Nat.choose,back] at hj ⊢
  all_goals
    first
    | (have hh := (Nat.cast_le (α:=ℝ)).mpr hj; push_cast at hh; linarith only [hh,h0])
    | (have hh : (j:ℝ) ≤ 0 := by simp [hj]
       linarith only [hh,h0])

def remAt (N p : ℕ) := R66A11.slack N p + deposit N p -
  (3 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) +
    (52/75) * A77N16.incidence N p +
    0.4197365 * (item N p 3 + item N p 4 + item N p 5))

theorem remain_row (hn : threshold ≤ N) (hp : p ∈ rows N) :
    back (start N p).card (sideSet N p).card ≤ remAt N p := by
  have hv := (mem_inter.mp (mem_sdiff.mp hp).1).1
  have hw : A77N16.incidence N p ≤ ((start N p).card.choose 2:ℝ) * ((b N p:ℝ)*0.6142) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := sum_le_sum (s := off N p) fun q hq =>
      (Article169.A77N16.w_max (mem_filter.mp hq).1).2
    simpa only [sum_const,nsmul_eq_mul,← BQ01.card hv] using h
  have hw' : (52/75) * A77N16.incidence N p +
      0.4197365 * (item N p 3 + item N p 4 + item N p 5) ≤
      (52/75) * 0.6142 * ((start N p).card.choose 2:ℝ) * (sideSet N p).card := by
    rw [Article169.B76N16.js hv]
    unfold Article169.Incidence75.item
    push_cast
    have h (i : ℕ) := mul_nonneg (Nat.cast_nonneg (α:=ℝ) ((start N p).card.choose 2))
      (Nat.cast_nonneg (α:=ℝ) (BQ16.countAt N p i))
    linarith only [hw,h 3,h 4,h 5]
  unfold remAt
  by_cases h4 : (start N p).card = 4
  · norm_num [h4,back,Nat.choose]
    linarith only [four hp h4]
  by_cases h5 : (start N p).card = 5 ∧ (sideSet N p).card = 5
  · have h := five hn hp h5.1 h5.2
    norm_num [h5.1,h5.2,back,Nat.choose] at hw' ⊢
    linarith only [h,hw']
  by_cases hk : 2 ≤ (start N p).card
  · linarith only [hw',tariff hk (Article169.B76N16.bounds hn hv).1 h4 h5,B81N14.revenue hp]
  have hne : (start N p).card ≠ 1 :=
    fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  have hz : (start N p).card = 0 := by omega
  have he := Article169.B81N14.excess_row true hn hp
  norm_num [hz,back,demand,anchor,Nat.choose] at he hw' ⊢
  linarith only [he,hw']

def reserve (N : ℕ) := ∑ p ∈ rows N, remAt N p
theorem reserve_floor (hn : threshold ≤ N) :
    (∑ p ∈ rows N, back (start N p).card (sideSet N p).card) ≤ reserve N :=
  sum_le_sum fun _ hp => remain_row hn hp
theorem reserve_nn (hn : threshold ≤ N) : 0 ≤ reserve N := by
  refine le_trans (sum_nonneg fun p _ => ?_) (reserve_floor hn)
  unfold back
  split_ifs <;> positivity

#print axioms five
#print axioms reserve_floor

private theorem levy (N p : ℕ) :
    2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) +
    (52/75) * A77N16.incidence N p +
    0.4197365 * (item N p 3 + item N p 4 + item N p 5) + remAt N p =
    Recovery67.extra N p + deposit N p := by
  unfold remAt Recovery67.extra
  ring

/-- The mixed price is 52/75 for the two early labels and .4197365
for labels three to five. The extra fourth draw is no longer required. -/
theorem aggregate (hn : threshold ≤ N) :
    2.4 * (Base58.triples N - 330 * (H N / 10^150)) - 4 * Quartic70.fourth N +
      (52/75) * (A77N16.mixed N - 1210 * (H N / 10^150)) +
      0.4197365 * (Side75A13.missed003 N + Next75A02.missed004 N + A76N13.missed005 N -
        3630 * (H N / 10^150)) + reserve N + B81N14.free N + B81N14.singles N ≤
      Finish67.spill N + A81N14.unused N := by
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
  have hv := sum_le_sum (s := rows N) fun p _ => (levy N p).le
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  have hs := A76N16.single_refund hn
  unfold R70A15.outside at hs
  unfold rows at hv
  unfold reserve B81N14.free B81N14.singles rows
  linarith only [hw,h3,h04,h05,ht,h4,hv,hs]

theorem mixed_bound (hn : threshold ≤ N) (he : Even N) :
    0.00618733106933524936 * (H N + 0.99999999999 * (H N / log N)) ≤
      (52/75) * A77N16.mixed N +
      0.4197365 * (Side75A13.missed003 N + Next75A02.missed004 N + A76N13.missed005 N) +
      0.425845333333334 * shared N := by
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold shared Article169.A77N16.shared
  linarith only [Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),
    Article169.A77N16.loss_nn N (Article169.R71A12.family N),P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]
end Mixed

def paid (N : ℕ) := A81N14.returned N + B81N14.carry N + A78N03.credit N 0.222 +
  A79N08.choice N + A81N14.shortfall N + B81N14.free N + B81N14.singles N

def retained (N : ℕ) := layers N + cubic N + quartic N + reserve N +
    2.574154666666666 * shared N + 3 * third N

def limit (N : ℕ) := 0.08354755217601065 * H N + 0.63472058015193838 * (H N / log N) +
    paid N + retained N

theorem island (hn : threshold ≤ N) (he : Even N) :
    limit N < A81N14.residual N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hc : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) := Nat.cast_le.mpr
    (Band59.lower_count hn (show Band59.index ≤ b170 by norm_num [Band59.index,b170]))
  have h := account a hn he
  have ht := (prices a hn he).2.2.1
  unfold main3 main4 f at h
  unfold f at ht
  unfold limit paid retained
  linarith only [hc,h,ht,aggregate hn,mixed_bound hn he,A85N12.before a hn he,
    A81N14.signed_eq N,P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem retained_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retained N := by
  obtain ⟨a,b,c⟩ := returns_nn hn he
  have h : 0 ≤ shared N := Article169.A77N16.shared_nn N
  unfold retained
  linarith only [a,b,c,reserve_nn hn,h,A81N18.Reserve.third_nn N]

theorem trimmed (hn : threshold ≤ N) (he : Even N) :
    0.00696336584258865 * H N + 0.63472058015193838 * (H N / log N) +
      (paid N - B81N14.carry N) + retained N + A85N01.spare N <
    A85N01.core N 0.18375 + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := island hn he
  unfold limit at h
  linarith only [h,A85N01.seventh hn he]

#print axioms aggregate
#print axioms mixed_bound
#print axioms island
#print axioms retained_nn
#print axioms trimmed

/-- Recover the unspent mixed term in the original Close85 budget. -/
def mixedReturn (N : ℕ) := 0.3948 *
  ((1/0.6142) * A77N16.mixed N +
   (Side75A13.missed003 N + Next75A02.missed004 N + A76N13.missed005 N) + shared N -
   0.01453528832489872806939171458 * (H N + 0.99999999999 * (H N / log N)))

def returns (N : ℕ) := (Quartic70.fourth N - B81N14.draw N) + cubic N + quartic N +
  mixedReturn N + max 0 (layers N - 0.000000000036192 * H N) +
  0.00000000000000043 * H N + 0.00000000000000063 * (H N / log N)

theorem returns_pos (hn : threshold ≤ N) (he : Even N) : 0 < returns N := by
  have hm : 0 ≤ mixedReturn N :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Article169.B81N14.mixed_price hn he))
  have hp := P13.hpos (above hn)
  unfold returns
  linarith only [hp,hm,Island83.draw_four N,(returns_nn hn he).2.1,(returns_nn hn he).2.2,
    div_nonneg hp.le (log_natCast_nonneg N),
    le_max_left (0:ℝ) (layers N - 0.000000000036192 * H N)]

private theorem tight (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    3 * main3 N - 4 * main4 N + cubic N + quartic N + 3 * shared N + 3 * third N +
      max 0 (layers N - 0.000000000036192 * H N) - 0.00074400006032000745 * H N ≤
      3 * Base58.triples N - 4 * Quartic70.fourth N - f a 1 - 2 * f a 2 := by
  obtain ⟨_,_,ht,hq⟩ := prices a hn he
  have hu : max 0 (main4 N - Quartic70.fourth N) ≤ main4 N - Quartic70.fourth N + f a 4 :=
    max_le (by linarith only [hq]) (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (A85N12.fee_nn a hn 4)))
  rcases le_total 0 (layers N - 0.000000000036192 * H N) with h|h
  · rw [max_eq_right h]
    linarith only [ht,account a hn he]
  rw [max_eq_left h]
  have hb : f a 1 + 2 * f a 2 + 3 * f a 3 + 4 * f a 4 ≤ 0.00074400006032000745 * H N := by
    unfold f
    linarith only [A85N12.weighted a hn]
  unfold cubic quartic
  linarith only [ht,hb,hu]

/-- Strict upgrade with all the original Close85 credits. -/
theorem upgraded (hn : threshold ≤ N) (he : Even N) :
    Close85.shortLimit N + returns N <
    A81N14.residual N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hc : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) := Nat.cast_le.mpr
    (Band59.lower_count hn (show Band59.index ≤ b170 by norm_num [Band59.index,b170]))
  have ha := B81N14.aggregate true hn
  norm_num [B81N14.third,B81N14.side,B81N14.fourth] at ha
  have ht := tight a hn he
  unfold f main3 main4 shared at ht
  unfold Close85.shortLimit Close83.islandLimit A85N12.sharedCredit returns mixedReturn shared
  have hp := P13.hpos (above hn)
  linarith only [hc,ha,ht,A85N12.before a hn he,A81N14.signed_eq N,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms returns_pos
#print axioms upgraded

section Upper
open private Article169.Next75A17.fee Article169.Next75A17.base_id from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02 from A77N17
open private Article169.A79N03.first Article169.A79N03.mixed_upper
  Article169.A79N03.pair_loss Article169.A79N03.triple_loss from A79N03
open private Article169.R70A16.loss from R70A16
open private Article169.Side75A17.side_explicit_local from Side75A17
open private Article169.A85N04.widened from A85N04
open A85N01 (leftOver recovery)

/-- The wide two-prime errors are paid once, including the five
off-diagonal cells that are lost in the narrower projection. -/
def recovered (N : ℕ) :=
    leftOver N + recovery N + 0.629604757 * BQ14.correction N + 4 * A78N17.plus00 N +
    3 * (A80N17.wideErr N - Next75A17.pairErr N) +
    3 * (0.000187690000000002 * H N -
      (B76N17.singleErr N + (A80N17.wideErr N + Next75A17.tripleErr N)))

theorem recovered_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ recovered N := by
  unfold recovered
  linarith only [A85N01.leftOver_nn N,A85N01.recovery_nn N,BQ14.correction_nonneg N,
    A78N17.plus_nonneg N,Article169.A85N04.widened N,A85N04.error_budget hn he]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + recovered N + 0.542650818185425 * (H N / log N) ≤
    1.890980913494032006 * H N := by
  have h := A85N01.moments hn
  rw [BQ16.mixed_eq] at h
  have hp := P13.hpos (above hn)
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  unfold recovered recovery
  linarith only [A85N01.budget_lower N,h,Article169.Next75A17.base_id N,
    Article169.A79N03.first hn he,hp,A78N17.price00 hn he,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,ht,
    Article169.A79N03.pair_loss N,Article169.A79N03.triple_loss N,
    R71A08.base_tight hn he,Article169.A79N03.mixed_upper hn he,
    Article169.Side75A17.side_explicit_local hn he,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms recovered_nn
#print axioms upper
end Upper

section Boundary
open Base59
open A85N01 (live positiveRough budget coPay support weight leftOver late)
open A81N14 (row toll)
open private Article169.A85N01.rough_le Article169.A85N01.small_card from A85N01
open private Article169.A81N14.cap_pos from A81N14
variable {p q : ℕ}

def tollBack (N p : ℕ) :=
  ∑ q ∈ A81N14.small N p, (toll N p q - 0.629604757)

def boundary (N : ℕ) := ∑ p ∈ live N, tollBack N p
def low (N : ℕ) := (live N).filter fun p =>
  ∃ q ∈ A81N14.small N p, V04.size N q ≤ 0.1195

/-- On a low edge the two branches cross at .175 + 589/6000.
The estimate applies for every anchor in the ordinary range. -/
theorem low_price (h : V04.size N q ≤ 0.1195) : 0.640634533 ≤ toll N p q := by
  rw [toll,ite_eq_left (by linarith only [h] : V04.size N q < 0.1953125)]
  have hd := Article169.A81N14.cap_pos N p
  rcases le_total (R66A11.cap N p) (0.175 + 589/6000) with hc|hc
  · refine le_max_of_le_left ?_
    rw [le_div_iff₀ hd,Base57.pay,Base57.y]
    exact le_max_of_le_right (by linarith only [hc,h])
  refine le_max_of_le_right ?_
  rw [le_sub_comm,div_le_iff₀ hd]
  linarith only [hc]

theorem boundary_floor (N : ℕ) : 0.011029776 * (low N).card ≤ boundary N := by
  have hn (p : ℕ) (hp : p ∈ live N) (q : ℕ) (hq : q ∈ A81N14.small N p) :
      0 ≤ toll N p q - 0.629604757 :=
    sub_nonneg.mpr (A81N14.toll_floor (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1 hq)
  have hs : low N ⊆ live N := filter_subset _ _
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := tollBack N) hs
    (fun p hp _ => sum_nonneg (hn p hp)))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨q,hq,h⟩ := (mem_filter.mp hp).2
  exact le_trans (by linarith only [low_price (p := p) h]) (single_le_sum (hn p (hs hp)) hq)

private theorem edge (hp : p ∈ live N) :
    row N p + coPay N p + (if Base60.b N p = 0 then (0.629604757:ℝ) else 0) +
      tollBack N p ≤ A85N01.weight (Base60.b N p) := by
  obtain ⟨hc,h1,_⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hb := Article169.A85N01.small_card hc
  have hd : (∑ q ∈ rest N p \ A81N14.small N p, toll N p q) = coPay N p := by
    rw [coPay,sum_div]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨ha,hx⟩ := mem_sdiff.mp hq
    have h : ¬ V04.size N q < 0.222 := fun h => hx (mem_filter.mpr ⟨ha,h⟩)
    rw [toll,ite_eq_right (by linarith only [h] : ¬ V04.size N q < 0.1953125),ite_eq_right h]
  rw [row,← sum_sdiff (show A81N14.small N p ⊆ rest N p from filter_subset _ _),hd,
    tollBack,sum_sub_distrib,sum_const,nsmul_eq_mul,h1,Nat.cast_one]
  rcases (show Base60.b N p = 0 ∨ Base60.b N p = 1 by omega) with hx|hx <;>
    norm_num [hx,A85N01.weight] <;> linarith

theorem boundary_upper (N : ℕ) :
    A81N14.residual N + leftOver N + boundary N ≤ budget N := by
  have hd : Disjoint (positiveRough N) (live N) := by
    refine disjoint_left.mpr fun p hp hq => Nat.zero_ne_one ?_
    exact (mem_filter.mp (mem_filter.mp hp).1).2.symm.trans
      (mem_filter.mp (mem_filter.mp hq).1).2.1
  have hs : support N ⊆ single N := by
    intro p hp
    rcases mem_union.mp hp with h|h <;>
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have pos (S : Finset ℕ) : (∑ p ∈ S, max 0 (row N p)) =
      ∑ p ∈ S with 0 < row N p, row N p := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · exact max_eq_right (by assumption : 0 < row N p).le
    exact max_eq_left (le_of_not_gt (by assumption))
  have hr := sum_le_sum (s := positiveRough N) fun _ hp => Article169.A85N01.rough_le hp
  have he := sum_le_sum (s := live N) fun _ hp => edge hp
  rw [sum_add_distrib] at hr
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    mul_comm _ (0.629604757:ℝ)] at he
  rw [A81N14.residual,pos,pos,leftOver,sum_sdiff_eq_sub hs,budget,support,sum_union hd,
    sum_union hd,late,boundary]
  unfold positiveRough live at *
  linarith only [hr,he]

#print axioms boundary_floor
#print axioms boundary_upper
end Boundary

section Precise
open A85N01 (recovery)
open private Article169.Next75A17.fee Article169.Next75A17.base_id from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02 from A77N17
open private Article169.A79N03.first Article169.A79N03.mixed_upper
  Article169.A79N03.pair_loss Article169.A79N03.triple_loss from A79N03
open private Article169.R70A16.loss from R70A16
open private Article169.Side75A17.side_explicit_local from Side75A17
open private Article169.A85N04.widened from A85N04
theorem precise_upper (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + boundary N + recovered N + 0.542650818185425 * (H N / log N) ≤
    1.890980913494032006 * H N := by
  have h := A85N01.moments hn
  rw [BQ16.mixed_eq] at h
  have hp := P13.hpos (above hn)
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  unfold recovered recovery
  linarith only [boundary_upper N,h,Article169.Next75A17.base_id N,
    Article169.A79N03.first hn he,hp,A78N17.price00 hn he,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,ht,
    Article169.A79N03.pair_loss N,Article169.A79N03.triple_loss N,
    R71A08.base_tight hn he,Article169.A79N03.mixed_upper hn he,
    Article169.Side75A17.side_explicit_local hn he,div_nonneg hp.le (log_natCast_nonneg N)]

end Precise

def best (N : ℕ) := max (Close85.shortLimit N + returns N) (limit N)

theorem best_margin (hn : threshold ≤ N) (he : Even N) :
    best N < A81N14.residual N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) :=
  max_lt (upgraded hn he) (island hn he)

/-- Explicit unconditional upper bound for the remaining deficit. -/
theorem deficit (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N - best N + boundary N + recovered N + paid N + retained N +
      1.17737139833736338 * (H N / log N) ≤ 1.807433361318021356 * H N := by
  have h : limit N ≤ best N := le_max_right _ _
  unfold limit at h
  linarith only [precise_upper hn he,h]

#print axioms precise_upper
#print axioms best_margin
#print axioms deficit
end Article169.A86N07
