import Close85
import A85N14
import A85N13

/-! Settle the signed rank rows using a single all-conductor schedule.
The inside pair estimates use different levels, chosen on disjoint bags.
Only positive excess over each strip envelope is billed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9500000
open scoped Classical
namespace Article169.A86N13
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open A79N16 (orient)
open A79N08 (early earlyPrice err err_nn choice)
open A85N15 (Schedule)
open A85N13 (stripSave)
open Window78 (cost credit shortCredit)
open private Article169.A85N15.single_le from A85N15
open private Article169.A85N13.pricefine from A85N13
open private Article169.A81N14.gross_eq Article169.A81N14.add_part Article169.A81N14.middle
  Article169.A81N14.transpose Article169.A81N14.left_eq from A81N14
open private Article169.B81N14.early from B81N14
open private Article169.A81N16.strip_data from A81N16
open private Article169.A79N08.early_price from A79N08
open private Article169.A77N16.loss_nn Article169.A77N16.shared Article169.A77N16.loss
  Article169.A77N16.exact0 Article169.A77N16.shared_nn from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.A76N13.family from A76N13
open private Article169.A80N14.Exclusion.aggregate Article169.A80N14.Exclusion.narrow from A80N14
open private Article169.A79N16.bag_card from A79N16
open private Article169.R70A13.bag_label from R70A13

variable {N : ℕ} {f : ℕ → ℝ}

section Inner
open Anchor57
/-- One application of the corrected estimate, with the radius selected
by the label of each modulus, pays both inner losses. -/
theorem inner_sum (hn : threshold ≤ N) (hf : Schedule N f) :
    Anchor57.loss N 1 + Anchor57.loss N 2 ≤ f 2 := by
  have hd : Disjoint (bag N 1) (bag N 2) := by
    refine disjoint_left.mpr fun t h1 h2 => ?_
    have h := Article169.R70A13.bag_label hn (by decide : 1 < 16) h1
    have k := Article169.R70A13.bag_label hn (by decide : 2 < 16) h2
    exact (by decide : ([0,1] : List ℕ) ≠ [0,2]) (h.symm.trans k)
  let d : Finset ℕ → ℝ := fun t => if t ∈ bag N 1 then levelD N 1 else levelD N 2
  have e1 (t) (ht : t ∈ bag N 1) : d t = levelD N 1 := ite_eq_left ht
  have e2 (t) (ht : t ∈ bag N 2) : d t = levelD N 2 :=
    ite_eq_right (fun h => disjoint_left.mp hd h ht)
  have h := hf.bound (s := bag N 1 ∪ bag N 2) (k := 2) (D := d)
    (by norm_num [ordinary]) le_rfl
    (by
      intro t ht
      rcases mem_union.mp ht with ht|ht
      · exact ⟨[0,1],BM06.eligible hn (by decide : 1 < 16) ht⟩
      exact ⟨[0,2],BM06.eligible hn (by decide : 2 < 16) ht⟩)
    (by
      intro t ht
      rcases mem_union.mp ht with ht|ht
      · exact Article169.A79N16.bag_card hn (by decide : 1 < 16) ht
      exact Article169.A79N16.bag_card hn (by decide : 2 < 16) ht)
    (by
      intro t ht
      rcases mem_union.mp ht with ht|ht
      · rw [e1 t ht]; exact BM07.size hn (by decide : 1 < 16) ht
      rw [e2 t ht]; exact BM07.size hn (by decide : 2 < 16) ht) true
  rw [sum_union hd] at h
  have eq (j : ℕ) (hj : j ≠ 0) : Anchor57.loss N j = ∑ t ∈ bag N j, Anchor57.err N j t := by
    rw [bag,sum_image (R70A01.pair_inj hj)]
    rfl
  rw [eq 1 (by decide),eq 2 (by decide)]
  refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) h
  · exact sum_congr rfl fun t ht => by rw [e1 t ht]; rfl
  exact sum_congr rfl fun t ht => by rw [e2 t ht]; rfl

end Inner

def inner (N : ℕ) := (100/1698)*Anchor57.loss N 1 + (149/1698)*Anchor57.loss N 2
def layer2 (N : ℕ) := max (A85N15.pairs N) (Anchor57.loss N 1 + Anchor57.loss N 2)

def outer (N : ℕ) := orient N - earlyPrice N + 0.370396 * B76N03.bandError N -
  (409/566) * B76N08.error N - 0.766 * err N 0.216 0.22975

theorem outer_lower (hn : threshold ≤ N) :
    0.234 * orient N + 0.092 * early N + 0.043385 * B76N08.error N ≤ outer N := by
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ B76N03.bandError N := sum_nonneg fun _ _ => abs_nonneg _
  unfold outer
  linarith only [hb,hc,Article169.A79N08.early_price N,Article169.A81N16.strip_data hn]

/-- The actual panel, before replacing covered charges by a uniform
multiple of the discrepancy. -/
theorem gross (hn : threshold ≤ N) (he : Even N) :
    A81N14.gross N + A78N03.credit N 0.222 + choice N + A81N14.shortfall N +
      outer N + stripSave N ≤
    0.543174687687732 * H N + orient N + inner N := by
  rw [Article169.A81N14.gross_eq,Article169.A81N14.add_part
    (by norm_num : (0.1345:ℝ) ≤ 0.1953125)]
  unfold inner outer stripSave
  linarith only [Article169.B81N14.early hn he,Article169.A81N14.middle hn he,
    Article169.A85N13.pricefine hn,A85N13.cuts hn]

def cubic (N : ℕ) := A85N15.triples N -
  (Article169.A77N16.shared N + Article169.A77N16.loss N (Triple67.window N))

def earned (N : ℕ) := stripSave N + outer N + 0.593 * layer2 N - inner N +
  0.407 * (layer2 N - A85N15.pairs N) + 2 * cubic N

theorem earned_lower (hn : threshold ≤ N) (he : Even N) :
    A85N13.saving N + 0.234 * orient N + 0.092 * early N + 0.043385 * B76N08.error N +
      0.50524 * layer2 N + 2 * cubic N ≤ earned N := by
  have h1 : 0 ≤ Anchor57.loss N 1 := sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ Anchor57.loss N 2 := sum_nonneg fun _ _ => abs_nonneg _
  have hl : A85N15.pairs N ≤ layer2 N := le_max_left _ _
  have hr : Anchor57.loss N 1 + Anchor57.loss N 2 ≤ layer2 N := le_max_right _ _
  unfold earned inner
  linarith only [h1,h2,hl,hr,outer_lower hn,A85N13.strip_saving hn he]

#print axioms inner_sum
#print axioms gross
#print axioms earned_lower

/-- Retain the signed contribution of all inactive rows. -/
def rowBill (N : ℕ) :=
  A81N14.signed N + A81N14.multi N - 0.13074 * ((Side75A15.collisions N).card:ℝ) -
    0.10597 * Next75A15.singlePairs N - A81N14.unused N - A81N14.shortfall N

def rows (N : ℕ) := rowBill N + (500/89) * (Balance78.charge N - Balance78.rebate N)

def benefit (N : ℕ) := max 0 (A77N03.Left.base N - 0.076584186333421 * H N) +
  (409/566) * B76N08.error N

theorem transpose (hn : threshold ≤ N) :
    Pair77.rest N - A81N16.kept N + 0.00000017077 * H N + benefit N =
      rowBill N + A81N14.saved N := by
  have h := Article169.A81N14.transpose hn
  unfold A78N05.ordered A81N14.misses at h
  unfold rowBill A81N14.multi Pair77.rest A77N08.remaining Rank75.credit A81N16.kept
    A80N14.cornerGain A80N14.Exclusion.released benefit
  linarith only [h,Article169.A81N14.left_eq N]

/-- Rank reduction before the uniform pricing of the pair panel.
No separate copy of the charge for the low rows survives. -/
theorem ranked (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    0.06452484376324234 * H N + 0.61495043238485576 * (H N / Real.log N) +
      3 * Base58.triples N - (f 1 + 2*f 2 + 0.00003*f 3 + 4*f 4) -
      0.6142 * Article169.A77N16.shared N - rowBill N + A78N16.rebate N +
      A78N03.credit N 0.222 + choice N + outer N + stripSave N - inner N <
      ((Band59.short N).card:ℝ) := by
  have ha := A85N15.short_raw hn he hf
  unfold Finish67.charge at ha
  have hb := Article169.A80N14.Exclusion.aggregate hn
  unfold A80N14.Exclusion.released at hb
  have hq := div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold rowBill Article169.A77N16.shared A81N14.multi
  linarith only [ha,hb,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A85N15.lower011 hn he hf,
    A85N15.fourth hn he hf,A81N14.exact_ranks hn,gross hn he,P13.hpos (above hn),hq]

theorem rows_margin (hn : threshold ≤ N) (he : Even N) :
    Close85.pairLimit N - A81N16.kept N + 0.00000017077001 * H N + earned N <
      rows N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨f,hf⟩ := A85N15.schedule hn he
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (log_natCast_nonneg N)
  have hl : layer2 N ≤ f 2 := max_le (A85N15.pairs_le hn hf) (inner_sum hn hf)
  unfold Close85.pairLimit A85N15.refunds A85N15.saved credit shortCredit A78N16.saved
    rows earned cubic
  linarith only [A85N15.balance hn he hf,A79N04.book hn,Balance78.separate hn,ranked hn he hf,
    Article169.A77N16.exact0 hn he,B81N19.off_diagonal hn he,hp,hq,hf.cap,hl,
    Article169.A85N15.single_le hn hf,A85N15.triples_le hn hf]

def gain (N : ℕ) := earned N + A81N14.saved N - benefit N + 0.00000000000001 * H N

theorem pair (hn : threshold ≤ N) (he : Even N) :
    Close85.pairLimit N + gain N <
      cost N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := rows_margin hn he
  unfold rows at h
  unfold gain cost
  linarith only [h,transpose hn]

#print axioms transpose
#print axioms ranked
#print axioms rows_margin
#print axioms pair

/-- One copy of the old .1953125 strip charge was already subtracted
from the cost. Also remove the early endpoint rebate before comparison. -/
theorem gain_lower (hn : threshold ≤ N) (he : Even N) :
    A81N14.saved N + A85N13.saving N + 0.05962 * layer2 N +
      0.44523 * (layer2 N - B76N08.error N) + 0.234 * (orient N - B76N08.error N) + 0.092 * early N +
      2 * cubic N + 0.000000000000009 * H N ≤ gain N := by
  have h0 := P13.hpos (above hn)
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hl : max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
      0.370396 * B76N03.bandError N + 0.000000000000001 * H N := by
    refine max_le (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg (by norm_num) h0.le)) ?_
    linarith only [A77N03.Left.base_price hn he,hb,h0]
  have h1 : 0 ≤ Anchor57.loss N 1 := sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ Anchor57.loss N 2 := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : A85N15.pairs N ≤ layer2 N := le_max_left _ _
  have h4 : Anchor57.loss N 1 + Anchor57.loss N 2 ≤ layer2 N := le_max_right _ _
  have ho : orient N ≤ layer2 N := (le_max_left _ _).trans h3
  have hc : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  unfold gain earned outer inner benefit
  linarith only [hl,h1,h2,h3,h4,ho,hc,Article169.A79N08.early_price N,
    Article169.A81N16.strip_data hn,A85N13.strip_saving hn he]

theorem pair_lower (hn : threshold ≤ N) (he : Even N) :
    A81N14.saved N + A85N13.saving N + 0.05962 * layer2 N + 2 * cubic N ≤
      gain N := by
  have h : orient N ≤ layer2 N := (le_max_left _ _).trans (le_max_left _ _)
  linarith only [gain_lower hn he,P13.hpos (above hn),h,Article169.A81N16.strip_data hn,
    A79N08.early_nn N,err_nn N 0.216 0.22975]

theorem earned_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ earned N := by
  have hc : 0 ≤ cubic N := sub_nonneg.mpr (le_max_right _ _)
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hl : orient N ≤ layer2 N := (le_max_left _ _).trans (le_max_left _ _)
  linarith only [earned_lower hn he,hc,hb,hl,A79N16.orient_nn N,A79N08.early_nn N,A85N13.saving_nn N]

#print axioms pair_lower

theorem gain_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ gain N := by
  have hc : 0 ≤ cubic N := sub_nonneg.mpr (le_max_right _ _)
  have hl : 0 ≤ layer2 N := (A79N16.orient_nn N).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  linarith only [hc,hl,pair_lower hn he,A85N13.saving_nn N,A81N14.saved_nn hn]

section Many
set_option maxHeartbeats 1350000
open Base59 Anchor57
open Base60 (b off)
open B81N14 (deposit anchor draw free singles)
open private Article169.B76N16.sides Article169.B76N16.js Article169.B76N16.bounds from B76N16
open private Article169.A77N16.w_max from A77N16
open private Article169.Incidence75.item Article169.Incidence75.kept
  Article169.Incidence75.cap Article169.Incidence75.bound from Incidence75
open private Article169.R70A15.budget from R70A15
open private Article169.B81N14.mixed_price from B81N14
local notation "ss" => Article169.B76N16.sides
local notation "item" => Article169.Incidence75.item

/-- The full side payment can be used if two exceptional multiplicities
are kept at their actual price. The fourth moment has price 13/4. -/
def need (k j : ℕ) : ℝ :=
  3 * (k.choose 3:ℝ) - 3.25 * (k.choose 4:ℝ) + 0.629604757 * (k.choose 2:ℝ) * j

def exceptional (k j : ℕ) : Prop := (k = 4 ∧ 1 ≤ j) ∨ (k = 5 ∧ 2 ≤ j)

theorem table {k j : ℕ} (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148)
    (hx : ¬ exceptional k j) :
    need k j ≤ (k:ℝ)*(k-2:ℝ) + 0.629604757*k*j + ((k-1).choose 3:ℝ) := by
  have hu : k ≤ 11 := by omega
  have h4 : k = 4 → j = 0 := fun e => by unfold exceptional at hx; omega
  have h5 : k = 5 → (j:ℝ) ≤ 1 := fun e => by
    unfold exceptional at hx
    exact_mod_cast (show j ≤ 1 by omega)
  have h6 : k = 6 → (j:ℝ) ≤ 4 := fun e => by exact_mod_cast (show j ≤ 4 by omega)
  have ha : 100*(k:ℝ) + 120*j ≤ 1148 := by exact_mod_cast hb
  have h0 := Nat.cast_nonneg (α:=ℝ) j
  interval_cases k <;> norm_num [need,Nat.choose] at ha ⊢ <;>
    first | linarith only [ha,h0] | rw [h4 rfl]; norm_num | linarith only [h5 rfl] |
      linarith only [h6 rfl]

def gapAt (N p : ℕ) := need (start N p).card (ss N p).card -
  (R66A11.slack N p + deposit N p + anchor N p)

def unresolved (N : ℕ) := (B81N14.rows N).filter fun p =>
  exceptional (start N p).card (ss N p).card ∧ 0 < gapAt N p

def pending (N : ℕ) := ∑ p ∈ unresolved N, gapAt N p

def changeBack (N : ℕ) := ∑ p ∈ B81N14.rows N, max 0 (-gapAt N p)

theorem support (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ B81N14.rows N)
    (hg : 0 < gapAt N p) : exceptional (start N p).card (ss N p).card := by
  have hv := (mem_inter.mp (mem_sdiff.mp hp).1).1
  by_contra hx
  apply hg.not_ge
  rw [gapAt,sub_nonpos]
  by_cases hk : 2 ≤ (start N p).card
  · exact (table hk (Article169.B76N16.bounds hn hv).1 hx).trans
      (add_le_add (B81N14.revenue hp) le_rfl)
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hh : (start N p).card ≠ 1 := fun h => hs (mem_filter.mpr ⟨hc,h⟩)
  have hz : (start N p).card = 0 := by omega
  have hz' : start N p = ∅ := card_eq_zero.mp hz
  have h := Recovery67.nonnegative hn hc
  rw [Recovery67.extra,hz] at h
  simp only [Nat.choose,Nat.cast_zero,mul_zero,sub_zero] at h
  simpa [need,anchor,deposit,hz',Nat.choose] using h

#print axioms support

theorem settle (hn : threshold ≤ N) :
    pending N - changeBack N = ∑ p ∈ B81N14.rows N, gapAt N p := by
  rw [pending,unresolved,sum_filter,changeBack,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  by_cases h : 0 < gapAt N p
  · simp [support hn hp h,h,max_eq_left (neg_nonpos.mpr h.le)]
  simp [h,max_eq_right (neg_nonneg.mpr (not_lt.mp h))]

private theorem point {p : ℕ} (hp : p ∈ B81N14.rows N) :
    2.4 * ((start N p).card.choose 3:ℝ) - 3.25 * ((start N p).card.choose 4:ℝ) +
      (0.629604757/0.6142) * A77N16.incidence N p +
      0.629604757 * (item N p 3 + item N p 4 + item N p 5) - gapAt N p ≤
      Recovery67.extra N p + deposit N p + anchor N p := by
  have hv := (mem_inter.mp (mem_sdiff.mp hp).1).1
  have hw : A77N16.incidence N p ≤ ((start N p).card.choose 2:ℝ) * ((b N p:ℝ)*0.6142) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := sum_le_sum (s := off N p) fun q hq =>
      (Article169.A77N16.w_max (mem_filter.mp hq).1).2
    simpa only [sum_const,nsmul_eq_mul,← BQ01.card hv] using h
  unfold gapAt
  rw [Article169.B76N16.js hv]
  unfold Article169.Incidence75.item Recovery67.extra need
  push_cast
  linarith only [hw]

theorem aggregate (hn : threshold ≤ N) :
    2.4 * (Base58.triples N - 330 * (H N / 10^150)) - 3.25 * Quartic70.fourth N +
      (0.629604757/0.6142) * (A77N16.mixed N - 1210 * (H N / 10^150)) +
      0.629604757 * (Side75A13.missed003 N + Next75A02.missed004 N + A76N13.missed005 N -
        3630 * (H N / 10^150)) + changeBack N + free N + singles N ≤
      Finish67.spill N + A81N14.unused N + draw N + pending N := by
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

  have hv := sum_le_sum (s := B81N14.rows N) fun p hp => point hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  rw [← settle hn] at hv
  have hs := A76N16.single_refund hn
  unfold R70A15.outside at hs
  unfold B81N14.rows at hv
  unfold free singles draw B81N14.rows
  linarith only [hw,h3,h04,h05,ht,h4,hv,hs]

#print axioms gain_nn
#print axioms aggregate

def fourth (N : ℕ) := max 0
  (Quartic70.fourth N - 0.0018127252336441469372391 * H N)

def corrected (N : ℕ) :=
  2 * A78N17.singleCost N + (layer2 N - inner N) + A85N15.triples N +
  2 * cubic N + 0.75 * fourth N

theorem budget (hn : threshold ≤ N) (he : Even N) (hf : Schedule N f) :
    corrected N + inner N + f 1 + 2 * f 2 +
      2 * (Article169.A77N16.shared N + Article169.A77N16.loss N (Triple67.window N)) +
      2.25 * f 4 ≤ 3 * (0.000186004353000004 * H N) := by
  have h2 : layer2 N ≤ f 2 := max_le (A85N15.pairs_le hn hf) (inner_sum hn hf)
  have h4 : fourth N ≤ f 4 := max_le (hf.nn 4) (by linarith only [A85N15.fourth hn he hf])
  unfold corrected cubic
  linarith only [h2,h4,hf.cap,A85N15.triples_le hn hf,Article169.A85N15.single_le hn hf]

/-- Reserve on single-anchor rows and the draw on multi-anchor rows
are disjoint. The signed off-diagonal credit is retained as a difference. -/
def returns (N : ℕ) :=
  A78N03.credit N 0.222 + choice N + A81N14.shortfall N + outer N + stripSave N +
  changeBack N + free N + singles N + 1.370395243 * Article169.A77N16.shared N +
  (Window79.extra N - draw N - A85N14.cash N) + A80N13.uplift N +
  B81N20.recovered N + (B81N19.combined N - A80N19.offGain80 N) +
  A81N14.returned N + corrected N

def bill (N : ℕ) := A85N14.due N + pending N + A79N08.higher N - A80N19.offGain80 N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.20256517945530477 * H N + 6.19221333068508205 * (H N / log N) + returns N <
      bill N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨f,hf⟩ := A85N15.schedule hn he
  have h := A85N15.short_raw hn he hf
  unfold Finish67.charge at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold returns bill A79N08.higher
  linarith only [h,hp,hh,A81N14.exact_ranks hn,gross hn he,aggregate hn,
    Article169.B81N14.mixed_price hn he,Article169.A77N16.exact0 hn he,
    A85N15.fourth hn he hf,budget hn he hf,A85N15.balance hn he hf,A79N04.book hn,
    Balance78.separate hn,B81N19.off_diagonal hn he,A85N14.signed N]

def compact (N : ℕ) := A85N14.due N + pending N +
  (500/89)*(A85N11.rest N - A85N11.returned N) - 2*A78N17.plus00 N - A80N19.offGain80 N

theorem compact_margin (hn : threshold ≤ N) (he : Even N) :
    0.00422810080361937 * H N + 6.19221333068508205 * (H N / log N) + returns N <
      compact N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := margin hn he
  unfold bill at h
  unfold compact
  linarith only [h,A85N11.higher hn he,P13.hpos (above hn)]

#print axioms budget
#print axioms margin
#print axioms compact_margin

theorem corrected_nn (N : ℕ) : 0 ≤ corrected N := by
  have h1 : 0 ≤ Anchor57.loss N 1 := sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ Anchor57.loss N 2 := sum_nonneg fun _ _ => abs_nonneg _
  have hl : Anchor57.loss N 1 + Anchor57.loss N 2 ≤ layer2 N := le_max_right _ _
  have hs : 0 ≤ A78N17.singleCost N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ A85N15.triples N := (A78N15.tripleBudget_nn N).trans (le_max_left _ _)
  have hc : 0 ≤ cubic N := sub_nonneg.mpr (le_max_right _ _)
  have hf : 0 ≤ fourth N := le_max_left _ _
  unfold corrected inner
  linarith only [h1,h2,hl,hs,ht,hc,hf]

theorem returns_lower (hn : threshold ≤ N) (he : Even N) :
    B81N20.margin N + changeBack N + corrected N ≤ returns N := by
  have hr : draw N + A85N14.cash N ≤ Window79.extra N := by
    have h := A85N14.singlePay_le N
    unfold B81N14.rent at h
    unfold Window79.extra
    linarith only [h,A85N14.cash_le N,A79N13.returned_nonneg N,A79N13.anchorErr_nonneg N,
      A79N13.gain_nonneg N,A79N04.Estimate.fee_nonneg N]
  have hm : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (A81N13.extra_nonneg hn)
      (mul_nonneg (by norm_num) (A81N04.earlyRebate_nonneg N))))
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (A81N04.retainedRebate_nonneg N))) (le_max_left _ _)
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ A81N14.shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  have hu : 0 ≤ singles N := by
    unfold singles
    linarith only [Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,
      show 0 ≤ Next75A15.singlePairs N from sum_nonneg fun _ _ => Nat.cast_nonneg _]
  unfold returns
  linarith only [hr,hm,hb,hs,ht,hu,B81N14.free_nn N,Article169.A77N16.shared_nn N,
    A78N03.credit_nonneg N 0.222,A79N08.choice_nonneg N,outer_lower hn,
    A79N16.orient_nn N,A79N08.early_nn N,A85N13.strip_saving hn he,A85N13.saving_nn N,
    A80N13.uplift_nonneg hn he,A81N19.retained_gain hn,B81N19.keeps N]

#print axioms returns_lower

theorem compact_paid (hn : threshold ≤ N) (he : Even N) :
    0.00444228815288903 * H N + 6.19242751803435149 * (H N / log N) +
      changeBack N + corrected N <
      compact N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := returns_lower hn he
  have hp := P13.hpos (above hn)
  unfold B81N20.margin at h
  linarith only [h,compact_margin hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms compact_paid
end Many
end Article169.A86N13
