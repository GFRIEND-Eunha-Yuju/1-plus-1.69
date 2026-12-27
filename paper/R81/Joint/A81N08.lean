import Close80

/-! Use the same actual row reserve for all three moment inequalities.
The slots needed on nonsingle rows are computed before summation.
No ordered hit on an inactive complement is required in the base. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A81N08
open Finset Sift Charge55 GoldbachBelowTwo.Sieve
open A79N16 (fee_nn orient orient_nn)
open A80N14.Exclusion (released)
open private Article169.A80N14.Exclusion.narrow Article169.A80N14.Exclusion.point from A80N14
open private Article169.A80N16.cover Article169.A80N16.rev_cover Article169.A80N16.inverseDemand from A80N16
open A80N16 (adjusted)
variable {N : ℕ}
local notation "tiny" => Article169.A80N14.Exclusion.narrow
section Tilt
open Anchor57 Base59 Duo55 R70A15
open Base60 (b off)
open BQ16 (countAt)
open B76N16 (demand)
open A78N16 (refund rebate)
open A77N16 (mixed incidence incidence_eq gap gap_bounds)
open Side75A15 (collisions)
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
local notation "pair11" => Article169.A76N16.pair11
local notation "item" => Article169.Incidence75.item

/-- Costs before the shared nonsingle rebate. -/
def straight (N p : ℕ) :=
    incidence N p + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ)

def tilt (N p : ℕ) :=
    (1-0.00629375*16224/9773) * incidence N p + (2999/5094-0.00629375) * item N p 3 +
      (2891/5094-0.00629375) * item N p 4 + (2711/5094-0.00629375) * item N p 5 + 0.00003 * pair11 N p +
      2.374825 * ((start N p).card.choose 3:ℝ) - 3.8993 * ((start N p).card.choose 4:ℝ)

def reverseRow (N p : ℕ) :=
    incidence N p + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      (-1.2) * ((start N p).card.choose 3:ℝ)


def top (N p : ℕ) := max (straight N p) (max (tilt N p) (reverseRow N p))
def due (N p : ℕ) := top N p - Recovery67.extra N p
def reserve (N p : ℕ) := tiny N p - refund (start N p).card (sideSet N p).card (countAt N p 1) - due N p

def saved (N : ℕ) := ∑ p ∈ Base57.clean N \ single N, reserve N p

private theorem row_price (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    (1-0.00629375*16224/9773) * incidence N p + (2999/5094-0.00629375) * item N p 3 +
      (2891/5094-0.00629375) * item N p 4 + (2711/5094-0.00629375) * item N p 5 + 0.00003 * pair11 N p +
      2.374825 * ((start N p).card.choose 3:ℝ) - 3.8993 * ((start N p).card.choose 4:ℝ) +
      refund (start N p).card (sideSet N p).card (countAt N p 1) ≤
        Recovery67.extra N p + tiny N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  rw [incidence_eq hv,Article169.B76N16.js hv]
  unfold Article169.Incidence75.item Article169.A76N16.pair11 Article169.A80N14.Exclusion.narrow
  by_cases hk : 2 ≤ (start N p).card
  · have hr := Article169.A80N16.cover hn hv hk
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
    linarith only [hr,hi,h,hg,hv1]
  · have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
    have hz : (start N p).card = 0 := by omega
    have hz' : start N p = ∅ := card_eq_zero.mp hz
    simpa [hz',Nat.choose,refund,Article169.A80N14.Exclusion.narrow] using Recovery67.nonnegative hn hc

private theorem rev_row (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    incidence N p + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      (-1.2) * ((start N p).card.choose 3:ℝ) +
      refund (start N p).card (sideSet N p).card (countAt N p 1) ≤
        Recovery67.extra N p + tiny N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  rw [incidence_eq hv,Article169.B76N16.js hv]
  unfold Article169.Incidence75.item Article169.A76N16.pair11 Article169.A80N14.Exclusion.narrow
  by_cases hk : 2 ≤ (start N p).card
  · have hr := Article169.A80N16.rev_cover hn hv hk
    rw [Article169.B76N16.js hv,Article169.A80N16.inverseDemand,demand,Article169.B76N16.revenue] at hr
    push_cast at hr
    simp only [← Article169.B76N16.actual,sum_add_distrib] at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦ sub_le_sub_left (Article169.B76N16.paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [hr,hi,h]
  · have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
    have hz : (start N p).card = 0 := by omega
    have hz' : start N p = ∅ := card_eq_zero.mp hz
    simpa [hz',Nat.choose,refund,Article169.A80N14.Exclusion.narrow] using Recovery67.nonnegative hn hc


theorem reserve_nn (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    0 ≤ reserve N p := by
  unfold reserve due top straight tilt reverseRow
  rw [sub_nonneg,sub_le_iff_le_add]
  refine max_le ?_ (max_le ?_ ?_)
  · linarith only [Article169.A80N14.Exclusion.point hn hp]
  · linarith only [row_price hn hp]
  · linarith only [rev_row hn hp]

theorem saved_nn (hn : threshold ≤ N) : 0 ≤ saved N :=
  sum_nonneg fun _ hp ↦ reserve_nn hn hp

/-- The maximum is needed only once for the whole sum. -/
def spread (f : ℕ → ℕ → ℝ) (N : ℕ) :=
  (∑ p ∈ Base57.clean N \ single N, top N p) - ∑ p ∈ Base57.clean N \ single N, f N p

private theorem plain (_hn : threshold ≤ N) (_hp : p ∈ Base57.clean N \ single N) :
    incidence N p + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) +
      A78N16.refund (start N p).card (sideSet N p).card (countAt N p 1) + reserve N p + (top N p - straight N p) ≤
        Recovery67.extra N p + tiny N p := by
  unfold reserve due straight
  apply le_of_eq
  ring

private theorem leaned (_hn : threshold ≤ N) (_hp : p ∈ Base57.clean N \ single N) :
    (1-0.00629375*16224/9773) * incidence N p + (2999/5094-0.00629375) * item N p 3 +
      (2891/5094-0.00629375) * item N p 4 + (2711/5094-0.00629375) * item N p 5 + 0.00003 * pair11 N p +
      2.374825 * ((start N p).card.choose 3:ℝ) - 3.8993 * ((start N p).card.choose 4:ℝ) +
      refund (start N p).card (sideSet N p).card (countAt N p 1) + reserve N p + (top N p - tilt N p) ≤
        Recovery67.extra N p + tiny N p := by
  unfold reserve due tilt
  apply le_of_eq
  ring

private theorem back (_hn : threshold ≤ N) (_hp : p ∈ Base57.clean N \ single N) :
    incidence N p + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      (-1.2) * ((start N p).card.choose 3:ℝ) +
      refund (start N p).card (sideSet N p).card (countAt N p 1) + reserve N p + (top N p - reverseRow N p) ≤
        Recovery67.extra N p + tiny N p := by
  unfold reserve due reverseRow
  apply le_of_eq
  ring

private theorem normal (hn : threshold ≤ N) :
    mixed N - 1210 * (H N / 10^150) +
      (2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + rebate N + released N + saved N + spread straight N ≤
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
    plain hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold A80N14.Exclusion.released A78N16.rebate saved spread
  have hs' := A76N16.single_refund hn
  unfold outside at hs'
  linarith only [hw,h3,h04,h05,ht,h4,hv,Article169.A76N16.kept11 hn,hs']

private theorem angled (hn : threshold ≤ N) :
    (1-0.00629375*16224/9773) * (mixed N - 1210 * (H N / 10^150)) +
      (2999/5094-0.00629375) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094-0.00629375) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094-0.00629375) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      2.374825 * (Base58.triples N - 330 * (H N / 10^150)) -
      3.8993 * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + rebate N + released N + saved N + spread tilt N ≤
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
    leaned hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold A80N14.Exclusion.released A78N16.rebate saved spread
  have hs' := A76N16.single_refund hn
  unfold outside at hs'
  linarith only [hw,h3,h04,h05,ht,h4,hv,Article169.A76N16.kept11 hn,hs']

private theorem backward (hn : threshold ≤ N) :
    mixed N - 1210 * (H N / 10^150) +
      (2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      (-1.2) * Base58.triples N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + rebate N + released N + saved N + spread reverseRow N ≤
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
  have ht : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 3:ℝ)) ≤
      Base58.triples N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    back hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold A80N14.Exclusion.released A78N16.rebate saved spread
  have hs' := A76N16.single_refund hn
  unfold outside at hs'
  linarith only [hw,h3,h04,h05,ht,hv,Article169.A76N16.kept11 hn,hs']

end Tilt

#print axioms saved_nn
#print axioms normal
#print axioms angled
#print axioms backward

/-- The difference between all charged entries and actual active demand.
This is credited even when using the four-factor-free reverse bound. -/
def panelReturn (N : ℕ) :=
  Reduction74.cost N + 0.000244380801652 * H N +
    (41/1698) * 1.00000000000001 * A79N16.fee N 2 -
    (R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N + Panel74.unused N)

theorem panelReturn_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ panelReturn N :=
  sub_nonneg.mpr (A79N16.priced hn he)

def freed (N : ℕ) := released N + saved N + panelReturn N

theorem freed_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ freed N :=
  add_nonneg (add_nonneg (A80N14.Exclusion.released_nn N) (saved_nn hn)) (panelReturn_nn hn he)

open A79N16 (debit lower_error)
open private Article169.A77N16.loss Article169.A77N16.loss_nn
  Article169.A77N16.shared Article169.A77N16.shared_nn Article169.A77N16.exact0 from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.R71A12.family from R71A12
open private Article169.A76N13.family from A76N13
open private Article169.A80N16.floor Article169.A80N16.qsmall from A80N16
open A80N16 (correction reverseCredit tripleCredit)
open A79N16 (short_raw lower011 fourth)
private theorem identity (N : ℕ) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N +
      Panel74.unused N + panelReturn N = Reduction74.cost N +
      0.000244380801652 * H N + (41/1698) * 1.00000000000001 * A79N16.fee N 2 := by
  unfold panelReturn
  ring
theorem raw_split (hn : threshold ≤ N) (he : Even N) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / Real.log N) +
      3 * Base58.triples N - debit N -
      0.6142 * Article169.A77N16.shared N - Short76.cost N + A78N16.rebate N + orient N + freed N + spread straight N <
      ((Band59.short N).card:ℝ) := by
  have ha := short_raw hn he
  unfold Finish67.charge at ha
  unfold freed Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold debit Article169.A77N16.shared
  linarith only [ha,normal hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),lower011 hn he,
    fourth hn he,identity N,P13.hpos (above hn),hq]

private theorem tilted (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + freed N + ((0.100700000000001007 * A79N16.fee N 4 - 0.00009949454 * H N) + spread tilt N) <
      ((Band59.short N).card:ℝ) := by
  unfold Article169.A80N16.floor freed
  have ha := A79N16.short_raw hn he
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
  linarith only [ha,angled hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    A79N16.fourth hn he,identity N,P13.hpos (above hn),hq,Article169.A80N16.qsmall hn,
    Article169.A77N16.loss_nn N (Article169.R71A12.family N),
    Article169.A77N16.loss_nn N (Triple67.window N),Article169.A77N16.exact0 hn he]

private theorem observed (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + freed N + (reverseCredit N + spread reverseRow N) <
      ((Band59.short N).card:ℝ) := by
  unfold Article169.A80N16.floor freed A80N16.reverseCredit
  have ha := A79N16.short_raw hn he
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
  linarith only [ha,backward hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    identity N,P13.hpos (above hn),hq,Article169.A80N16.qsmall hn,
    Article169.A77N16.loss_nn N (Article169.R71A12.family N),
    Article169.A77N16.loss_nn N (Triple67.window N)]

/-- Choose a single moment bound after returning all of its row slack.
The maximizing choice may differ from the one in A80N16.correction. -/
def realized (N : ℕ) :=
  max (reverseCredit N + spread reverseRow N)
    (max (max 0 (tripleCredit N) + spread straight N)
      ((0.100700000000001007 * A79N16.fee N 4 - 0.00009949454 * H N) + spread tilt N))

theorem realized_ge (N : ℕ) : correction N ≤ realized N := by
  have hl : 0 ≤ spread straight N := sub_nonneg.mpr (sum_le_sum fun _ _ ↦ le_max_left _ _)
  have ht : 0 ≤ spread tilt N := sub_nonneg.mpr (sum_le_sum fun _ _ ↦
    (le_max_left _ _).trans (le_max_right _ _))
  have hr : 0 ≤ spread reverseRow N := sub_nonneg.mpr (sum_le_sum fun _ _ ↦
    (le_max_right _ _).trans (le_max_right _ _))
  exact max_le_max (le_add_of_nonneg_right hr)
    (max_le_max (le_add_of_nonneg_right hl) (le_add_of_nonneg_right ht))

private theorem optimized (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + freed N + realized N < ((Band59.short N).card:ℝ) := by
  rw [realized,add_max,add_max]
  refine max_lt (observed hn he) ?_
  refine max_lt ?_ (tilted hn he)
  rw [max_add,add_max]
  unfold Article169.A80N16.floor A80N16.tripleCredit
  apply max_lt <;> linarith only [raw_split hn he,Article169.A77N16.exact0 hn he]

private theorem before (hn : threshold ≤ N) (he : Even N) :
    Article169.A80N16.floor N + freed N + correction N < ((Band59.short N).card:ℝ) :=
  lt_of_le_of_lt (add_le_add_right (realized_ge N) _) (optimized hn he)

def moment (N : ℕ) := realized N - tripleCredit N

theorem moment_nn (N : ℕ) : 0 ≤ moment N :=
  sub_nonneg.mpr (le_trans (show tripleCredit N ≤ correction N from
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) (realized_ge N))

theorem joint_raw (hn : threshold ≤ N) (he : Even N) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / Real.log N) +
      3 * Base58.triples N - debit N -
      0.6142 * Article169.A77N16.shared N - Short76.cost N + A78N16.rebate N + orient N + freed N + moment N <
      ((Band59.short N).card:ℝ) := by
  have h := optimized hn he
  unfold Article169.A80N16.floor at h
  unfold moment A80N16.tripleCredit
  linarith only [h]

open private Article169.A79N08.early_price from A79N08
section Left
open Anchor57
open private Article169.A76N03.previous from A76N03
open Next75A18 (tailFrom)
open A80N14 (leftTotal cornerGain)
open A78N03 (refund)
open A79N08 (earlyPrice)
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
  unfold A79N08.earlyPrice A80N14.leftTotal
  linarith only [benefit,A80N14.left_actual hn he,A80N08.common hn he,hb,P13.hpos (above hn),
    B76N08.split_bill hn,B76N08.split_tail N,A80N14.Head.price hn he]

open Middle76 (charge region)
private theorem reduce (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + leftTotal N + cornerGain N + refund N (B76N08.strip N) +
      max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
       Middle76.charge N + 0.46241207306411 * H N + (104/849) * 1.00000000000001 * A79N16.fee N 2 +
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
  unfold A80N14.cornerGain A78N05.corner
  linarith only [h,hx,A79N16.inner_price hn he,through216 hn he]

private theorem cut (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + A78N03.credit N 0.222 + A79N08.choice N + leftTotal N + cornerGain N ≤
      Pair77.rest N + 0.54293047765611 * H N + A80N14.paid N := by
  have h := A79N08.net_pair hn
  unfold A79N08.net at h
  unfold A80N14.paid
  linarith only [h,A80N14.all_cuts hn he,reduce hn he]

private theorem adaptive_pair (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + A78N03.credit N 0.222 + A79N08.returned N + A79N08.choice N +
      leftTotal N + cornerGain N ≤
    Pair77.rest N + 0.54293047765611 * H N + A80N16.stripBill N := by
  have hs := A80N16.labels hn (show A79N08.Valid 0.1953125 0.22975 by norm_num [A79N08.Valid])
  rw [A79N08.err,A79N08.split_sum (by norm_num : (0.1953125:ℝ) ≤ 0.216) (by norm_num) N] at hs
  change A79N08.early N + (B76N08.error N + A79N08.err N 0.216 0.22975) ≤ _ at hs
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := cut hn he
  unfold A80N14.paid at h
  unfold A80N16.stripBill A79N08.returned
  linarith only [h,hs,Article169.A79N08.early_price N,hb,A79N08.early_nn N,fee_nn N 2,
    A79N08.err_nn N 0.216 0.22975]

private theorem adaptive_short (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + A78N03.credit N 0.22808 + A79N08.returned N + A79N08.shortChoice N +
      leftTotal N + cornerGain N ≤
    Strip77.rest N + 0.62751676772611 * H N + A80N16.stripBill N := by
  have h := A79N08.net_split N (by norm_num : (0.216:ℝ) ≤ 0.222) (by norm_num : (0.222:ℝ) ≤ 0.22808)
  rw [A79N08.net_pair hn,A79N08.net_short hn] at h
  unfold A79N08.shortChoice A79N08.increment
  linarith only [h,adaptive_pair hn he]

private theorem payment (hn : threshold ≤ N) (he : Even N) (t c : ℝ) :
    Short76.cost N + A80N08.balance N + A80N08.room N t c + leftTotal N + cornerGain N ≤
      A79N08.net N t + (0.46241207306411 + c) * H N + orient N + 0.9758 * A79N16.fee N 2 := by
  unfold A80N08.balance A80N08.room A79N08.net
  linarith only [reduce hn he,fee_nn N 2]

#print axioms adaptive_pair
#print axioms payment
end Left

def refund (N : ℕ) := A80N14.leftTotal N + A80N14.cornerGain N + freed N + moment N

theorem refund_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ refund N :=
  add_nonneg (add_nonneg (add_nonneg (A80N14.leftTotal_nn N) (A80N14.cornerGain_nn hn he))
    (freed_nn hn he)) (moment_nn N)

open private Article169.A80N08.short_budget Article169.A80N08.joint_budget
  Article169.A80N08.restore_shared Article169.A80N08.apply_price Article169.A80N08.translate from A80N08
open A80N08 (shortGain pairGain shortReturn tripleReturn residual unused unspentMarked)
open A79N08 (net_pair net_short)

private theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00233727231503234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - Window78.shortNet N + shortGain N + refund N <
      ((Band59.short N).card:ℝ) := by
  have h := payment hn he 0.22808 0.165104694662
  rw [net_short hn] at h
  unfold Window78.shortNet Window78.shortCredit A80N08.shortGain A80N08.shortReturn A80N08.tripleReturn A78N16.saved refund
  simp only [Article169.A80N08.restore_shared]
  linarith only [joint_raw hn he,h,Article169.A80N08.short_budget N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]


private theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.1993804375604887624 * H N + 6.18971045742329664 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - Window78.cost N + Window78.credit N + Window79.extra N +
      A80N13.uplift N + A80N19.offGain80 N + pairGain N + refund N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have h := payment hn he 0.222 0.080518404592
  rw [net_pair hn] at h
  unfold Window78.cost Window78.credit Window78.shortCredit A80N08.pairGain A80N08.tripleReturn
    A78N16.saved refund
  simp only [Article169.A80N08.restore_shared]
  linarith only [Select80.balance hn he,A79N04.book hn,Balance78.separate hn,joint_raw hn he,
    Article169.A80N08.joint_budget N,h,hp,hh,A80N19.off_diagonal hn he]

def net (N : ℕ) (t : ℝ) := residual N t - refund N

theorem short_228218 (hn : threshold ≤ N) (he : Even N) :
    0.00048248437338234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - net N 0.228218 +
      A79N16.fee N 1 + A79N16.fee N 2 + unused N + shortReturn N < ((Band59.short N).card:ℝ) := by
  have h := short hn he
  unfold Window78.shortNet A80N08.shortGain at h
  have hx := Article169.A80N08.translate N 0.22808 0.228218 0.165104694662 0.167060164948
  rw [net_short hn,A80N08.net_eq hn (by norm_num : (0.216:ℝ) ≤ 0.228218 ∧ (0.228218:ℝ) ≤ 0.2945)] at hx
  unfold net A80N08.residual
  linarith only [h,hx,Article169.A80N08.apply_price hn he (by norm_num) (by norm_num) (A80N08.bill_near hn he)]

theorem effective_235817 (hn : threshold ≤ N) (he : Even N) :
    0.0025532554080687624 * H N + 6.18971045742329664 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - net N 0.235817 -
      A79N08.higher N + Window79.extra N + A80N13.uplift N + A80N19.offGain80 N + unspentMarked N < (D b170 N:ℝ) := by
  have h := effective hn he
  unfold Window78.cost Window78.credit A80N08.pairGain at h
  have hx := Article169.A80N08.translate N 0.222 0.235817 0.080518404592 0.277414778527
  rw [net_pair hn,A80N08.net_eq hn (by norm_num : (0.216:ℝ) ≤ 0.235817 ∧ (0.235817:ℝ) ≤ 0.2945)] at hx
  unfold net A80N08.residual A79N08.higher
  linarith only [h,hx,Article169.A80N08.apply_price hn he (by norm_num) (by norm_num) (A80N08.bill_long hn he)]

#print axioms short_228218
#print axioms effective_235817

theorem net_le (hn : threshold ≤ N) (he : Even N) (t : ℝ) :
    net N t ≤ A80N08.residual N t := sub_le_self _ (refund_nn hn he)

section Compare
open A80N16 (shortErr shortBill fixed_bill moving_bill)
open Window78 (shortNet shortCredit credit cost)
open Real
open private Article169.A80N14.settle from A80N14

theorem short_precise (hn : threshold ≤ N) (he : Even N) :
    0.00233842269303234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      shortErr N - shortNet N + A80N14.leftTotal N + A80N14.cornerGain N + freed N + (realized N - correction N) + Window79.shortGain N < ((Band59.short N).card:ℝ) := by
  have h := optimized hn he
  unfold Article169.A80N16.floor at h
  have hh := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have hl := le_max_left (1.569 * A79N16.fee N 2 - 0.00009953196635 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  have hr := le_max_right (1.569 * A79N16.fee N 2 - 0.00009953196635 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  unfold shortErr shortBill shortNet shortCredit A78N16.saved
  rw [Window79.shortGain,add_max]
  apply max_lt
  · linarith only [h,Article169.A77N16.exact0 hn he,Article169.A77N16.shared_nn N,lower_error hn he,
      adaptive_short hn he,fixed_bill hn he,hl,hh,A79N08.shortChoice_nonneg N]
  · linarith only [h,Article169.A77N16.exact0 hn he,Article169.A77N16.shared_nn N,lower_error hn he,
      adaptive_short hn he,moving_bill hn he,hr,hh,Band55.total_nonneg N]

/-- Common improvement over the two competing short costs. -/
def shortSaving (N : ℕ) :=
  0.00047498456662 * H N + A80N14.leftTotal N + A80N14.cornerGain N + freed N +
  min (0.000001150378 * H N + 3.89930000000004 * totalErr N - shortErr N + (realized N - correction N)) (moment N)

theorem shortSaving_lower (hn : threshold ≤ N) (he : Even N) :
    0.00047498456662 * H N ≤ shortSaving N := by
  unfold shortSaving
  have hm := le_min (show (0:ℝ) ≤ 0.000001150378 * H N + 3.89930000000004 * totalErr N - shortErr N + (realized N - correction N) by
    linarith only [A80N16.short_budget hn,P13.hpos (above hn),realized_ge N]) (moment_nn N)
  linarith only [hm,A80N14.leftTotal_nn N,A80N14.cornerGain_nn hn he,freed_nn hn he]

theorem close_short (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / log N) -
      Close80.shortCost N + shortSaving N < ((Band59.short N).card:ℝ) := by
  unfold Close80.shortCost shortSaving
  rcases min_choice
    (shortNet N + 3.89930000000004 * totalErr N - Window79.shortGain N)
    (A80N08.residual N 0.228218 + 4.00000000000004 * totalErr N -
      A79N16.fee N 1 - A79N16.fee N 2 - A80N08.unused N - A80N08.shortReturn N +
      0.00185478794165 * H N) with h|h <;> rw [h]
  · linarith only [short_precise hn he,min_le_left
      (0.000001150378 * H N + 3.89930000000004 * totalErr N - shortErr N + (realized N - correction N)) (moment N)]
  have h' := short_228218 hn he
  unfold net refund at h'
  linarith only [h', min_le_right
    (0.000001150378 * H N + 3.89930000000004 * totalErr N - shortErr N + (realized N - correction N)) (moment N)]

theorem excluded (hn : threshold ≤ N) (he : Even N) :
    0.1993815879384887624 * H N + 6.18971045742329664 * (H N / log N) -
      4.00000000000005 * totalErr N - cost N + Select80.refunds N + A80N14.bonus N + saved N + panelReturn N + moment N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have h := joint_raw hn he
  unfold freed at h
  unfold Select80.refunds cost credit shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous
  linarith only [Select80.balance hn he,A79N04.book hn,Balance78.separate hn,h,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,
    cut hn he,A80N19.off_diagonal hn he,hp,hh]

theorem angled_pair (hn : threshold ≤ N) (he : Even N) :
    0.1993815879384887624 * H N + 6.18971045742329664 * (H N / log N) -
      (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N) - cost N + Select80.refunds N + A80N14.leftTotal N + A80N14.cornerGain N + freed N + (realized N - correction N) <
      (D b170 N:ℝ) := by
  have h := optimized hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hl := le_max_left (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  have hr := le_max_right (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  unfold Select80.refunds A80N16.pairErr A80N16.pairBill cost credit shortCredit A78N16.saved
  unfold Window79.pairGain
  rcases max_choice (0.277 * A79N16.orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + A79N16.orient N + A79N08.returned N + A79N08.choice N -
      1.812721 * totalErr N) with hh'|hh' <;> rw [hh']
  · linarith only [Select80.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      A79N16.lower_error hn he,adaptive_pair hn he,A80N16.fixed_bill hn he,hl,hp,hh,
      A79N08.choice_nonneg N,A80N19.off_diagonal hn he]
  · linarith only [Select80.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      A79N16.lower_error hn he,adaptive_pair hn he,A80N16.moving_bill hn he,hr,hp,hh,
      Band55.total_nonneg N,A80N19.off_diagonal hn he]

def pairSaving (N : ℕ) := 0.000001150378 * H N + saved N + panelReturn N +
  min (moment N) (0.00047498456662 * H N + A80N14.leftTotal N + A80N14.cornerGain N + released N + (realized N - correction N))

theorem pairSaving_lower (hn : threshold ≤ N) (he : Even N) :
    0.000001150378 * H N ≤ pairSaving N := by
  unfold pairSaving
  have hm := le_min (moment_nn N) (show 0 ≤ 0.00047498456662 * H N +
      A80N14.leftTotal N + A80N14.cornerGain N + released N + (realized N - correction N) by
    linarith only [P13.hpos (above hn),A80N14.leftTotal_nn N,
      A80N14.cornerGain_nn hn he,A80N14.Exclusion.released_nn N,realized_ge N])
  linarith only [saved_nn hn,panelReturn_nn hn he,hm]

theorem selected (hn : threshold ≤ N) (he : Even N) :
    0.1993804375604887624 * H N + 6.18971045742329664 * (H N / log N) -
      Select80.charge N - cost N + Select80.refunds N + pairSaving N < (D b170 N:ℝ) := by
  unfold Select80.charge pairSaving
  rcases min_choice (4.00000000000005 * totalErr N - A80N14.bonus N)
    (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N + 0.00047498456662 * H N)
      with h|h <;> rw [h]
  · linarith only [excluded hn he,min_le_left (moment N)
      (0.00047498456662 * H N + A80N14.leftTotal N + A80N14.cornerGain N + released N + (realized N - correction N))]
  have ht := angled_pair hn he
  unfold freed at ht
  linarith only [ht,min_le_right (moment N)
    (0.00047498456662 * H N + A80N14.leftTotal N + A80N14.cornerGain N + released N + (realized N - correction N))]

end Compare

#print axioms close_short
#print axioms selected

section Support
open Anchor57 Base59
open BQ16 (countAt)
open private Article169.B76N16.sides Article169.B76N16.bounds from B76N16
local notation "sideSet" => Article169.B76N16.sides
variable {p : ℕ}

/-- Base after crediting the three kinds of unspent payment. -/
def base (N : ℕ) (t : ℝ) := A77N08.outside N t - Rank75.credit N - A78N16.rebate N - freed N

def collected (N : ℕ) (t : ℝ) :=
  (R66A12.bill N (R70A04.price N) - A77N08.outside N t) + Panel74.tail N +
    0.000244380801652 * H N + (41/1698) * 1.00000000000001 * A79N16.fee N 2 +
    0.13074 * ((Side75A15.collisions N).card:ℝ)

theorem base_exact (N : ℕ) (t : ℝ) :
    base N t + collected N t = R66A11.rankWeight N 3 + R66A11.rankWeight N 4 +
      ∑ p ∈ Base57.clean N \ single N, due N p := by
  unfold base collected Rank75.credit freed A80N14.Exclusion.released saved panelReturn
    Reduction74.cost A78N16.rebate reserve
  simp only [sum_sub_distrib]
  ring

private theorem row_bound (N p : ℕ) :
    Article169.A80N14.Exclusion.narrow N p ≤
      0.370396 * (start N p).card * (sideSet N p).card := by
  unfold Article169.A80N14.Exclusion.narrow
  calc
    _ ≤ ∑ _r ∈ start N p, ∑ _q ∈ sideSet N p, (0.370396:ℝ) := by
      refine sum_le_sum fun r hr ↦ sum_le_sum fun q _ ↦ ?_
      have hl := (BM19.start_size hr).1
      unfold ordinary at hl
      change R70A04.share N q / (0.178 + V04.size N r) ≤ _
      apply (div_le_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N r)).mpr
      have hu : 0 ≤ R66A12.high N q := le_max_left _ _
      unfold R70A04.share
      apply max_le <;> linarith only [hl,hu]
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

/-- Only start multiplicities 3, 4 and 5 can cost anything. The sign at 2
is useful even if the other side carries no extra information. -/
def tariff (k j v : ℕ) : ℝ :=
  if k = 2 then (-0.319208) * j else if k = 3 then 0.316188 * j
  else if k = 4 then 1.481584 * j - 0.20 * v else if k = 5 then 1.85198 * j else 0

private theorem tariff_calc {k j v : ℕ} (hb : 100*k + 120*j ≤ 1148) (hn1 : k ≠ 1) :
    0.370396 * k * (j:ℝ) - A78N16.refund k j v ≤ tariff k j v := by
  have hk : k ≤ 11 := by omega
  by_cases h : 6 ≤ k
  · have hj : (j:ℝ) ≤ 4 := by exact_mod_cast (show j ≤ 4 by omega)
    interval_cases k <;> norm_num [A78N16.refund,tariff,Nat.choose] <;> linarith only [hj]
  have hu : k ≤ 5 := by omega
  interval_cases k <;> norm_num [A78N16.refund,tariff,Nat.choose] <;>
    first | contradiction | linarith

def rate (N p : ℕ) := tariff (start N p).card (sideSet N p).card (countAt N p 1)

theorem due_le (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    due N p ≤ rate N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  have hk : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
  have h := reserve_nn hn hp
  unfold reserve at h
  exact (sub_nonneg.mp h).trans ((sub_le_sub_right (row_bound N p) _).trans
    (tariff_calc (Article169.B76N16.bounds hn hv).1 hk))

theorem signed_base (hn : threshold ≤ N) (t : ℝ) :
    base N t + collected N t ≤ R66A11.rankWeight N 3 + R66A11.rankWeight N 4 +
      ∑ p ∈ Base57.clean N \ single N, rate N p := by
  rw [base_exact]
  exact add_le_add_right (sum_le_sum fun _ hp ↦ due_le hn hp) _

/-- Measured side payment for every rank-four complement. -/
def sidePay (N p : ℕ) := ∑ q ∈ Base59.rest N p, Base57.pay N q

theorem fourth_side (hn : threshold ≤ N) :
    R66A11.rankWeight N 4 + (1000/283) * (∑ p ∈ active N 4, sidePay N p) ≤
      ((active N 4).card:ℝ) := by
  rw [R66A11.rankWeight,mul_sum,← sum_add_distrib]
  refine le_trans (sum_le_sum (g := fun _ ↦ (1:ℝ)) fun p hp ↦ ?_) (by simp)
  have ha := R64A06.active_positive hp
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have ⟨hl,hu⟩ := BM19.start_size (show r ∈ start N p by simp [hr])
  unfold ordinary at hl
  have hc : 0 < R66A11.cap N p ∧ R66A11.cap N p ≤ 0.283 := by
    rw [R66A11.cap,hr,sum_singleton]
    constructor <;> linarith only [hl,hu]
  obtain ⟨h1,h2⟩ := R66A11.normalized hn ha
  rw [R66A11.slack,ite_eq_left ha,h1] at h2
  have h0 : 0 ≤ sidePay N p := sum_nonneg fun _ _ ↦ le_max_left _ _
  have h3 : (1000/283) * sidePay N p ≤ sidePay N p / R66A11.cap N p := by
    rw [le_div_iff₀ hc.1]
    linarith only [mul_le_mul_of_nonneg_left hc.2 h0]
  change 1 - _ = sidePay N p / R66A11.cap N p at h2
  linarith only [h2,h3]

def orderedPart (N : ℕ) (t : ℝ) := ∑ z ∈ A77N08.region N t,
  Panel74.residue N z * BP03.orderedActual N z

def deductions (N : ℕ) (t : ℝ) :=
  0.10597 * Next75A15.singlePairs N + Next75A01.missed N 0.1345 +
  A76N11.missed N true + B76N03.missed N + B76N08.missed N + A77N08.missed N t +
  max 0 (A77N03.Left.base N - 0.076584186333421 * H N) + (409/566) * B76N08.error N +
  A78N03.credit N t + A78N16.saved N + A80N08.balance N + A80N08.recover N +
  2 * A80N08.tripleReturn N + A80N08.excess N t + (1 - A77N08.jointFee t) * A79N08.err N 0.216 t +
  A80N14.leftTotal N + A80N14.cornerGain N + moment N

theorem net_exact (N : ℕ) (t : ℝ) :
    net N t + deductions N t = base N t + orderedPart N t := by
  unfold net deductions base orderedPart A80N08.residual A78N08.rest A77N08.remaining
    Window78.shortCredit refund
  ring

open private Article169.A79N16.panel_strip from A79N16
open private Article169.A80N08.split_base from A80N08

def live (N : ℕ) (t : ℝ) (z : ℕ × ℕ) : ℝ :=
  if V04.size N z.2 < 0.1953125 then min (R70A01.fee N z) (R70A04.price N z)
  else if V04.size N z.2 < t then 0
  else if R70A01.level N z < 0.55249 then R70A01.fee N z
  else min (R70A01.fee N z) (R70A04.price N z)

def cleanHits (N : ℕ) (z : ℕ × ℕ) : ℝ :=
  ((BP03.orderedHits N z ∩ Base57.clean N).card:ℝ)

def thirdBill (N : ℕ) (t : ℝ) :=
  ∑ z ∈ R70A01.panel N, live N t z * cleanHits N z

private theorem point {t : ℝ} (ht : 0.216 ≤ t) (z : ℕ × ℕ) :
    R70A01.fee N z * cleanHits N z +
      (if ¬ V04.size N z.2 < t ∧ R70A01.level N z < 0.55249 then
        Panel74.residue N z * BP03.orderedActual N z else 0) ≤
    live N t z * cleanHits N z + Panel74.residue N z * BP03.orderedActual N z +
      (if 0.1953125 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.216 then
        R70A04.price N z * Anchor57.actual N z else 0) +
      (if 0.216 ≤ V04.size N z.2 ∧ V04.size N z.2 < t then
        R70A04.price N z * Anchor57.actual N z else 0) := by
  have hc : cleanHits N z ≤ BP03.orderedActual N z :=
    Nat.cast_le.mpr (card_le_card inter_subset_left)
  have hp := hc.trans ((BP03.orderedActual_le_primeActual N z).trans (BP03.primeActual_le_actual N z))
  have hr := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ Panel74.residue N z from le_max_left _ _)
  have h0 : 0 ≤ V04.size N z.1 :=
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hx := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ R70A04.price N z from div_nonneg (le_max_left _ _) (by linarith only [h0]))
  have hm : R70A01.fee N z - Panel74.residue N z =
      min (R70A01.fee N z) (R70A04.price N z) := by
    unfold Panel74.residue
    rcases le_total (R70A01.fee N z) (R70A04.price N z) with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),sub_zero,min_eq_left h]
    rw [max_eq_right (sub_nonneg.mpr h),min_eq_right h]
    ring
  have hc0 : 0 ≤ cleanHits N z := Nat.cast_nonneg _
  have hw := mul_le_mul_of_nonneg_right
    (min_le_right (R70A01.fee N z) (R70A04.price N z)) hc0
  rw [← hm] at hw
  unfold live
  rw [← hm]
  by_cases hl : V04.size N z.2 < 0.1953125
  · have h := show V04.size N z.2 < 0.216 by linarith only [hl]
    simp only [hl,ite_true,h.trans_le ht,not_true, false_and,not_le.mpr hl,not_le.mpr h,ite_false]
    linarith only [hr]
  by_cases hu : V04.size N z.2 < t
  · by_cases hh : V04.size N z.2 < 0.216
    · simp only [hl,ite_false,hu,not_true,false_and,le_of_not_gt hl,hh,not_le.mpr hh,
        true_and,ite_true]
      linarith only [hr,hx,hw]
    · simp only [hl,ite_false,hu,not_true,false_and,le_of_not_gt hl,hh,le_of_not_gt hh,
        true_and,ite_true]
      linarith only [hr,hx,hw]
  have hh := ht.trans (le_of_not_gt hu)
  by_cases h : R70A01.level N z < 0.55249 <;>
    simp only [hl,hu,ite_false,h,not_false_eq_true,true_and,and_false,ite_true,not_lt.mpr hh] <;>
    linarith only [hr]

theorem charge_three (hn : threshold ≤ N) (he : Even N) {t : ℝ}
    (ht : 0.216 ≤ t ∧ t ≤ 0.2945) :
    R66A11.rankWeight N 3 + orderedPart N t +
      0.13074 * ((Side75A15.collisions N).card:ℝ) ≤
      thirdBill N t + collected N t := by
  have ha := sum_le_sum (s := R70A01.panel N) (fun z _ ↦ point (N:=N) ht.1 z)
  simp only [sum_add_distrib,← sum_filter] at ha
  change (∑ z ∈ R70A01.panel N, R70A01.fee N z * cleanHits N z) + orderedPart N t ≤
    thirdBill N t + (∑ z ∈ R70A01.panel N, Panel74.residue N z * BP03.orderedActual N z) +
      B76N08.amount N false + A77N08.base N t at ha
  have h3 : R66A11.rankWeight N 3 =
      ∑ z ∈ R70A01.panel N, R70A01.fee N z * cleanHits N z :=
    R70A01.distribution hn (fun w _ ↦ w)
  rw [← h3,← sum_filter_add_sum_filter_not (R70A01.panel N)
    (fun z ↦ V04.size N z.2 < 0.1165)] at ha
  unfold collected Panel74.tail
  linarith only [ha,Article169.A79N16.panel_strip hn he,
    B76N08.split_bill hn,Article169.A80N08.split_base hn ht]

/-- After cancellation the ordered third-rank bill vanishes throughout
[0.1953125,t), and ignores all hits outside the clean set. -/
theorem net_support (hn : threshold ≤ N) (he : Even N) {t : ℝ}
    (ht : 0.216 ≤ t ∧ t ≤ 0.2945) :
    net N t + deductions N t + 0.13074 * ((Side75A15.collisions N).card:ℝ) ≤
      thirdBill N t + R66A11.rankWeight N 4 + ∑ p ∈ Base57.clean N \ single N, due N p := by
  linarith only [net_exact N t,base_exact N t,charge_three hn he ht]

theorem net_tariff (hn : threshold ≤ N) (he : Even N) {t : ℝ}
    (ht : 0.216 ≤ t ∧ t ≤ 0.2945) :
    net N t + deductions N t + 0.13074 * ((Side75A15.collisions N).card:ℝ) +
      (1000/283) * (∑ p ∈ active N 4, sidePay N p) ≤
      thirdBill N t + ((active N 4).card:ℝ) + ∑ p ∈ Base57.clean N \ single N, rate N p := by
  linarith only [net_exact N t,signed_base hn t,charge_three hn he ht,fourth_side hn]

#print axioms net_support
#print axioms net_tariff

end Support
#print axioms realized_ge
#print axioms refund_nn
#print axioms shortSaving_lower
#print axioms pairSaving_lower
end Article169.A81N08
