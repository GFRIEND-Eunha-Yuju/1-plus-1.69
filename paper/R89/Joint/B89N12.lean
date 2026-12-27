import Close88
import A88N08
import A88N12
import A88N17

/-! Pay for side pairs and medium marks at their observed multiplicities.
Keep the two prices signed until after the free-row identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.B89N12
open Finset Real Charge55 Sift Base57 BQ16
open A81N07 (u stage)
open A85N11 (adjusted)
open Close86 (gap)
open C86N01 (blank)
open A86N11 (countPairs)
open A88N14 (unusedError)
open A88N11 (signedSaving)
variable {N p : ℕ}

section Common
open A85N12 (Account)
open private Article169.A79N13.pure00 Article169.A79N13.local_debits from A79N13
open private Article169.A77N04.tailFee Article169.A77N04.tail_nn from A77N04

/-- Both the residual and the local pair corrections use the same three
layers. This estimate keeps the old R88 allowance for all unused errors. -/
private theorem common_at (a : Account N) (hn : threshold ≤ N) (he : Even N)
    (h : Bias79.error N (modulus a.B) a.Y ≤ 1.011e-61 * H N) :
    unusedError N + 0.1225 * A79N13.sideErr N ≤ 4e-12 * H N := by
  have ha := A85N12.joint_fine a hn he
  unfold A85N12.fee at ha
  have h4 : 0 ≤ A85N12.net a 4 := sum_nonneg fun _ _ => abs_nonneg _
  unfold unusedError
  linarith only [ha,h4,h,A85N12.split_net a,A79N13.anchorErr_nonneg N,P13.hpos (above hn)]

theorem common (hn : threshold ≤ N) (he : Even N) :
    unusedError N + 0.1225 * A79N13.sideErr N ≤ 4e-12 * H N := by
  obtain ⟨a,h⟩ := A88N12.full_account hn he
  exact common_at a hn he h

/-- Use the same model in the marked-layer cancellation, the triple
payment and the return of unused errors. -/
theorem common_direct (hn : threshold ≤ N) (he : Even N) :
    0.4451106878108 * H N + Balance87.credit N + unusedError N + 0.1225 * A79N13.sideErr N <
      Balance78.charge N - Balance78.rebate N - 0.356 * A78N17.plus00 N + 0.178 * gap N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  unfold Balance87.credit Balance87.productSlack C86N18.retained B81N20.margin Close86.gap
  linarith only [A88N12.tight_account a hn he ha,common_at a hn he ha,A85N12.balance a hn he,
    A79N04.book hn,Balance78.separate hn,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms common_direct

open private Article169.A78N13.same Article169.A78N13.mixed Article169.A78N13.debit
  Article169.A78N13.sieve Article169.A78N13.nn from A78N13
open private Article169.BQ16.diag_eq from Route60.Q16
open private Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open private Article169.A88N17.fee_cap from A88N17
open private Article169.Next75A17.base_id from Next75A17

theorem diagonal (hn : threshold ≤ N) (he : Even N) :
    0.093634 * H N ≤ BQ16.diag N 1 ∧ BQ16.diag N 2 ≤ 0.113660 * H N := by
  have hp := P13.hpos (above hn)
  constructor
  · linarith only [Article169.A77N17.new11 hn he,Article169.A88N17.fee_cap hn he 2,
      Article169.Next75A17.base_id N,R71A08.base_tight hn he,hp,
      div_nonneg hp.le (log_natCast_nonneg N)]
  rw [Article169.BQ16.diag_eq N (by decide : 2 < 3)]
  refine (Article169.A78N13.sieve hn he (Article169.A78N13.same N 2)).trans ?_
  linarith only [
    (A81N13.values hn he).2.2,Article169.A79N13.local_debits N,
    Article169.A78N13.nn N (Article169.A78N13.same N 1),
    Article169.A78N13.nn N (Article169.A78N13.mixed N),common hn he,A88N14.unused_nn N,hp]

end Common

def pairCharge (N : ℕ) := 0.0935 * BQ16.diag N 1 + 0.108 * BQ16.cross N 1 2 +
  0.1225 * BQ16.diag N 2
def medium (N : ℕ) := ∑ p ∈ stage N, C86N02.debit N p

theorem pair_exact (N : ℕ) : pairCharge N =
    (∑ p ∈ V20.survivors N, A85N11.pair N p) + 0.0221 * countPairs N := by
  simp only [pairCharge,A85N11.pair,countPairs,BQ16.diag,BQ16.cross,sum_add_distrib,← mul_sum]
  ring

theorem pair_tilt (hn : threshold ≤ N) (he : Even N) :
    pairCharge N ≤ 0.108 * countPairs N + 0.000290377 * H N := by
  unfold pairCharge countPairs
  linarith only [(diagonal hn he).1,(diagonal hn he).2]

/-- The observed two-price functional.  Neither the medium-prime envelope
nor the pair upper sieve has been charged in this inequality. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.4451106878108 * H N + unusedError N + 0.1225 * A79N13.sideErr N <
      Close87.left N + medium N + pairCharge N + 0.178 * gap N := by
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  rw [pair_exact]
  unfold Close87.left Panel87.credit medium
  linarith only [hs,C86N02.net_identity hn,common_direct hn he]

theorem slope (hn : threshold ≤ N) (he : Even N) :
    0.36000694413 * H N + unusedError N <
      Close87.left N + 0.108 * countPairs N + 0.178 * gap N := by
  have h := joint hn he
  unfold medium at h
  linarith only [h,pair_tilt hn he,A88N14.stage_price hn he,A79N13.sideErr_nonneg N,
    P13.hpos (above hn)]

theorem flat (hn : threshold ≤ N) (he : Even N) :
    0.30959053326 * H N + unusedError N < Close87.left N + 0.178 * gap N := by
  have h := joint hn he
  rw [pair_exact] at h
  unfold medium at h
  linarith only [h,A88N14.pairs hn he,A88N14.stage_price hn he,P13.hpos (above hn)]

#print axioms common
#print axioms diagonal
#print axioms pair_exact
#print axioms pair_tilt
#print axioms joint
#print axioms slope
#print axioms flat

section Signed
open Unified77 (free)
open A88N08 (value)
open A88N11 (keep)
open A88N13 (rebate earned)
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A81N07.mid_cnt Article169.A81N07.free_sub from A81N07

/-- Distinct side-bearing free rows unobstructed by any medium prime.
Rows with two side primes are still counted exactly once here. -/
def unmixed (N : ℕ) := (free N).filter fun p => 0 < Base60.b N p ∧ u N p = 0

private theorem payment (hn : threshold ≤ N) (hf : p ∈ free N) :
    value N p + keep N p + rebate N p =
    (if p ∈ blank N then adjusted N p else 0) +
    (if 0 < Base60.b N p ∧ u N p = 0 then (0.178:ℝ) else 0) := by
  have hblank : p ∈ blank N ↔ 0 < adjusted N p ∧ Base60.b N p = 0 ∧ u N p = 0 := by
    simp only [blank,B86N11.thin,A85N11.live,mem_filter,hf,true_and]
    constructor
    · rintro ⟨⟨h,_⟩,h'⟩
      exact ⟨h,h'⟩
    rintro ⟨h,h'⟩
    exact ⟨⟨h,by omega⟩,h'⟩
  by_cases hu : u N p = 0
  · by_cases hz : Base60.b N p = 0
    · have hm : (C86N02.marks N p).card = 0 := (Article169.A81N07.mid_cnt hn p).trans hu
      have hd : C86N02.debit N p = 0 := by
        rw [C86N02.debit,card_eq_zero.mp hm,sum_empty]
      have hx := A85N11.adjusted_eq hf hn
      rw [C86N02.raw_split hn hf] at hx
      have hv := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
      have hy : countAt N p 2 = 0 := by omega
      simp [hd,A81N07.hits,hz,hu,hy] at hx
      simp [value,keep,rebate,hblank,hz,hu]
      split
      · rename_i h
        rw [max_eq_right (by linarith only [h])]
        linarith only [hx]
      · rename_i h
        rw [max_eq_left (by linarith only [h])]
        linarith only [hx]
    have hb : 0 < Base60.b N p := Nat.pos_of_ne_zero hz
    simp [value,keep,rebate,hblank,hz,hu,hb]
  have hl : (1:ℝ) ≤ u N p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu
  simp [value,keep,rebate,hblank,hu,max_eq_left (sub_nonneg.mpr hl)]
  ring

/-- The entire mixed class contributes zero to the constant term,
not its positive part. Multiplicity beyond one survives with a minus sign. -/
theorem exact_unmixed (hn : threshold ≤ N) :
    Close87.left N + signedSaving N + earned N + 0.178 * countPairs N =
      Cut87.bill N (blank N) + 0.178 * (unmixed N).card := by
  have ht := sum_congr (s₁:=free N) rfl fun p hp => payment hn hp
  have hb : (free N).filter (fun p => p ∈ blank N) = blank N := by
    ext p
    rw [mem_filter,and_iff_right_of_imp]
    intro h
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  simp only [sum_add_distrib,← sum_filter,hb,sum_const,nsmul_eq_mul] at ht
  have hv := A88N08.exact_left hn
  unfold A88N08.kept A88N08.outside at hv
  unfold signedSaving earned Cut87.bill unmixed
  linarith only [ht,hv]

theorem clean_budget (hn : threshold ≤ N) (he : Even N) :
    0.38269624 * H N + signedSaving N + earned N + unusedError N <
      Cut87.bill N (blank N) + 0.178 * (unmixed N).card + 0.178 * gap N := by
  linarith only [exact_unmixed hn,slope hn he,C86N08.pairs_lower hn he,P13.hpos (above hn)]

end Signed
#print axioms exact_unmixed
#print axioms clean_budget

section Anchor
open private Article169.C86N08.excluded from C86N08
open private Article169.Side75A17.side_explicit_local from Side75A17
open private Article169.R70A16.loss from R70A16
open private Article169.A85N06.mixed_loss from A85N06

theorem stage_cut (hn : threshold ≤ N) (he : Even N) :
    countPairs N ≤ C86N08.stagePairs N + 0.13981 * H N := by
  have hl : Article169.R70A16.loss N (fun k => 4 ≤ k ∧ k ≤ 6) ≤ Next75A17.tripleErr N := by
    unfold Article169.R70A16.loss Next75A17.tripleErr
    refine sum_le_sum fun t _ => ?_
    split
    · exact le_rfl
    exact abs_nonneg _
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hx : 0 ≤ B81N10.extraErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [Article169.C86N08.excluded N,hl,hs,ht,hx,
    Article169.Side75A17.side_explicit_local hn he,Article169.A85N06.mixed_loss hn he,
    R71A10.scale_sharp hn he,P13.hpos (above hn)]

end Anchor

section Mixed
open A88N11 (cap)
open Unified77 (free)
open A88N13 (rebate earned)
open B86N11 (mixedRows overlap)
open private Article169.A88N11.cap_nn from A88N11
open private Article169.A81N07.free_sub from A81N07
open private Article169.BQ16.side_eq from Route60.Q16

/-- Mixed rows retain their full linear slack when they have at most
three side primes. Rows with no side primes keep the repeated marks. -/
def savingAt (N p : ℕ) :=
  if Base60.b N p = 0 then rebate N p else
    max (0.178 - 0.05085 * (Base60.b N p:ℝ)) 0 * u N p

def saving (N : ℕ) := ∑ p ∈ free N, savingAt N p

theorem saving_nonneg (N p : ℕ) : 0 ≤ savingAt N p := by
  unfold savingAt rebate
  split
  · exact mul_nonneg (by norm_num) (le_max_right _ _)
  exact mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)

private theorem check : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 1 ≤ b →
    17800 + 5085*(b*t) + 17800*b.choose 2 ≤
       17800*b + 17800*b.choose 3 + 17800*t ∧
    1 + b.choose 2 ≤ b + b.choose 3 := by decide +kernel

private theorem mixed_point (hn : threshold ≤ N) (hf : p ∈ free N) :
    (if 0 < Base60.b N p ∧ u N p = 0 then (0.178:ℝ) else 0) +
      0.05085 * A81N07.hits N p + savingAt N p ≤ cap N p + rebate N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hv := Article169.BQ16.side_eq hs
  have hh : Base60.b N p + u N p ≤ 11 := by
    unfold u
    have := Clip76.cap hs
    omega
  by_cases hz : Base60.b N p = 0
  · simp [savingAt,A81N07.hits,cap,hz]
  have hb : 0 < Base60.b N p := Nat.pos_of_ne_zero hz
  have ht := check (Base60.b N p) (mem_range.mpr (by omega))
    (u N p) (mem_range.mpr (by omega)) hh hb
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr ht.1
  have h2 := Nat.cast_le (α:=ℝ) |>.mpr ht.2
  push_cast at h1 h2
  have hu : (if 0 < Base60.b N p ∧ u N p = 0 then (0.178:ℝ) else 0) =
      0.178 * (1 - (u N p:ℝ)) + rebate N p := by
    by_cases h : u N p = 0
    · simp [h,hb,rebate]
    have hpos : (1:ℝ) ≤ u N p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    simp [h,rebate,max_eq_left (sub_nonneg.mpr hpos)]
    ring
  rw [hu,savingAt,ite_eq_right hz,A81N07.hits,cap]
  rcases le_total (0.178 - 0.05085 * (Base60.b N p:ℝ)) 0 with h|h
  · rw [max_eq_right h]
    linarith only [h1]
  rw [max_eq_left h]
  linarith only [h2]

theorem side_joint (hn : threshold ≤ N) :
    Close87.left N + signedSaving N + saving N + 0.178 * countPairs N +
      0.05085 * (∑ p ∈ free N, A81N07.hits N p) ≤
      Cut87.bill N (blank N) + ∑ p ∈ stage N, cap N p := by
  have hs : free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have hc := sum_le_sum_of_subset_of_nonneg hs (f:=cap N)
    (fun _ hp _ => Article169.A88N11.cap_nn (mem_filter.mp hp).1)
  have ht := sum_le_sum (s:=free N) fun _ hp => mixed_point hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at ht
  have hv := exact_unmixed hn
  unfold unmixed earned at hv
  unfold saving
  linarith only [hv,hc,ht]

theorem overlap_rebate (hn : threshold ≤ N) : 1.428 * overlap N ≤ saving N := by
  have hm : mixedRows N ⊆ free N := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  unfold overlap saving
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hm (fun p _ _ => saving_nonneg N p))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hb,hu⟩ := mem_filter.mp hp
  obtain ⟨hf,ha⟩ := mem_filter.mp hl
  norm_num [savingAt,hb,hu]
  rcases (A85N11.active hn hf ha).2 with h|h|h
  · omega
  · have := h.2.2
    rw [hu] at this
    norm_num at this
    linarith
  omega

#print axioms stage_cut
#print axioms side_joint
#print axioms overlap_rebate
end Mixed

section Transfer
open C86N08 (stagePairs)
open Cut87 (bill)
open B86N11 (overlap)
open A88N14 (unused_nn)

/-- The two side-pair moments have different supports. They can both
be retained, along with the slack on the mixed rows. -/
theorem side (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + signedSaving N + saving N +
    0.178 * countPairs N + 0.178 * stagePairs N ≤
      bill N (blank N) + 0.500417719 * H N := by
  have h3 := (sum_le_sum_of_subset_of_nonneg (s:=stage N) (t:=V20.survivors N)
    (f:=fun p => ((Base60.b N p).choose 3:ℝ)) (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
    (C86N03.cube_upper hn he)
  have h := side_joint hn
  simp only [A88N11.cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  have hu := C86N08.singles_upper hn he
  unfold C86N08.singles at hu
  unfold stagePairs
  linarith only [h,hu,h3,A86N11.incidence hn he,P13.hpos (above hn)]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Bill88.saved N + saving N +
      0.178 * countPairs N + 0.178 * stagePairs N ≤ 0.897918919 * H N := by
  have h : A88N11.inner N ⊆ A88N10.target N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨hr,(mem_filter.mp hb).2.1⟩
  have ht : bill N (A88N11.inner N) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg h fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  have hb : blank N ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
    have := (mem_filter.mp h).2.2
    omega
  have hs : bill N (Cut87.plain N \ blank N) - Panel87.credit N +
      bill N (blank N) = Close87.left N := by
    change _ = bill N (Cut87.plain N) - Panel87.credit N
    unfold bill
    rw [sum_sdiff_eq_sub hb]
    ring
  unfold Bill88.saved
  linarith only [side hn he,A88N10.zero_bill hn he,A88N11.panel_split N,ht,hs]

/-- All three summands are simultaneously available, not alternative
estimates for the same refund. -/
def receipts (N : ℕ) := Bill88.saved N + unusedError N + saving N

theorem receipts_lower (hn : threshold ≤ N) :
    Bill88.saved N + unusedError N + 1.428 * overlap N ≤ receipts N := by
  unfold receipts
  exact add_le_add le_rfl (overlap_rebate hn)

/-- Cancel the positive and negative occurrences of the pair count.
A full .178 remains for the stage, in addition to .070 on all pairs. -/
theorem simultaneous (hn : threshold ≤ N) (he : Even N) :
    receipts N + 0.070 * countPairs N + 0.178 * stagePairs N <
      0.6146046707564 * H N + 0.178 * gap N := by
  unfold receipts
  linarith only [slope hn he,absolute hn he,Bill88.paid hn he]

theorem refund_bound (hn : threshold ≤ N) (he : Even N) :
    receipts N < 0.5590713 * H N + 0.178 * gap N := by
  linarith only [simultaneous hn he,C86N08.pairs_lower hn he,
    C86N08.stage_lower hn he,P13.hpos (above hn)]

/-- A conditional statement about the target, with no extra hypotheses
on the distribution of primes. A failure near .32 must have high prices
in both directions yet small mixed refunds. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hl : Close87.left N ≤ 0.32 * H N + unusedError N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.3704 * H N < countPairs N ∧
    0.23059 * H N < stagePairs N ∧
    0.0744 * H N < medium N ∧
    Close87.net N + Bill88.saved N + saving N < 0.790943 * H N ∧
    receipts N < 0.54764 * H N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  have hp := P13.hpos (above hn)
  have h1 : 0.3704 * H N < countPairs N := by linarith only [hl,hg,slope hn he,hp]
  have h2 : 0.23059 * H N < stagePairs N := by linarith only [h1,stage_cut hn he]
  refine ⟨h1,h2,?_,?_,?_⟩
  · have h := joint hn he
    rw [pair_exact] at h
    linarith only [hl,hg,h,hp,A88N14.pairs hn he]
  · linarith only [absolute hn he,h1,h2,hp]
  linarith only [simultaneous hn he,h1,h2,hg,hp]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : 0.5590713 * H N ≤ receipts N ∨
      Close87.left N ≤ 0.30959053326 * H N + unusedError N ∨
      (Close87.left N ≤ 0.32 * H N + unusedError N ∧
       (countPairs N ≤ 0.3704 * H N ∨ stagePairs N ≤ 0.23059 * H N ∨
        medium N ≤ 0.0744 * H N ∨ 0.54764 * H N ≤ receipts N))) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  rcases h with h|h|⟨hl,h⟩
  · linarith only [refund_bound hn he,h,hg]
  · linarith only [flat hn he,h,hg]
  obtain ⟨h1,h2,h3,_,h4⟩ := obstruction hn he hl hd
  rcases h with h|h|h|h
  · exact h1.not_ge h
  · exact h2.not_ge h
  · exact h3.not_ge h
  exact h4.not_ge h

#print axioms side
#print axioms absolute
#print axioms receipts_lower
#print axioms simultaneous
#print axioms refund_bound
#print axioms obstruction
#print axioms point
end Transfer

section Profile
open Unified77 (free)
open C86N08 (stagePairs singles)
open Cut87 (bill)

def triples (N : ℕ) := ∑ p ∈ stage N, ((Base60.b N p).choose 3:ℝ)

private theorem triples_le (hn : threshold ≤ N) (he : Even N) :
    triples N ≤ 0.072005 * H N :=
  (sum_le_sum_of_subset_of_nonneg (s:=stage N) (t:=V20.survivors N)
    (f:=fun p => ((Base60.b N p).choose 3:ℝ)) (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
    (C86N03.cube_upper hn he)

/-- Keep the three unspent incidence bounds on their own domains.
This version does not include the price of any removed rows. -/
def profile (N : ℕ) := signedSaving N + saving N + unusedError N +
  0.178 * (2.7829312 * H N - singles N) + 0.178 * (0.072005 * H N - triples N) +
  0.05085 * ((∑ p ∈ free N, A81N07.hits N p) - 0.152623892813 * H N)

theorem profile_lower (hn : threshold ≤ N) (he : Even N) :
    signedSaving N + 1.428 * B86N11.overlap N + unusedError N ≤ profile N := by
  unfold profile
  linarith only [overlap_rebate hn,triples_le hn he,C86N08.singles_upper hn he,A86N11.incidence hn he]

theorem profile_joint (hn : threshold ≤ N) (he : Even N) :
    profile N + 0.070 * countPairs N + 0.178 * stagePairs N <
      0.60292467267 * H N + 0.178 * gap N := by
  have h := side_joint hn
  simp only [A88N11.cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  unfold profile singles triples stagePairs
  linarith only [h,slope hn he,A88N11.bare hn he,P13.hpos (above hn)]

theorem profile_bound (hn : threshold ≤ N) (he : Even N) :
    profile N < 0.54739131 * H N + 0.178 * gap N := by
  linarith only [profile_joint hn he,C86N08.pairs_lower hn he,
    C86N08.stage_lower hn he,P13.hpos (above hn)]

theorem profile_point (hn : threshold ≤ N) (he : Even N)
    (h : 0.54739131 * H N ≤ profile N ∨
      (Close87.left N ≤ 0.321 * H N + unusedError N ∧
       (countPairs N ≤ 0.361 * H N ∨ stagePairs N ≤ 0.221 * H N ∨
        medium N ≤ 0.0734 * H N ∨ 0.538283 * H N ≤ profile N))) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  by_contra! hd
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  rcases h with h|⟨hl,h⟩
  · linarith only [profile_bound hn he,h,hg]
  have hp := P13.hpos (above hn)
  have h1 : 0.361 * H N < countPairs N := by linarith only [hl,hg,slope hn he,hp]
  have h2 : 0.22119 * H N < stagePairs N := by linarith only [h1,stage_cut hn he]
  rcases h with h|h|h|h
  · exact h1.not_ge h
  · linarith only [h2,h,hp]
  · have hj := joint hn he
    rw [pair_exact] at hj
    linarith only [hj,hg,h,hl,A88N14.pairs hn he,hp]
  linarith only [profile_joint hn he,h1,h2,hg,hp,h]

#print axioms saving_nonneg
#print axioms profile_lower
#print axioms profile_joint
#print axioms profile_bound
#print axioms profile_point
end Profile
end Article169.B89N12
