import Close88
import A88N12
import A88N08
import A88N06

/-! Joint signed moments of the side and medium bands. On the true
logarithmic support the incidence price can be raised without consuming
any part of the late prime refund. All sums below are finite. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.B89N20
open Finset Real Sift Charge55 BQ16 Base57
open V04 (size)
open A81N07 (stage u hits)
open Base60 (b)
open Unified77 (free)
open A85N11 (adjusted)
open C86N01 (blank)
open A88N08 (value)
open A88N11 (cap keep signedSaving)
open Cut87 (bill)
open private Article169.A88N11.cap_nn from A88N11
open private Article169.A81N07.free_sub Article169.A81N07.mid_cnt from A81N07
open private Article169.BQ16.side_eq from Route60.Q16
variable {N p : ℕ}

open private Article169.B76N16.sizes Article169.B76N16.Y Article169.B76N16.sides
  Article169.B76N16.d5 Article169.B76N16.limits from B76N16
open private Article169.A76N16.hit Article169.A76N16.sides Article169.A76N16.d12
  Article169.A76N16.d34 from A76N16
open private Article169.Next75A18.limits from Next75A18

theorem support (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    1050 * b N p + 1345 * u N p ≤ 10000 := by
  have hw := Article169.B76N16.sizes hn hp
  have ha : 0 ≤ ∑ q ∈ Anchor57.start N p, size N q :=
    sum_nonneg fun _ _ => div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  have ho : 0.105 * Base60.b N p ≤ ∑ q ∈ Base60.off N p, size N q := by
    rw [BQ01.card hp,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    exact (Article169.B76N16.limits
      (show q ∈ Article169.B76N16.sides N p from mem_union_left _ (mem_union_left _ hq))).1
  have ht (i : ℕ) (hi : i ∈ Ico 3 6) : 0.1345 * BQ16.countAt N p i ≤
      ∑ q ∈ Article169.A76N16.hit N p i, size N q := by
    change (0.1345:ℝ) * ((Article169.A76N16.hit N p i).card:ℝ) ≤ _
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have hl := (Article169.Next75A18.limits hn (by omega : i < 16) (mem_filter.mp hq).1).1
    interval_cases i <;> norm_num [Range52.edge,Tables.edges,List.getD] at hl <;> linarith
  rw [Article169.B76N16.Y,Article169.B76N16.sides,sum_union (Article169.B76N16.d5 N p),
    Article169.A76N16.sides,sum_union (Article169.A76N16.d12 N p),sum_union (Article169.A76N16.d34 N p)] at hw
  have h : 1050 * (b N p:ℝ) + 1345 * (u N p:ℝ) ≤ 10000 := by
    unfold u
    push_cast
    linarith only [ha,hw,ho,ht 3 (by decide),ht 4 (by decide),ht 5 (by decide)]
  exact_mod_cast h

/-- The difference from the joint polynomial. For one side, each
medium occurrence returns .122375 after the incidence charge. -/
def rebate (x y : ℕ) : ℝ :=
  if x = 0 ∧ y = 0 then 0
  else 0.178 * ((x:ℝ) - x.choose 2 + x.choose 3 + y - 1) - 0.055625 * (x*y:ℝ)

private theorem cert : ∀ x ∈ range 10, ∀ y ∈ range 8,
    1050*x + 1345*y ≤ 10000 → 1 ≤ x+y →
    178000 + 178000*x.choose 2 + 55625*(x*y) ≤ 178000*x + 178000*x.choose 3 + 178000*y :=
  by decide +kernel

theorem rebate_nn {x y : ℕ} (hs : 1050*x + 1345*y ≤ 10000) :
    0 ≤ rebate x y := by
  unfold rebate
  split
  · exact le_rfl
  next h =>
    have ht := (Nat.cast_le (α:=ℝ)).mpr
      (cert x (mem_range.mpr (by omega)) y (mem_range.mpr (by omega)) hs (by omega))
    push_cast at ht
    linarith only [ht]

theorem row (hn : threshold ≤ N) (hp : p ∈ free N) :
    value N p + keep N p + rebate (b N p) (u N p) + 0.055625 * hits N p =
      (if p ∈ blank N then adjusted N p else 0) + cap N p := by
  have eq : p ∈ blank N ↔ 0 < adjusted N p ∧ b N p = 0 ∧ u N p = 0 := by
    simp only [blank,B86N11.thin,A85N11.live,mem_filter,hp,true_and]
    constructor
    · rintro ⟨⟨h,_⟩,h'⟩
      exact ⟨h,h'⟩
    rintro ⟨h,h'⟩
    exact ⟨⟨h,by omega⟩,h'⟩
  simp only [eq]
  by_cases h : b N p = 0 ∧ u N p = 0
  · obtain ⟨hb,hu⟩ := h
    have hm : C86N02.marks N p = ∅ :=
      card_eq_zero.mp ((Article169.A81N07.mid_cnt hn p).trans hu)
    have hy : countAt N p 2 = 0 := by
      have := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hp)).1
      omega
    have hv : adjusted N p = value N p := by
      rw [A85N11.adjusted_eq hp hn,C86N02.raw_split hn hp]
      simp [value,C86N02.debit,hm,hits,hb,hu,hy]
    simp [← hv,keep,rebate,hits,cap,hb,hu]
    split
    · rename_i h
      rw [max_eq_right (by linarith only [h]),add_zero]
    next h => rw [max_eq_left (by linarith only [h]),add_neg_cancel]
  simp only [value,keep,rebate,cap,hits,h,and_false,ite_false]
  ring

def refund (N : ℕ) :=
  (∑ p ∈ free N, rebate (b N p) (u N p)) +
  (∑ p ∈ stage N \ free N, cap N p) +
  0.178 * ∑ p ∈ V20.survivors N \ stage N, ((b N p).choose 3:ℝ)

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N := by
  unfold refund
  exact add_nonneg (add_nonneg
    (sum_nonneg fun _ hp => rebate_nn (support hn (mem_inter.mp (Support77.clean hn hp)).1))
    (sum_nonneg fun _ hp => Article169.A88N11.cap_nn (mem_filter.mp (mem_sdiff.mp hp).1).1))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _))

theorem identity (hn : threshold ≤ N) :
    Close87.left N + signedSaving N + refund N + 0.178 * A86N11.countPairs N +
      0.055625 * (∑ p ∈ free N, hits N p) =
    bill N (blank N) + 0.178 * (C86N08.singles N - C86N08.stagePairs N + B76N18.cube N) := by
  have hs : free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have ht : stage N ⊆ V20.survivors N := filter_subset _ _
  have hb : (free N).filter (fun p => p ∈ blank N) = blank N := by
    ext p
    rw [mem_filter,and_iff_right_of_imp]
    intro h
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have h := sum_congr (s₁:=free N) rfl (fun p hp => row hn hp)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hb] at h
  have hc : (∑ p ∈ stage N, cap N p) =
      0.178 * (C86N08.singles N - C86N08.stagePairs N +
        ∑ p ∈ stage N, ((b N p).choose 3:ℝ)) := by
    simp only [cap,← mul_sum,sum_add_distrib,sum_sub_distrib,C86N08.singles,C86N08.stagePairs]
  have hx := A88N08.exact_left hn
  unfold A88N08.kept A88N08.outside at hx
  rw [refund,sum_sdiff_eq_sub hs,sum_sdiff_eq_sub ht]
  unfold signedSaving bill B76N18.cube
  linarith only [h,hc,hx]

#print axioms identity
#print axioms refund_nn

section First
open GoldbachBelowTwo.Sieve
open private Article169.A81N07.rad Article169.A81N07.facts from A81N07
open private Article169.A78N02.scale from A78N02
open private Article169.A88N12.grid_error from A88N12
open private Article169.C86N08.rho Article169.C86N08.mass Article169.C86N08.factor
  Article169.C86N08.err Article169.C86N08.surface from C86N08
local notation "rad" => Article169.A81N07.rad

theorem singles (hn : threshold ≤ N) (he : Even N) : C86N08.singles N ≤ 2.782744962855055 * H N := by
  have grid : (∑ q ∈ A81N07.left N, Article169.C86N08.err N q) ≤ 0.000000107 * H N := by
    refine Article169.A88N12.grid_error hn he _ ?_ (Article169.C86N08.mass hn)
    intro q hq
    obtain ⟨pr,hc,hs,hu⟩ := Article169.A81N07.facts hn hq
    exact ⟨pr.pos,hc,V04.coprime_small pr hs,by linarith only [hu]⟩
  rw [C86N08.transpose hn]
  have ht : ∀ q ∈ A81N07.left N, V04.restricted N 0.105 (fun _ => 1) q ≤
      T09.X N * Q11.density (small N 0.105) * Article169.C86N08.factor N q + Article169.C86N08.err N q := by
    intro q hq
    have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) q (rad N q)).2
    have hi' := sub_le_iff_le_add'.mp (le_abs_self
      (Kernel53.test true N q 0.105 (rad N q) (Kernel53.realAP N) -
       Ideal53.price true N q 0.105 (rad N q) (T09.X N)))
    refine (hi.trans hi').trans (add_le_add ?_ le_rfl)
    unfold Ideal53.price Article169.C86N08.factor
    rw [← Article169.C86N08.rho hn hq]
    exact le_of_eq (by ring)
  have h := sum_le_sum ht
  rw [sum_add_distrib,← mul_sum] at h
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le
  have hm := mul_le_mul_of_nonneg_left (Article169.C86N08.surface hn) hx
  linarith only [h,hm,grid,Article169.A78N02.scale hn he,P13.hpos (above hn)]

#print axioms singles
end First

/-- Preserve the nonnegative losses on the priced moments. -/
def slack (N : ℕ) :=
  0.178 * ((2.782744962855055 * H N - C86N08.singles N) +
    (C86N08.stagePairs N - 0.184517233 * H N) + (0.072005 * H N - B76N18.cube N)) +
  0.055625 * ((∑ p ∈ free N, hits N p) - 0.152623892813 * H N)

theorem slack_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ slack N := by
  unfold slack
  linarith only [singles hn he,C86N08.stage_lower hn he,
    C86N03.cube_upper hn he,A86N11.incidence hn he]

theorem side (hn : threshold ≤ N) :
    Close87.left N + signedSaving N + refund N + slack N + 0.178 * A86N11.countPairs N =
      bill N (blank N) + 0.466811721876476665 * H N := by
  unfold slack
  linarith only [identity hn]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Bill88.saved N + refund N + slack N +
      0.178 * (A86N11.countPairs N - 0.324132908 * H N) ≤ 0.806617264252476665 * H N := by
  have ha : blank N ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
    have := (mem_filter.mp h).2.2
    omega
  have h : A88N11.inner N ⊆ A88N10.target N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨hr,(mem_filter.mp hb).2.1⟩
  have ht : bill N (A88N11.inner N) ≤ 0.3975012 * H N :=
    le_trans (sum_le_sum_of_subset_of_nonneg h (fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le)) (A88N10.zero_bill hn he)
  have hx := A88N11.panel_split N
  have hh := side hn
  change bill N (Cut87.plain N) - Panel87.credit N + _ + _ + _ + _ = _ at hh
  unfold Bill88.saved
  unfold bill at hx hh ht ⊢
  rw [sum_sdiff_eq_sub ha] at hx
  linarith only [hx,hh,ht]

open private Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open private Article169.Next75A17.fee Article169.Next75A17.base_id from Next75A17
open private Article169.A85N06.mixed_loss from A85N06

/-- Shared error for the three labels. The cubic term already belongs to
signedSaving, so it has to be excluded from this lower bound. -/
def pairFee (N : ℕ) := Balance78.spent N - 0.0115 * Fine66.cube N 2

theorem pair_floor (hn : threshold ≤ N) (he : Even N) :
    0.02305495 * H N ≤ pairFee N := by
  have hf : (∑ k ∈ ({2,5,8} : Finset ℕ), Article169.Next75A17.fee N k) ≤
      Next75A17.pairErr N := by
    unfold Article169.Next75A17.fee Next75A17.pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  norm_num [sum_insert] at hf
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hx : 0 ≤ B81N10.extraErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hh (k : ℕ) : 0 ≤ Article169.Next75A17.fee N k := sum_nonneg fun _ _ => abs_nonneg _
  rw [pairFee,Balance78.spent_eq]
  linarith only [hf,hs,ht,hx,hh 5,hh 8,Article169.A85N06.mixed_loss hn he,
    Article169.A77N17.new11 hn he,Article169.A77N17.new12 hn he,
    Article169.A77N17.new22 hn he,Article169.Next75A17.base_id N,R71A08.base_tight hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem cancel (hn : threshold ≤ N) :
    Balance78.charge N - Balance78.rebate N - 0.356 * A78N17.plus00 N -
        Balance87.credit N + pairFee N =
    Close87.left N + 0.178 * A86N11.countPairs N +
      ∑ p ∈ stage N, C86N02.debit N p := by
  have h := C86N02.signed_identity hn
  unfold A79N08.higher at h
  have h₁ := sum_congr (s₁:=V20.survivors N) rfl fun p hp => A85N11.paid_pair hp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← A86N11.pair_count] at h₁
  change _ + Balance78.spent N = _ + 0.0115 * Fine66.cube N 2 at h₁
  unfold pairFee Close87.left Panel87.credit
  linarith only [h,h₁,C86N02.net_identity hn]

#print axioms absolute
#print axioms pair_floor
#print axioms cancel

section Joint
open GoldbachBelowTwo.Sieve
open A81N07 (right)
open C86N02 (debit rate)
open private Article169.A81N07.rad Article169.A81N07.X Article169.A81N07.facts
  Article169.A81N07.stage_eq from A81N07
open private Article169.C86N02.coeff_eq Article169.C86N02.stageAct Article169.C86N02.jointErr
  Article169.C86N02.rate_nn from C86N02
open private Article169.A88N12.joint_error from A88N12
open private Article169.A88N14.weighted Article169.A88N14.envelope from A88N14
open private Article169.A78N02.scale from A78N02
local notation "rad" => Article169.A81N07.rad
local notation "xScale" => Article169.A81N07.X
local notation "stageAct" => Article169.C86N02.stageAct
local notation "weighted" => Article169.A88N14.weighted

/- Keep the local weighted secants but use the full-amplitude discrepancy. -/
private theorem response (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ stage N, debit N p) ≤ xScale N * (∑ q ∈ right N, weighted N q) +
      0.05025 * (0.000000107 * H N) := by
  have h : (∑ p ∈ stage N, debit N p) = ∑ q ∈ right N, rate N q * stageAct N q := by
    simp only [debit,C86N02.marks,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [Article169.C86N02.stageAct,← V04.sift_mark,expand _ _ _ (is_prime _ _),mul_sum,
      Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  rw [h]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Article169.A88N12.joint_error hn he) (by norm_num)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pq,_,_,hu⟩ := Article169.A81N07.facts hn hq
  have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) q (rad N q)).2
  have hi' := sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N q 0.105 (rad N q) (Kernel53.realAP N) -
      Ideal53.price true N q 0.105 (rad N q) (T09.X N)))
  refine (mul_le_mul_of_nonneg_left (hi.trans hi') (Article169.C86N02.rate_nn hn hq)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by unfold rate; linarith only [hu]) (abs_nonneg _))
  unfold Article169.A81N07.X Ideal53.price Article169.A88N14.weighted
  rw [← Article169.C86N02.coeff_eq pq]
  exact le_of_eq (by ring)


def stageReturn (N : ℕ) :=
  0.084803974300236015 * H N - ∑ p ∈ stage N, debit N p

theorem stage_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ stageReturn N := by
  have hx : 0 ≤ xScale N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have h := mul_le_mul_of_nonneg_left (Article169.A88N14.envelope hn) hx
  have ht := response hn he
  unfold Article169.A81N07.X at h ht
  unfold stageReturn
  linarith only [ht,h,Article169.A78N02.scale hn he]

def pairReturn (N : ℕ) := 0.0507067888733172803005 * H N + 0.1225 * A79N13.sideErr N +
  pairFee N - 0.178 * A86N11.countPairs N

theorem pair_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ pairReturn N := by
  have h := sum_congr (s₁:=V20.survivors N) rfl fun p hp => A85N11.paid_pair hp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← A86N11.pair_count] at h
  change _ + Balance78.spent N = _ + 0.0115 * Fine66.cube N 2 at h
  unfold pairReturn pairFee
  linarith only [h,A88N14.pairs hn he]

theorem pads (hn : threshold ≤ N) (he : Even N) :
    A88N14.unusedError N + 0.1225 * A79N13.sideErr N + 0.178 * A79N13.anchorErr N ≤
      0.0000000000032210881 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h := A85N12.joint_fine a hn he
  have h4 : 0 ≤ A85N12.net a 4 := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h
  unfold A88N14.unusedError
  linarith only [ha,h,h4,A85N12.split_net a,P13.hpos (above hn)]

def recovered (N : ℕ) := pairReturn N + stageReturn N + 0.178 * A79N13.anchorErr N

theorem recovered_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ recovered N :=
  add_nonneg (add_nonneg (pair_nn hn he) (stage_nn hn he))
    (mul_nonneg (by norm_num) (A79N13.anchorErr_nonneg N))

open Close86 (gap)
theorem left (hn : threshold ≤ N) (he : Even N) :
    0.309599924638096396 * H N + A88N14.unusedError N + recovered N <
    Close87.left N + 0.178 * gap N := by
  unfold recovered stageReturn pairReturn
  linarith only [cancel hn,A88N12.direct hn he,pads hn he,P13.hpos (above hn)]

theorem panel (hn : threshold ≤ N) (he : Even N) :
    0.232907228751696396 * H N + A88N14.unusedError N + recovered N <
      Close87.net N + 0.178 * gap N := by
  linarith only [left hn he,Bill88.paid hn he]

theorem survivor (hn : threshold ≤ N) (he : Even N) :
    0.091366864966994180 * H N + recovered N <
      Bill88.net N (Reduce88.survivor N) + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [left hn he,Reduce88.separate hn he,A88N10.central hn he,
    A88N04.quartic hn he,Reduce88.remove_prefix hn he]

/-- Pair count is eliminated before using upper or lower bounds. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    signedSaving N + refund N + slack N + stageReturn N + pairFee N <
      bill N (blank N) + 0.106505008361841900 * H N + 0.178 * gap N := by
  unfold stageReturn
  linarith only [side hn,cancel hn,A88N12.direct hn he]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    signedSaving N + refund N + slack N + stageReturn N <
      0.545963956161841900 * H N + 0.178 * gap N := by
  linarith only [joint hn he,A88N11.bare hn he,pair_floor hn he]

end Joint

#print axioms pads
#print axioms recovered_nn
#print axioms left
#print axioms panel
#print axioms survivor
#print axioms joint
#print axioms margin

namespace LP
/-! The following optimization is over moment majorants, not over
the actual primes. The dual certificate allows the extra lower bound on
the second medium moment as well. The four active cells give a matching
primal witness. This does not assert that such a histogram occurs. -/
def feasible (s p c m v : ℝ) : Prop :=
  0 ≤ s ∧ 0 ≤ p ∧ 0 ≤ c ∧ 0 ≤ m ∧ 0 ≤ v ∧
  ∀ x y : ℕ, 1050*x + 1345*y ≤ 10000 → 1 ≤ x+y →
    0.178 * (1-(y:ℝ)) ≤ s*x - p*x.choose 2 + c*x.choose 3 -
      m*((x:ℝ)*y) - v*y.choose 2

def objective (s p c m v : ℝ) :=
  2.782744962855055*s - 0.184517233*p + 0.072005*c - 0.152623892813*m - 0.005056999*v

theorem certificate : feasible 0.178 0.178 0.178 0.055625 0 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,le_rfl,?_⟩
  intro x y hs ht
  have h := rebate_nn hs
  rw [rebate,ite_eq_right (by omega : ¬(x = 0 ∧ y = 0))] at h
  linarith only [h]

theorem optimum :
    IsLeast {z : ℝ | ∃ s p c m v : ℝ, feasible s p c m v ∧ z = objective s p c m v}
      0.466811721876476665 := by
  refine ⟨⟨_,_,_,_,_,certificate,by norm_num [objective]⟩,?_⟩
  rintro z ⟨s,p,c,m,v,⟨_,_,_,_,hv,h⟩,rfl⟩
  have h1 := h 1 0 (by decide) (by decide)
  have h2 := h 2 0 (by decide) (by decide)
  have h3 := h 3 0 (by decide) (by decide)
  have h4 := h 4 4 (by decide) (by decide)
  norm_num [Nat.choose] at h1 h2 h3 h4
  unfold objective
  linarith only [h1,h2,h3,h4,hv]

end LP

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : 0.545963956161841900 * H N ≤ signedSaving N + refund N + slack N + stageReturn N ∨
      Close87.net N ≤ 0.232907228751696396 * H N + A88N14.unusedError N + recovered N ∨
      Close87.left N ≤ 0.309599924638096396 * H N + A88N14.unusedError N + recovered N ∨
      Bill88.net N (Reduce88.survivor N) ≤ 0.091366864966994180 * H N + recovered N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < Close86.gap N from sub_pos.mp this
  rcases h with h|h|h|h
  · linarith only [margin hn he,h]
  · linarith only [panel hn he,h]
  · linarith only [left hn he,h]
  linarith only [survivor hn he,h]

#print axioms slack_nn
#print axioms LP.optimum
#print axioms sufficient

/- Only the four-prime peak can be removed from the signed side.
The lower cutoff on the small-product triples excludes every side prime. -/
open private Article169.A81N07.side_cnt Article169.A81N07.cnt Article169.A81N07.facts from A81N07

private theorem unmarked {z : ℝ} (hn : threshold ≤ N) (hp : p ∈ C86N05.part N z) :
    b N p = 0 := by
  obtain ⟨ht,r,s,t,pr,ps,pt,hrs,hst,heq,hl,_⟩ := mem_filter.mp hp
  have hs := (mem_inter.mp (Support77.clean hn (mem_filter.mp (mem_filter.mp ht).1).1)).1
  have hb : Base60.b N p = 0 := by
    rw [← Article169.A81N07.side_cnt hn hs,Article169.A81N07.cnt,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    obtain ⟨pq,_,_,hq'⟩ := Article169.A81N07.facts hn hq
    rw [heq] at hd
    have hle : r ≤ q := by
      rcases pq.dvd_mul.mp hd with h|h
      · rcases pq.dvd_mul.mp h with h|h
        · exact ((Nat.prime_dvd_prime_iff_eq pq pr).mp h).symm.le
        exact hrs.le.trans ((Nat.prime_dvd_prime_iff_eq pq ps).mp h).symm.le
      exact (hrs.trans hst).le.trans ((Nat.prime_dvd_prime_iff_eq pq pt).mp h).symm.le
    have hsize : size N r ≤ size N q :=
      div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr hle))
        (log_natCast_nonneg N)
    unfold C86N05.lo at hl
    linarith only [hl,hsize,hq']
  exact hb

theorem removed_eq (hn : threshold ≤ N) : A88N11.removed N = C86N04.peak N := by
  ext p
  constructor
  · intro h
    obtain ⟨ha,hr⟩ := mem_sdiff.mp h
    obtain ⟨hp,ho⟩ := mem_sdiff.mp ha
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hp
    have hb : b N p ≠ 0 := by
      intro heq
      have hv := (mem_filter.mp ht).2
      rcases (show u N p = 0 ∨ u N p = 1 by omega) with hu|hu
      · exact ho (mem_filter.mpr ⟨ht,heq,hu⟩)
      exact hs (mem_filter.mpr ⟨ht,heq,hu⟩)
    by_contra hx
    exact hr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨hp,fun g => hb (unmarked hn g)⟩,hx⟩,fun g => ho (mem_filter.mp g).1⟩,
      fun g => hb (mem_filter.mp g).2.1⟩)
  intro h
  obtain ⟨ht,hb,_⟩ := mem_filter.mp (mem_filter.mp h).1
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht,?_⟩,?_⟩,?_⟩
  · exact fun g => (show b N p ≠ 0 by omega) (mem_filter.mp g).2.1
  · exact fun g => (show b N p ≠ 0 by omega) (mem_filter.mp g).2.1
  exact fun g => (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp g).1).1).2 h

/-- Same saved expression as Close88.sufficient, now retaining both
the joint row rebate and the surplus in the analytic moment bounds. -/
theorem saved_margin (hn : threshold ≤ N) (he : Even N) :
    Bill88.saved N + A88N14.unusedError N + refund N + slack N + stageReturn N <
      0.555903956165063 * H N + 0.178 * Close86.gap N := by
  have h : bill N (C86N04.peak N) ≤ 0.00994 * H N := C86N04.peak_bound hn he
  rw [Bill88.saved,removed_eq hn]
  linarith only [h,margin hn he,pads hn he,A79N13.sideErr_nonneg N,
    A79N13.anchorErr_nonneg N,P13.hpos (above hn)]

theorem saved_sufficient (hn : threshold ≤ N) (he : Even N)
    (h : 0.555903956165063 * H N ≤ Bill88.saved N + A88N14.unusedError N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  suffices 0 < Close86.gap N from sub_pos.mp this
  linarith only [h,saved_margin hn he,refund_nn hn,slack_nn hn he,stage_nn hn he]

#print axioms removed_eq
#print axioms saved_margin
#print axioms saved_sufficient
end Article169.B89N20
