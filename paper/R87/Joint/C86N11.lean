import Rank86
import B86N11
import B86N18

/-! Direct use of the corrected triple estimate. Retaining the actual
number of short representations avoids the residual cost attached to a
separate lower estimate for those representations. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000
open scoped Classical
namespace Article169.C86N11
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (box d left right stage u)
open A85N11 (live adjusted returned)
open B86N11 (thin due paired mixedRows overlap)
open Rank86 (openCost)
variable {N p q : ℕ} {x : ℕ × ℕ}

def gap (N : ℕ) := (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N
def short (N : ℕ) : ℝ := 0.178 * (Band59.short N).card
def secondary (N : ℕ) := 0.99007918 * (H N / log N)
theorem short_nn (N : ℕ) : 0 ≤ short N := by unfold short; positivity
theorem secondary_nn (hn : threshold ≤ N) : 0 ≤ secondary N :=
  mul_nonneg (by norm_num) (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N))

open private Article169.A79N13.pure00 from A79N13
open private Article169.A77N04.tail_nn from A77N04

/-- The triple term can be paid directly, without first replacing the actual
off-diagonal count by the older switched estimate. -/
theorem triple_cap (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.020945 * H N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hs : 0 ≤ A78N17.singleCost N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Article169.A79N13.pure00 N := sum_nonneg fun _ _ => abs_nonneg _
  have hc := Next75A17.pure_bounds hn he
  have ha := (le_max_right _ _).trans (hc.1.trans hc.2)
  unfold Next75A17.cap at ha
  linarith only [ha,A85N12.joint_coarse a hn he,hs,ht,Article169.A77N04.tail_nn N,
    A79N13.sideErr_nonneg N,A79N04.Estimate.fee_nonneg N,A85N12.split_fee a,
    A85N12.fee_nn a hn 4,R66A10.scale hn he,P13.hpos (above hn)]

/-- Direct estimate in weight units. It retains the short representations,
uses the actual off-diagonal count, and requires neither a signed short
estimate nor a subtracted off-diagonal gain. -/
theorem exact_direct (hn : threshold ≤ N) (he : Even N) :
    0.953104391458 * H N + 0.99007918 * (H N / log N) + 0.178 * (Band59.short N).card <
      Balance78.charge N - Balance78.rebate N - 0.356 * A78N17.plus00 N + 0.178 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ)) := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  have hr : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    have hm := le_max_left (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
      (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N)
    linarith only [hm,A81N13.extra_nonneg hn,A81N04.earlyRebate_nonneg N,
      A81N04.retainedRebate_nonneg N]
  unfold B81N20.margin at hr
  have hd : 0 ≤ A85N12.hard a := by unfold A85N12.hard Bias79.hard; exact sum_nonneg fun _ _ => abs_nonneg _
  have hf : A85N12.full a ≤ 0.000186000000377 * H N := by
    unfold A85N12.full
    linarith only [a.cost]
  linarith only [hp,hh,hr,hd,hf,A85N12.split_fee a,A85N12.fee_nn a hn 4,
    A85N12.balance a hn he,Window79.extra_nn N,A80N13.uplift_nonneg hn he,
    triple_cap hn he,A79N04.book hn,Balance78.separate hn]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.41059109915 * H N + secondary N + short N <
      openCost N + 0.178 * gap N := by
  unfold gap secondary short Rank86.openCost
  linarith only [exact_direct hn he,A86N11.budget hn he,Product86.off_diagonal hn he,P13.hpos (above hn)]

theorem thin_bound (hn : threshold ≤ N) (he : Even N) :
    0.33163292215 * H N + B86N11.refund N + secondary N + short N <
      B86N11.due N + 0.178 * gap N := by
  have ht := direct hn he
  unfold Rank86.openCost at ht
  linarith only [ht,B86N11.net_cap hn he]

theorem test (hn : threshold ≤ N) (he : Even N)
    (h : openCost N ≤ 0.41059109915 * H N ∨
      B86N11.due N - B86N11.refund N ≤ 0.33163292215 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp
  change 0 < gap N
  rcases h with h|h
  · linarith only [direct hn he,short_nn N,secondary_nn hn,h]
  linarith only [thin_bound hn he,short_nn N,secondary_nn hn,h]
#print axioms triple_cap
#print axioms direct
#print axioms thin_bound
#print axioms test


open A81N07 (actual paid selected missed)
open private Article169.A81N07.facts Article169.A81N07.region Article169.A81N07.inj
 Article169.A81N07.X Article169.A81N07.base_lower Article169.A81N07.rad
 Article169.A81N07.free_sub Article169.A81N07.moment Article169.A81N07.stage_eq
 Article169.A81N07.side_cnt Article169.A81N07.mid_cnt Article169.A81N07.cnt
 Article169.A81N07.small_price from A81N07
open private Article169.A78N02.scale from A78N02
open private Article169.A77N01.log_down from A77N01
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A78N13.pair_debits Article169.A78N13.main_bounds Article169.A78N13.debit
  Article169.A78N13.same Article169.A78N13.mixed Article169.A78N13.nn from A78N13
open private Article169.A86N11.errors from A86N11
open private Article169.B86N11.factor Article169.B86N11.discrepancy
  Article169.B86N11.err Article169.B86N11.left_upper Article169.B86N11.act
  Article169.B86N11.wt from B86N11
local notation "rad" => Article169.A81N07.rad
local notation "facts" => Article169.A81N07.facts
local notation "region" => Article169.A81N07.region
local notation "X₀" => Article169.A81N07.X
local notation "err" => Article169.B86N11.err
local notation "act" => Article169.B86N11.act
attribute [local irreducible] Mertens52.eps

/- The same occurrence must not be charged both at the adjusted
mixed rate and at a lower estimate of the hit count. Subtract before
taking the upper envelope. The new numerator vanishes at .1165. -/
private def plane (r s : ℝ) := (9.387*s - 1.1505)*r + (0.7671*s - 0.08907)
private def residue (r s : ℝ) :=
  plane r s * (0.499899-r-s) - (s-0.1165)*(3.56214521*0.105)

private theorem vertical {r s : ℝ} (hr : 0 ≤ r) (hs : 0.1345 ≤ s) (hu : s ≤ 0.16675)
    (hl : 0 ≤ residue r 0.1345) (hh : 0 ≤ residue r 0.16675) :
    0 ≤ residue r s := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
  unfold residue plane at *
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hl,mul_nonneg (sub_nonneg.mpr hs) hh,
    mul_nonneg (show 0 ≤ 9.387*r+0.7671 by positivity) h]

private theorem kernel {r s : ℝ} (hr : 0.105 ≤ r) (ht : r ≤ 0.1345)
    (hs : 0.1345 ≤ s) (hu : s ≤ 0.16675) :
    (s-0.1165)*((3.56214521*0.105)/(0.499899-(r+s))) ≤ plane r s := by
  rw [← mul_div_assoc,div_le_iff₀ (by linarith only [hu,ht] : 0 < 0.499899-(r+s))]
  have hl := vertical (r:=0.105) (by norm_num) hs hu
    (by norm_num [residue,plane]) (by norm_num [residue,plane])
  have hh := vertical (r:=0.1345) (by norm_num) hs hu
    (by norm_num [residue,plane]) (by norm_num [residue,plane])
  have h := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ht)
  unfold residue plane at *
  linarith only [mul_nonneg (sub_nonneg.mpr ht) hl,mul_nonneg (sub_nonneg.mpr hr) hh,
    mul_nonneg (show 0 ≤ 9.387*s-1.1505 by linarith only [hs]) h]

private def wt (N : ℕ) (x : ℕ × ℕ) := size N x.2 - 0.1165
private def main (N : ℕ) (x : ℕ × ℕ) :=
  plane (size N x.1) (size N x.2) * (Z13.a x.1 * Z13.a x.2)
private theorem point (hn : threshold ≤ N) (he : Even N) (hx : x ∈ box N) :
    wt N x * act N x ≤ X₀ N * main N x + 0.05025 * err N (d x) := by
  obtain ⟨_,_,_,hs,hl,hu⟩ := region hn hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  obtain ⟨pr,_,hlr,hr⟩ := facts hn h₁
  obtain ⟨pq,_,hq,huq⟩ := facts hn h₂
  have hne : x.1 ≠ x.2 := fun h => by rw [h] at hr; exact hr.not_ge hq
  have ht : 1/((d x).totient:ℝ) = Z13.a x.1 * Z13.a x.2 := by
    rw [show d x = modulus {x.1,x.2} by rw [modulus,prod_pair hne]; rfl]
    have hh : ∀ q ∈ ({x.1,x.2} : Finset ℕ), q.Prime := by simp [pr,pq]
    rw [← Z13.rho_eq hh,Y05.rho,prod_pair hne]
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hw : 0 ≤ wt N x := by unfold wt; linarith only [hq]
  have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (d x) (rad N (d x))).2
  have hi' := sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N (d x) 0.105 (rad N (d x)) (Kernel53.realAP N) -
      Ideal53.price true N (d x) 0.105 (rad N (d x)) (T09.X N)))
  refine (mul_le_mul_of_nonneg_left (hi.trans hi') hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by unfold wt; linarith only [huq]) (abs_nonneg _))
  have hf := Article169.B86N11.factor hn (by linarith only [hl] : 0.21 ≤ size N (d x)) hu
  rw [hs] at hf
  have hh := (mul_le_mul_of_nonneg_left hf hw).trans (kernel hlr hr.le hq huq.le)
  unfold main
  rw [← ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (by positivity : (0:ℝ) ≤ 1/((d x).totient:ℝ))) hX)
  unfold Article169.A81N07.X Ideal53.price
  exact le_of_eq (by ring)

private theorem surface (hn : threshold ≤ N) : (∑ x ∈ box N, main N x) ≤ 0.003022 := by
  let mx := ∑ q ∈ left N, size N q * Z13.a q
  let my := ∑ q ∈ right N, size N q * Z13.a q
  let sx := ∑ q ∈ left N, Z13.a q
  let sy := ∑ q ∈ right N, Z13.a q
  have hl : 0.214931485 ≤ sy := by
    have h : 0.2149314857 ≤ log (0.16675/0.1345) := by
      apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
    exact le_trans (by linarith only [h]) (BD11.interval_lower hn
      (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.16675) (by norm_num))
  have hx : mx ≤ 0.1345-0.105 + 1/10^12 := by
    simpa only [mx,left,size,Z13.a,mul_one_div] using
      Article169.A81N07.moment hn (by norm_num : (0.01:ℝ) ≤ 0.105) (by norm_num : (0.105:ℝ) ≤ 0.1345)
  have hy : my ≤ 0.16675-0.1345 + 1/10^12 := by
    simpa only [my,right,size,Z13.a,mul_one_div] using
      Article169.A81N07.moment hn (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.16675)
  have hnz (q : ℕ) (hq : q ∈ left N) : 0 ≤ Z13.a q :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (facts hn hq).1.one_le))
  have hm : 0 ≤ mx := sum_nonneg fun q hq => mul_nonneg
    ((by norm_num : (0:ℝ) ≤ 0.105).trans (facts hn hq).2.2.1) (hnz q hq)
  have hs : 0 ≤ sx := sum_nonneg hnz
  have e : (∑ x ∈ box N, main N x) =
      (9.387*my - 1.1505*sy)*mx + (0.7671*my-0.08907*sy)*sx := by
    rw [A81N07.box,sum_product,mul_comm _ mx,mul_comm _ sx]
    dsimp only [mx,my,sx,sy]
    simp only [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold main plane
    ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_right (show 9.387*my - 1.1505*sy ≤ 0.055453 by
    linarith only [hy,hl]) hm
  have h2 := mul_le_mul_of_nonneg_right (show 0.7671*my-0.08907*sy ≤ 0.005596 by
    linarith only [hy,hl]) hs
  have hu : sx ≤ 0.247604 := Article169.B86N11.left_upper hn
  linarith only [h1,h2,hu,hx]

theorem lighter (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, wt N x * act N x) ≤ 0.03233 * H N := by
  have ht := sum_le_sum fun x hx => point hn he (x:=x) hx
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hm := mul_le_mul_of_nonneg_left (surface hn) hX
  unfold Article169.A81N07.X at ht hm
  linarith only [ht,hm,Article169.A78N02.scale hn he,
    Article169.B86N11.discrepancy hn he,P13.hpos (above hn)]

private theorem paid_lower (hn : threshold ≤ N) :
    actual N - 242 * (H N / 10^150) ≤ paid N := by
  have hs : selected N ⊆ stage N := inter_subset_left
  have hex : stage N \ selected N ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hc => h' (mem_inter.mpr ⟨h,hc⟩)⟩
  have hb : actual N - paid N ≤ 121 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    rw [actual,paid,← sum_sdiff_eq_sub hs]
    refine (sum_le_sum_of_subset_of_nonneg hex (fun _ _ _ => by unfold A81N07.hits; positivity)).trans ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hs := (mem_sdiff.mp hp).1
    have h := Clip76.cap hs
    rw [A81N07.hits,Article169.BQ16.side_eq hs,u]
    exact_mod_cast (show (countAt N p 1 + countAt N p 2) *
      (countAt N p 3 + countAt N p 4 + countAt N p 5) ≤ 121 from
      Nat.mul_le_mul (show countAt N p 1 + countAt N p 2 ≤ 11 by omega)
        (show countAt N p 3 + countAt N p 4 + countAt N p 5 ≤ 11 by omega))
  linarith only [BN09.exceptional_card hn,hb,P13.hpos (above hn)]

/-- Actual side by medium incidences, after removing both exceptional
rows and semiprime rows. The debit is independent of the Page alternative. -/
theorem all_hits (hn : threshold ≤ N) :
    actual N - 243 * (H N / 10^150) ≤ ∑ p ∈ Unified77.free N, A81N07.hits N p := by
  let S := (missed N).filter fun p => 0 < A81N07.hits N p
  have hc : S.card ≤ (Icc 1 (Side75A09.cutoff N)).card := by
    have psmall (p : ℕ) (hp : p ∈ S) : 1 < N-p :=
      (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_sdiff.mp
        (mem_filter.mp hp).1).1).1).1).2.1
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      exact mem_Icc.mpr ⟨(psmall p hp).le,A85N11.tiny hn (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩
    intro p hp q hq eq
    have := psmall p hp
    have := psmall q hq
    dsimp only at eq
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ht : (S.card:ℝ) ≤ H N / 10^150 :=
    (Nat.cast_le.mpr hc).trans ((Nat.floor_le (show 0 ≤ Sector.tiny N by
      unfold Sector.tiny; positivity)).trans (Sector.tiny_bound hn))
  have hsum : (∑ p ∈ missed N, A81N07.hits N p) ≤ S.card := by
    rw [show (S.card:ℝ) = ∑ _p ∈ S, (1:ℝ) by simp]
    unfold S
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    split
    · have h := (A81N07.two_only hp).2
      rw [A81N07.hits,← Nat.cast_mul]
      exact_mod_cast (show Base60.b N p * u N p ≤ 1 by
        have : Base60.b N p ≤ 2 := by omega
        interval_cases (Base60.b N p) <;> omega)
    linarith
  have h := paid_lower hn
  rw [paid,← sum_sdiff (Article169.A81N07.free_sub hn)] at h
  unfold missed at hsum
  linarith only [h,hsum,ht,P13.hpos (above hn)]

theorem exact_budget (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N + returned N + 0.03875 * actual N ≤
      A85N11.rest N + 0.040332568 * H N := by
  obtain ⟨h1,h2,h3⟩ := Article169.A78N13.main_bounds hn he
  have h := A85N11.account hn
  simp only [A85N11.pair,sum_add_distrib,← mul_sum] at h
  simp only [BQ16.diag,cross] at h1 h2 h3
  linarith only [h,h1,h2,h3,all_hits hn,P13.hpos (above hn),(Article169.A86N11.errors hn he).1,
    Article169.A78N13.pair_debits N,Article169.A78N13.nn N (Article169.A78N13.same N 1),
    Article169.A78N13.nn N (Article169.A78N13.mixed N)]

theorem joint_mixed (hn : threshold ≤ N) (he : Even N) :
    overlap N + B86N11.spare N ≤ 0.03233 * H N + 0.03875 * actual N := by
  have h (x : ℕ × ℕ) : act N x =
      ∑ p ∈ stage N, if d x ∣ N-p then (1:ℝ) else 0 := by
    rw [Article169.B86N11.act,← V04.sift_mark,expand _ _ _ (is_prime _ _),
      Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  have eq : (∑ x ∈ box N, Article169.B86N11.wt N x * act N x) =
      (∑ p ∈ stage N, B86N11.receipt N p) := by
    simp only [h,mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm]
    rfl
  rw [B86N11.spare,add_comm,sub_add_cancel,← eq,A81N07.transpose hn]
  refine le_trans ?_ (add_le_add (lighter hn he) le_rfl)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  change Article169.B86N11.wt N x * act N x ≤ wt N x * act N x + 0.03875 * act N x
  unfold wt Article169.B86N11.wt
  exact le_of_eq (by ring)

theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.36193874561 * H N + B86N11.refund N + secondary N + short N <
      B86N11.due N + 0.178 * gap N := by
  unfold gap secondary short B86N11.refund
  linarith only [exact_direct hn he,Product86.off_diagonal hn he,exact_budget hn he,
    B86N11.partition hn,B86N11.double_cap hn he,joint_mixed hn he,P13.hpos (above hn)]

#print axioms lighter
#print axioms all_hits
#print axioms joint_mixed
#print axioms improved

/- A corrected one-prime upper sieve at variable cutoffs.  The smaller
endpoint .026 is needed only at the far end of the descending kernel. -/
namespace One
open Kernel53 Scheme53 Ideal53 Ux17 Core53 Moment79
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
open GoldbachBelowTwo.Sieve.Linear
open Bias79 (Model bias)
open private Article169.A85N11.Shift.injective_sum Article169.A85N11.Shift.collect from A85N11
variable {B : Finset ℕ} {m : ℕ} {Y c : ℝ}
structure Account (N : ℕ) where
  B : Finset ℕ
  Y : ℝ
  sub : B ⊆ small N 0.026
  spec : Y = 0 ∨ (Bias79.Model N B Y ∧ 10^100 ≤ modulus B)
  cost : Bias79.error N (modulus B) Y ≤ 0.000186 * H N

theorem small_conductor (hn : threshold ≤ N) {p : A80N05.Pair} {z : ℂ}
    (hc : Page81.Candidate N p z) : p.1.primeFactors ⊆ small N 0.026 := by
  obtain ⟨ha,hq⟩ := mem_filter.mp (mem_filter.mp hc.1).1
  have hL := K15.huge hn
  have hl : 0 < log N := by linarith only [hL]
  have hu : (p.1:ℝ) < exp (0.026 * log N) := by
    refine lt_of_le_of_lt hq ?_
    refine lt_of_lt_of_le ?_ (pow_div_factorial_le_exp (0.026 * log N) (by positivity) 8)
    norm_num [Nat.factorial]
    linarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ log N ^ 7 by positivity),
      show 0 < log N ^ 7 by positivity]
  intro q hq'
  obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp hq'
  have hlt : (q:ℝ) < exp (0.026 * log N) :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)) hu
  have hs : log q < 0.026 * log N := (log_lt_iff_lt_exp (Nat.cast_pos.mpr hp.pos)).mpr hlt
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hqn : q < N := Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr hp.pos) hN).mp
    (by linarith only [hs,hl]))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,hp⟩,(div_lt_iff₀ hl).mpr hs,
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd (mem_filter.mp ha).2)⟩

theorem exists_account (hn : threshold ≤ N) (he : Even N) : Nonempty (Account N) := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
    have hq : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hd
    have hs := small_conductor hn hc
    refine ⟨⟨_,Y,hs,Or.inr ⟨⟨hs.trans (U09.small_mono N (by norm_num [ordinary])),?_,hy⟩,?_⟩,?_⟩⟩
    · rwa [hq]
    · rw [hq]; exact Page81.large hn hc
    rwa [hq]
  refine ⟨⟨∅,0,empty_subset _,Or.inl rfl,?_⟩⟩
  simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using
    Floor82.plain_error hn he (.inl ⟨h,rfl⟩)

private theorem part (h : B ⊆ small N c) (hs : separated N m c)
    (hq : q ∈ (modulus (small N c)).divisors) :
    bias (modulus B) Y (Nat.lcm m q) =
      (Y / m.totient) * (if B ⊆ q.primeFactors then gMul gShift q else 0) := by
  have hm : Nat.Coprime m (modulus (small N c)) := Nat.coprime_prod_right_iff.mpr hs
  have hd := (Nat.mem_divisors.mp hq).1
  have hp := is_prime N c
  have hb := fun p (hh : p ∈ B) ↦ hp p (h hh)
  have hq' := Nat.Coprime.of_dvd_right hd hm
  have hs' := Nat.squarefree_prod_primeFactors (modulus (small N c))
  rw [show (modulus (small N c)).primeFactors = small N c from
    Nat.primeFactors_prod hp] at hs'
  have hsq := hs'.squarefree_of_dvd hd
  have hdiv : modulus B ∣ m*q ↔ B ⊆ q.primeFactors := by
    have hc : (modulus B).Coprime m :=
      (Nat.coprime_prod_right_iff.mpr (fun p h' ↦ hs p (h h'))).symm
    constructor
    · intro a
      have he := Nat.primeFactors_mono (hc.dvd_of_dvd_mul_left a) (Nat.pos_of_mem_divisors hq).ne'
      rwa [show (modulus B).primeFactors = B from Nat.primeFactors_prod hb] at he
    · intro a
      have hx : modulus B ∣ ∏ p ∈ q.primeFactors, p := prod_dvd_prod_of_subset _ _ _ a
      rw [Nat.prod_primeFactors_of_squarefree hsq] at hx
      exact dvd_mul_of_dvd_right hx _
  simp only [hq'.lcm_eq_mul,bias,hdiv]
  split
  · rw [S09.gMul_gShift hsq,Nat.totient_mul hq',Nat.cast_mul]
    ring
  · ring

private def change (N b : ℕ) (Y c : ℝ) (up : Bool) (D : ℝ) (m : ℕ) :=
  ∑ q ∈ (modulus (small N c)).divisors,
    Kernel53.coeff up N c D q * Bias79.rest N b Y (Nat.lcm m q)

private theorem split_test (h : B ⊆ small N c) (hs : separated N m c) (up : Bool) (D : ℝ) :
    Kernel53.test up N m c D (realAP N) - center up N m c D =
    change N (modulus B) Y c up D m + (Y / m.totient) *
      response (small N c) B gShift (Kernel53.coeff up N c D) := by
  rw [test_eq hs,change,response,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [Bias79.rest,part h hs hq]
  ring

private theorem discrepancy (hn : threshold ≤ N) (he : Even N)
    (hl : 0.026 ≤ c) (hu : c ≤ 0.1165) (S : Finset ℕ) (G : ℕ → ℝ)
    (hf : ∀ m ∈ S, 0 < m ∧ m.Coprime N ∧ separated N m c)
    (ho : ∀ m ∈ S, separated N m ordinary)
    (hs : ∀ m ∈ S, (m:ℝ) * Kernel53.level N c (G m) ≤ (N:ℝ)^(0.499899:ℝ))
    (hw : (∑ m ∈ S, (1:ℝ) / m.totient) ≤ 5) :
    (∑ m ∈ S, |Kernel53.test true N m c (G m) (realAP N) -
      Ideal53.price true N m c (G m) (T09.X N)|) ≤ 0.000189 * H N := by
  obtain ⟨a⟩ := exists_account hn he
  have hc : 0 < c := by linarith
  have hab := a.sub.trans (U09.small_mono N hl)
  have hv : 0 ≤ T09.X N * Q11.density (small N c) :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he c).le
  have hi : T09.X N * Q11.density (small N c) ≤ 44 * H N := by
    have hL : 0 < log N := by linarith only [K15.huge hn]
    have hcn : 0 < CN N := by linarith only [Sector.cn N]
    have hd := (le_div_iff₀ hL).mpr (BD10.density_upper hn he
      (by linarith only [hl] : 0.01 ≤ c) (by linarith only [hu]))
    have hx : 1.12291902 / c ≤ 43.3 := by rw [div_le_iff₀ hc]; linarith only [hl]
    have hj := mul_le_mul (BL01.mass_le hn)
      (hd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx hcn.le) hL.le))
      (positive_density he c).le (by positivity)
    have hj' : 1.000001 * N / log N * (43.3 * CN N / log N) =
        (1.000001 * 43.3) * H N := by unfold H; ring
    linarith only [hj,hj',P13.hpos (above hn)]
  have hm : |a.Y| ≤ T09.X N := by
    rcases a.spec with h|⟨h,_⟩
    · rw [h,abs_zero]; exact BL01.mass_nonneg N
    exact h.amp
  let b := modulus a.B
  obtain ⟨ht,hs'⟩ := Article169.A85N11.Shift.injective_sum hn c hc b a.Y true S G hf hs
  change (∑ d ∈ S, |change N b a.Y c true (G d) d|) ≤ Bias79.error N b a.Y at ht
  have hj : (∑ m ∈ S, |Bias79.rest N b a.Y m|) ≤ Bias79.error N b a.Y :=
    sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => abs_nonneg _
  refine (Article169.A85N11.Shift.collect S
    (fun m => |Kernel53.test true N m c (G m) (realAP N) -
      Ideal53.price true N m c (G m) (T09.X N)|)
    _ _ (fun m => (1:ℝ)/m.totient)
    (1/10^8 * (T09.X N * Q11.density (small N c))) _ ht hj ?_).trans ?_
  · intro m h
    have hh : Ux17.E N m = Bias79.rest N b a.Y m := by
      rcases a.spec with e|⟨hM,_⟩
      · simp [Bias79.rest,Bias79.bias,e]
      exact (Bias79.zero_base hM (ho m h)).symm
    refine (abs_sub_le _ (Ux17.center true N m c (G m)) _).trans (add_le_add ?_ ?_)
    · rw [split_test hab (hf m h).2.2]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg m.totient : (0:ℝ) ≤ m.totient)]
      rcases a.spec with e|⟨hM,_⟩
      · rw [e,abs_zero,zero_div,zero_mul]
        exact mul_nonneg (mul_nonneg (by norm_num) hv) (by positivity)
      refine (mul_le_mul (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _))
        (Smooth79.response_le hn he hc hab hM.big true (G m)) (abs_nonneg _)
        (div_nonneg (BL01.mass_nonneg N) (Nat.cast_nonneg _))).trans_eq ?_
      ring
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    rw [← hh]
    exact mul_le_mul_of_nonneg_right (A81N07.small_beta hn he
      (by linarith only [hl]) (by linarith only [hu]) _ _) (abs_nonneg _)
  have hx := mul_le_mul_of_nonneg_left hw
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/10^8) hv)
  have hd : Bias79.error N b a.Y ≤ 0.000186 * H N := a.cost
  linarith only [hx,hi,hd,P13.hpos (above hn)]
#print axioms discrepancy
end One

namespace Marks
open A80N07 (mark)
open private Article169.A77N01.tail Article169.A77N01.w from A77N01


open V04 (band)
open B76N01 (ticket)
open A77N01 (lo)
open A78N01 (broad)
open private Article169.A77N01.e Article169.A77N01.radius Article169.A77N01.price
  Article169.A77N01.scalar Article169.A77N01.stop Article169.A77N01.price_split from A77N01
open private Article169.A78N01.charge Article169.A78N01.count_mark
  Article169.A78N01.projection Article169.A78N01.charge_split from A78N01
open private Article169.BG11.facts from Route57.G11
open private Article169.A80N07.ramp Article169.A80N07.descent
  from A80N07
local notation "top" => Article169.A77N01.stop 0.423
local notation "price" => Article169.A77N01.price

private theorem panel (hn : threshold ≤ N) (he : Even N)
    {a b c k M : ℝ} (hab : a ≤ b) (hc : 0.026 ≤ c) (hca : c ≤ 0.1165) (hle : c ≤ a) (hcut : c ≤ 0.105 ∨ b ≤ 0.185)
    (hl : c ≤ Article169.A77N01.e-b) (hu : Article169.A77N01.e-a ≤ 3*c)
    (hm : 0 ≤ M) (hw : ∀ x : ℝ, a ≤ x → x < b → ticket k x ≤ M)
    (ha : 0.105 ≤ a) (hb : b ≤ 0.5) :
    Article169.A78N01.charge N k a b ≤ 4.000506 * H N * Article169.A77N01.price N k a b + M * (0.000189 * H N) := by
  have hc0 : 0 < c := by linarith only [hc]

  have hedge := One.discrepancy hn he hc hca (band N a b) (Article169.A77N01.radius N)
    (fun q hq => by
      obtain ⟨pr,cp,hq',_⟩ := Article169.BG11.facts hq
      exact ⟨pr.pos,cp,V04.coprime_small pr (hle.trans hq')⟩)
    (fun q hq => by
      obtain ⟨pr,_,hq',_⟩ := Article169.BG11.facts hq
      exact V04.coprime_small pr ((by norm_num [ordinary] : ordinary ≤ 0.105).trans (ha.trans hq')))
    (fun q hq => by
      obtain ⟨pr,_,_,hx⟩ := Article169.BG11.facts hq
      have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
      have h0 := zero_lt_one.trans hN
      have hd : (N:ℝ)^size N q = q := by
        rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
          exp_log (by exact_mod_cast pr.pos)]
      rw [Kernel53.level,Core53.z,Article169.A77N01.radius,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
        (show c ≤ Article169.A77N01.e-size N q by linarith only [hl,hx]))]
      calc
        _ = (N:ℝ)^size N q * (N:ℝ)^(Article169.A77N01.e-size N q) := by rw [hd]
        _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]; exact le_rfl)

    (by
      have hh := Article169.A77N01.tail hn (by linarith only [ha] : 0.01 ≤ a) hab
        (Subset.refl (band N a b))
      refine le_trans ?_ (hh.trans ?_)
      · exact sum_le_sum fun q hq => by
          have hp := (Article169.BG11.facts hq).1
          rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
          exact le_rfl
      have h0 : 0 < a := by linarith only [ha]
      rw [← log_div (h0.trans_le hab).ne' h0.ne']
      have hd : b / a ≤ 5 := (div_le_iff₀ h0).mpr (by linarith only [ha,hb])
      linarith only [hd,log_le_sub_one_of_pos (div_pos (h0.trans_le hab) h0)])
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hedge hm))
  unfold Article169.A77N01.price Article169.A78N01.charge
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,_,l,u⟩ := Article169.BG11.facts hq
  have h := (Article169.A78N01.count_mark (N:=N) (q:=q) hca (hcut.imp_right (fun h => u.trans_le h))).trans ((Test53.tests hn he hc0 q (Article169.A77N01.radius N q)).2.trans
    (sub_le_iff_le_add'.mp (le_abs_self
      (Kernel53.test true N q c (Article169.A77N01.radius N q) (Kernel53.realAP N) -
        Ideal53.price true N q c (Article169.A77N01.radius N q) (T09.X N)))))
  have ht : 0 ≤ ticket k (size N q) := le_max_left _ _
  refine (mul_le_mul_of_nonneg_left h ht).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (hw _ l u) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (Article169.A77N01.scalar hn he (by linarith only [hc]) hca pr (by linarith only [hl,u])
    (by linarith only [hu,l])) ht).trans_eq ?_
  ring

theorem kernel_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ broad N, mark N p) ≤ 0.902255 * H N := by
  have ha := panel (a:=lo) (b:=0.185) (k:=0.423) (c:=0.1165)
    (M:=0.012579) hn he (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num [lo]) (Or.inr le_rfl)
    (by norm_num [Article169.A77N01.e]) (by norm_num [Article169.A77N01.e,lo]) (by norm_num) (by
      intro x _ hx
      unfold ticket y
      exact max_le (by norm_num) (by linarith only [hx,le_max_right (0:ℝ) (0.2945-x)]))
    (by norm_num [lo]) (by norm_num [Article169.A77N01.stop])
  have hb := panel (a:=0.185) (b:=0.3948) (k:=0.423) (c:=0.105)
    (M:=0.075760) hn he (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl le_rfl)
    (by norm_num [Article169.A77N01.e]) (by norm_num [Article169.A77N01.e]) (by norm_num) (by
      intro x _ _
      unfold ticket y
      exact max_le (by norm_num) (by linarith only [le_max_left (0:ℝ) (0.2945-x),le_max_right (0:ℝ) (0.2945-x)]))
    (by norm_num [lo]) (by norm_num [Article169.A77N01.stop])
  have hc := panel (a:=0.3948) (b:=0.43) (k:=0.423) (c:=0.06)
    (M:=0.033333) hn he (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by norm_num [Article169.A77N01.e]) (by norm_num [Article169.A77N01.e]) (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
    (by norm_num [lo]) (by norm_num [Article169.A77N01.stop])
  have hd := panel (a:=0.43) (b:=top) (k:=0.423) (c:=0.026)
    (M:=0.018444) hn he (by norm_num [Article169.A77N01.stop]) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by norm_num [Article169.A77N01.e,Article169.A77N01.stop]) (by norm_num [Article169.A77N01.e])
    (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
    (by norm_num [lo]) (by norm_num [Article169.A77N01.stop])
  have hi : price N 0.423 lo top ≤ 0.22552849 := by
    rw [Article169.A77N01.price_split N _ (by norm_num [lo] : lo ≤ 0.2945)
      (by norm_num [Article169.A77N01.stop])]
    linarith only [Article169.A80N07.ramp hn,Article169.A80N07.descent hn]
  have l : lo ≤ 0.185 := by norm_num [lo]
  have m : (0.185:ℝ) ≤ 0.3948 := by norm_num
  have r : (0.3948:ℝ) ≤ 0.43 := by norm_num
  have s : 0.43 ≤ top := by norm_num [Article169.A77N01.stop]
  rw [Article169.A77N01.price_split N _ ((l.trans m).trans r) s,
    Article169.A77N01.price_split N _ (l.trans m) r,Article169.A77N01.price_split N _ l m] at hi
  refine (Article169.A78N01.projection N (by norm_num : (0:ℝ) < 0.423)).trans ?_
  rw [Article169.A78N01.charge_split N _ ((l.trans m).trans r) s,
    Article169.A78N01.charge_split N _ (l.trans m) r,Article169.A78N01.charge_split N _ l m]
  have hp := (P13.hpos (above hn)).le

  linarith only [ha,hb,hc,hd,hp,mul_le_mul_of_nonneg_left hi hp]
#print axioms kernel_price

end Marks

namespace Side
open private Article169.BN05.start from Route58.N05
open A78N13.Grid (panelBound)
private theorem factor_at {a s y D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^a ≤ D)
    (hs : 0 < s) (hsa : s * 0.105 ≤ a) (hF : buchstabF cBuchstab s ≤ y) :
    Kernel53.factor true N 0.105 D ≤ y + 1/10^12 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz : 0 < log (Core53.z N 0.105) := by
    rw [Core53.z, log_rpow hp]
    exact mul_pos (by norm_num ) (log_pos hN)
  have hl : s ≤ log (Kernel53.level N 0.105 D) / log (Core53.z N 0.105) := by
    rw [le_div_iff₀ hz]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp a) (hD.trans (le_max_right _ _)))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsa (log_pos hN).le
  have h := buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (hs.trans_le hl)) hl
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  exact add_le_add (h.trans hF) he


private theorem coefficient (hn : threshold ≤ N) (hq : q ∈ left N) :
    Kernel53.factor true N 0.105 (rad N q) ≤ 1.08 := by
  have hs : (0:ℝ) < Article169.BN05.start 2 2 := by
    exact_mod_cast (show (0:ℚ) < Article169.BN05.start 2 2 by decide +kernel)
  have ht : (Article169.BN05.start 2 2:ℝ)*0.105 ≤ 0.365399 := by
    have h : Article169.BN05.start 2 2 ≤ (3.479:ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at h'
    linarith only [h']
  have hu : (panelBound 2 2 : ℝ) ≤ 1.0799 := by
    have h : panelBound 2 2 ≤ (1.0799:ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at h'
    linarith only [h']
  have ht' : (Article169.BN05.start 2 2:ℝ)*0.105 ≤ 0.499899 - size N q :=
    ht.trans (by linarith only [(facts hn hq).2.2.2])
  have h := factor_at hn (D:=rad N q) le_rfl hs ht'
    (A78N13.Grid.upper (by decide : 2 < 10) (by decide : 2 < 10))
  linarith only [h,hu]

private theorem price_cap (hn : threshold ≤ N) (he : Even N) (hq : q ∈ left N) :
    Ideal53.price true N q 0.105 (rad N q) (T09.X N) ≤
      (10.694467 * H N) * 1.08 * Z13.a q := by
  have hp := (facts hn hq).1
  have h0 : 0 ≤ Z13.a q :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (coefficient hn hq) hX).trans
      (mul_le_mul_of_nonneg_right (Article169.A78N02.scale hn he) (by norm_num))) h0)
  unfold Article169.A81N07.X
  rw [Ideal53.price,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,Z13.a]
  exact le_of_eq (by ring)

theorem count (hn : threshold ≤ N) (he : Even N) :
    ∑ p ∈ stage N, (Base60.b N p:ℝ) ≤ 2.860022 * H N := by
  have hm : (∑ q ∈ left N, (1:ℝ)/q.totient) ≤ 5 := by
    refine le_trans ?_ ((Article169.B86N11.left_upper hn).trans (by norm_num))
    refine sum_le_sum fun q hq => ?_
    have hp := (facts hn hq).1
    rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,Z13.a]
  have hd := One.discrepancy hn he (by norm_num : (0.026:ℝ) ≤ 0.105)
    (by norm_num) (left N) (rad N)
    (fun q hq => by
      obtain ⟨hp,hc,h,_⟩ := facts hn hq
      exact ⟨hp.pos,hc,V04.coprime_small hp h⟩)
    (fun q hq => by
      obtain ⟨hp,_,h,_⟩ := facts hn hq
      exact V04.coprime_small hp ((by norm_num [ordinary] : ordinary ≤ 0.105).trans h))
    (fun q hq => by
      obtain ⟨pr,_,_,hx⟩ := facts hn hq
      have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
      have h0 := zero_lt_one.trans hN
      have hq' : (N:ℝ)^size N q = q := by
        rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
          exp_log (by exact_mod_cast pr.pos)]
      rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
        (show 0.105 ≤ 0.499899-size N q by linarith only [hx]))]
      calc
        _ = (N:ℝ)^size N q * (N:ℝ)^(0.499899-size N q) := by rw [hq']
        _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]) hm
  have h (q : ℕ) : V04.restricted N 0.105 (fun _ => 1) q =
      ∑ p ∈ stage N, if q ∣ N-p then (1:ℝ) else 0 := by
    rw [← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  have eq : ∑ p ∈ stage N, (Base60.b N p:ℝ) =
      ∑ q ∈ left N, V04.restricted N 0.105 (fun _ => 1) q := by
    simp only [h]
    rw [sum_comm (s:=left N)]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_boole,← Article169.A81N07.side_cnt hn (mem_filter.mp hp).1]
    rfl
  have hh := P13.hpos (above hn)
  have hc : 0 ≤ (10.694467 * H N) * 1.08 := by positivity
  rw [eq]
  refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left
    (Article169.B86N11.left_upper hn) hc) hd).trans (by linarith only [hh]))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  refine (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) q (rad N q)).2.trans ?_
  exact (sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N q 0.105 (rad N q) (Kernel53.realAP N) -
      Ideal53.price true N q 0.105 (rad N q) (T09.X N)))).trans
         (add_le_add (price_cap hn he hq) le_rfl)
#print axioms count
end Side

open A78N01 (broad)
open A80N07 (gain mark)
open private Article169.A86N11.off_sub from A86N11
open private Article169.A79N07.off_pay from A79N07

theorem row (hn : threshold ≤ N) (hp : p ∈ thin N) :
    p ∈ Balance78.rows N ∧ p ∈ broad N ∧ p ∈ stage N ∧
    adjusted N p = Exact78.raw N p ∧ adjusted N p = Balance78.weight N p := by
  obtain ⟨hl,hb⟩ := mem_filter.mp hp
  obtain ⟨hf,ha⟩ := mem_filter.mp hl
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hr := (A85N11.active hn hf ha).1.resolve_right (by omega)
  have hbr : p ∈ broad N := mem_filter.mpr ⟨(mem_filter.mp hs).1,
    (Cover78.geometry hn hr).2.2.2.2.1⟩
  have ht : p ∈ stage N := (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have hb0 : A81N07.hits N p = 0 := by
    rcases (show Base60.b N p = 0 ∨ u N p = 0 by omega) with h|h <;> simp [A81N07.hits,h]
  have he := A85N11.adjusted_eq hf hn
  have h := Article169.BQ16.side_eq hs
  rw [hb0,Nat.choose_eq_zero_of_lt (show Base60.b N p < 2 by omega),
    Nat.choose_eq_zero_of_lt (show countAt N p 2 < 3 by omega)] at he
  have eq : adjusted N p = Exact78.raw N p := by simpa using he
  refine ⟨hr,hbr,ht,eq,?_⟩
  rw [eq,Balance78.weight,Balance78.fee,Balance78.units]
  rw [Nat.choose_eq_zero_of_lt (show countAt N p 1 < 2 by omega),
    Nat.choose_eq_zero_of_lt (show countAt N p 2 < 2 by omega),
    Nat.choose_eq_zero_of_lt (show countAt N p 2 < 3 by omega)]
  rcases (show countAt N p 1 = 0 ∨ countAt N p 2 = 0 by omega) with hx|hx <;> simp [hx]

theorem local_cost (hn : threshold ≤ N) (hp : p ∈ thin N) :
    adjusted N p + A80N07.gain N p ≤ mark N p + 0.1559185 * Base60.b N p := by
  have hf := (mem_filter.mp (mem_filter.mp hp).1).1
  have hb := (mem_filter.mp hp).2
  have h := A80N07.angular hn hf (by omega)
  have hx := Exact78.side_cap N p
  unfold Exact78.side Unified77.side at hx
  rw [(row hn hp).2.2.2.1,Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1]
  push_cast
  linarith only [h,hx,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

def unspent (N : ℕ) := (∑ p ∈ broad N \ thin N, mark N p) +
  0.1559185 * ∑ p ∈ stage N \ thin N, (Base60.b N p:ℝ)
def discount (N : ℕ) := ∑ p ∈ thin N, A80N07.gain N p
theorem unspent_nn (N : ℕ) : 0 ≤ unspent N :=
  add_nonneg (sum_nonneg fun p _ => A80N07.mark_nn N p)
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _))

theorem discount_nn (hn : threshold ≤ N) : 0 ≤ discount N :=
  sum_nonneg fun _ hp => A80N07.gain_nn hn (mem_filter.mp (mem_filter.mp hp).1).1

/-- Absolute bound on the entire remaining thin sum, with the unused
sieve weights and the positive angular defect charged just once. -/
theorem absolute (hn : threshold ≤ N) (he : Even N) :
    B86N11.due N + unspent N + discount N ≤ 1.348186 * H N := by
  have hs : thin N ⊆ broad N := fun _ hp => (row hn hp).2.1
  have ht : thin N ⊆ stage N := fun _ hp => (row hn hp).2.2.1
  unfold unspent
  rw [sum_sdiff_eq_sub hs,sum_sdiff_eq_sub ht]
  have hw := sum_le_sum (s:=thin N) fun _ hp => local_cost hn hp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hw
  unfold B86N11.due discount
  linarith only [hw,Side.count hn he,Marks.kernel_price hn he,P13.hpos (above hn)]

def missing (N : ℕ) := ∑ p ∈ stage N \ thin N, (Base60.b N p:ℝ)
theorem missing_incidence (hn : threshold ≤ N) :
    actual N ≤ 11 * missing N := by
  have ht : thin N ⊆ stage N := fun _ hp => (row hn hp).2.2.1
  have hz : (∑ p ∈ thin N, A81N07.hits N p) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have h := (mem_filter.mp hp).2
    rcases (show Base60.b N p = 0 ∨ u N p = 0 by omega) with h|h <;> simp [A81N07.hits,h]
  rw [actual,← sum_sdiff ht,hz,add_zero,missing,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hs := (mem_filter.mp (mem_sdiff.mp hp).1).1
  have hm := Clip76.cap hs
  have hu : (u N p:ℝ) ≤ 11 := by
    exact_mod_cast (show u N p ≤ 11 by unfold u; omega)
  unfold A81N07.hits
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

theorem full (hn : threshold ≤ N) (he : Even N) :
    B86N11.due N + discount N ≤ 1.346023 * H N := by
  have hm : 0.1559185 * missing N ≤ unspent N :=
    le_add_of_nonneg_left (sum_nonneg fun p _ => A80N07.mark_nn N p)
  linarith only [hm,missing_incidence hn,(Article169.A86N11.errors hn he).2,
    absolute hn he,P13.hpos (above hn)]

#print axioms row
#print axioms local_cost
#print axioms absolute
#print axioms full

namespace Peak
open V04 (band mem_band)
open A78N01 (start)
open B76N01 (ticket)
open A77N01 (lo)
open private Article169.A78N01.charge Article169.A78N01.hits from A78N01
open private Article169.A77N01.stop Article169.A77N01.peakRight Article169.A77N01.e from A77N01
private theorem projection (N : ℕ) {k : ℝ} (hk : 0 < k) :
    (∑ p ∈ broad N, B76N01.paid N p 0.2945 k) ≤ Article169.A78N01.charge N k 0.2945 (Article169.A77N01.stop k) := by
  unfold Article169.A78N01.charge Article169.A78N01.hits
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  let T := (N-p).primeFactors.filter fun q => 0.2945 ≤ size N q ∧ size N q < Article169.A77N01.stop k
  have sub : T ⊆ (band N 0.2945 (Article169.A77N01.stop k)).filter fun q => start N p ≤ size N q ∧ q ∣ N-p := by
    intro q hq
    obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hv := (mem_filter.mp hp).1
    have hm := mem_filter.mp hv
    have hpr := (mem_filter.mp hm.1).2
    have hlt := mem_range.mp (mem_filter.mp hm.1).1
    exact mem_filter.mpr ⟨mem_band.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hm.2.1) hd).trans_lt
        (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)),pr⟩,F11.not_dvd_of_hit hv pr hd,h1,h2⟩,le_trans (by unfold start; split <;> norm_num [lo]) h1,hd⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => le_max_left _ _)
  unfold T B76N01.paid
  rw [sum_filter]
  refine sum_le_sum fun q _ => ?_
  by_cases ht : 0.2945 ≤ size N q
  · rw [ite_eq_left ht]
    split
    · exact le_rfl
    · rename_i h
      have hl := (div_le_iff₀ hk).mp (show Article169.A77N01.stop k ≤ size N q from
        le_of_not_gt fun hh => h ⟨ht,hh⟩)
      exact max_le le_rfl (by linarith only [hl,le_max_left (0:ℝ) (y-size N q)])
  · simp [ht]

theorem price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ broad N, A79N07.high N p) ≤ 0.322756 * H N := by
  have h := Marks.panel (a:=0.2945) (b:=Article169.A77N01.stop (178/107))
    (k:=178/107) (c:=0.105) (M:=0.12393458) hn he
    (by norm_num [Article169.A77N01.stop]) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl le_rfl) (by norm_num [Article169.A77N01.e,Article169.A77N01.stop])
    (by norm_num [Article169.A77N01.e]) (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
    (by norm_num) (by norm_num [Article169.A77N01.stop])
  refine (projection N (by norm_num : (0:ℝ) < 178/107)).trans ?_
  have hp := (P13.hpos (above hn)).le
  linarith only [h,hp,mul_le_mul_of_nonneg_left (Article169.A77N01.peakRight hn) hp]

#print axioms price
end Peak
open private Article169.A79N07.high_nn from A79N07
def remAt (N p : ℕ) := adjusted N p - A79N07.high N p
def pending (N : ℕ) := (thin N).filter fun p => 0 < remAt N p
def residual (N : ℕ) := ∑ p ∈ pending N, remAt N p
def back (N : ℕ) := (∑ p ∈ broad N \ thin N, A79N07.high N p) +
   ∑ p ∈ thin N, max 0 (-remAt N p)

theorem back_nn (N : ℕ) : 0 ≤ back N :=
  add_nonneg (sum_nonneg fun _ _ => Article169.A79N07.high_nn _ _)
    (sum_nonneg fun _ _ => le_max_left _ _)

theorem settle (hn : threshold ≤ N) :
    B86N11.due N + back N = residual N + ∑ p ∈ broad N, A79N07.high N p := by
  have hs : thin N ⊆ broad N := fun _ hp => (row hn hp).2.1
  have h : B86N11.due N + (∑ p ∈ thin N, max 0 (-remAt N p)) =
      residual N + ∑ p ∈ thin N, A79N07.high N p := by
    rw [B86N11.due,residual,pending,sum_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold remAt
    split
    · rename_i h
      rw [max_eq_left (by linarith only [h])]
      ring
    · rename_i h
      rw [max_eq_right (by linarith only [h])]
      ring
  unfold back
  rw [sum_sdiff_eq_sub hs]
  linarith only [h]

theorem bare_tail (hn : threshold ≤ N) (hp : p ∈ pending N) (hb : Base60.b N p = 0) :
    p ∈ A79N07.tail N ∧ 1 ≤ (A79N07.low N p).card := by
  obtain ⟨ht,hr⟩ := mem_filter.mp hp
  obtain ⟨h,_,_,_,he⟩ := row hn ht
  obtain ⟨_,_,_,hk,_,_,hu,_⟩ := Cover78.geometry hn h
  have hx : p ∈ A79N07.triples N := mem_filter.mpr ⟨h,by omega⟩
  have hy : p ∈ A79N07.tail N := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hb⟩,?_⟩
    unfold remAt at hr
    rw [he] at hr
    exact hr
  exact ⟨hy,(A79N07.tail_structure hn hy).2.1⟩

theorem no_peak (hn : threshold ≤ N) (he : Even N) :
    0.03918274561 * H N + B86N11.refund N + back N + short N + secondary N <
      residual N + 0.178 * gap N := by
  linarith only [improved hn he,Peak.price hn he,settle hn]

theorem close_thin (hn : threshold ≤ N) (he : Even N)
    (h : B86N11.due N - B86N11.refund N ≤ 0.36193874561 * H N ∨
     residual N - B86N11.refund N - back N ≤ 0.03918274561 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp
  change 0 < gap N
  rcases h with h|h
  · linarith only [h,improved hn he,short_nn N,secondary_nn hn]
  linarith only [h,no_peak hn he,short_nn N,secondary_nn hn]

theorem unconditional (hn : threshold ≤ N) (he : Even N) :
    B86N11.due N - B86N11.refund N ≤ 1.346023 * H N := by
  linarith only [full hn he,discount_nn hn,B86N11.refund_nn hn]
#print axioms close_thin
#print axioms bare_tail
#print axioms no_peak
#print axioms unconditional

theorem joint_credit (hn : threshold ≤ N) :
    0.05675 * actual N + 0.0669185 * missing N ≤ unspent N + B86N11.refund N := by
  have hs : mixedRows N ⊆ stage N \ thin N := by
    intro p hp
    obtain ⟨hl,hb,hu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (Article169.A81N07.free_sub hn (mem_filter.mp hl).1)).1,?_⟩
    intro ht
    have := (mem_filter.mp ht).2
    omega
  have hcap : overlap N ≤ 0.089 * missing N := by
    rw [overlap,missing,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity))
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hl,hb,hu⟩ := mem_filter.mp hp
    obtain ⟨hf,ha⟩ := mem_filter.mp hl
    rcases (A85N11.active hn hf ha).2 with h|h|h
    · omega
    · rw [hb]
      have ha' := h.2.2
      rw [hu] at ha'
      norm_num at ha' ⊢
      linarith only [ha']
    · omega
  have hfloor : 0.05675 * actual N ≤ overlap N + B86N11.spare N := by
    have h (x : ℕ × ℕ) : act N x =
        ∑ p ∈ stage N, if d x ∣ N-p then (1:ℝ) else 0 := by
      rw [Article169.B86N11.act,← V04.sift_mark,expand _ _ _ (is_prime _ _),
        Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
      refine sum_congr rfl fun p _ => ?_
      unfold indicator V04.mark
      split_ifs <;> ring
    have eq : (∑ x ∈ box N, Article169.B86N11.wt N x * act N x) =
        (∑ p ∈ stage N, B86N11.receipt N p) := by
      simp only [h,mul_sum,mul_ite,mul_one,mul_zero]
      rw [sum_comm]
      rfl
    rw [B86N11.spare,add_comm (overlap N),sub_add_cancel,← eq,A81N07.transpose hn,mul_sum]
    refine sum_le_sum fun x hx => ?_
    have hl := (facts hn (mem_product.mp hx).2).2.2.1
    have hpos : 0 ≤ act N x := by
      rw [h]
      exact sum_nonneg fun p _ => by split <;> norm_num
    exact mul_le_mul_of_nonneg_right (by unfold Article169.B86N11.wt; linarith only [hl]) hpos
  have hm : 0.1559185 * missing N ≤ unspent N :=
    le_add_of_nonneg_left (sum_nonneg fun p _ => A80N07.mark_nn N p)
  unfold B86N11.refund
  linarith only [hfloor,hcap,hm,A85N11.returned_nn N,A78N17.plus_nonneg N,
    A86N11.unused_nn hn (by norm_num : (0:ℝ) ≤ 0.0221)]

theorem net_price (hn : threshold ≤ N) (he : Even N) :
    B86N11.due N - B86N11.refund N + discount N ≤ 1.338598 * H N := by
  linarith only [joint_credit hn,missing_incidence hn,(Article169.A86N11.errors hn he).2,
    absolute hn he,P13.hpos (above hn)]
#print axioms net_price
end Article169.C86N11
