import Rank86
import B86N11
import B86N18
import A86N14
import R71A10

/-!
Retain the short count on its original side of the off-diagonal
inequality. A single pure triple upper estimate now replaces the mixed
rank charges. The first three corrected errors lie inside the marked
root, so only one full progression error is needed here.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.C86N14
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open A85N12 (Account full hard)
open Rank86 (openCost)
open B86N11 (due refund)

variable {N : ℕ}

def carry (N : ℕ) := Window79.extra N + A80N13.uplift N +
  B81N20.recovered N - B81N20.margin N

theorem carry_ge (hn : threshold ≤ N) (he : Even N) :
    Window79.extra N + A81N13.extra N +
    (500/89)*(A81N04.earlyRebate N + A81N04.retainedRebate N) ≤ carry N := by
  unfold carry B81N20.recovered
  linarith only [A80N13.uplift_nonneg hn he,
    le_max_left (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
      (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N)]

theorem carry_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ carry N := by
  linarith only [carry_ge hn he,Window79.extra_nn N,A81N13.extra_nonneg hn,
    A81N04.earlyRebate_nonneg N,A81N04.retainedRebate_nonneg N]

theorem corrected (a : Account N) (hn : threshold ≤ N) :
    1.00000000000001 * (full a + (A85N12.fee a 1 + A85N12.fee a 2 + A85N12.fee a 3)) -
      hard a + A85N12.net a 4 ≤ 0.000186000018474 * H N := by
  have h4 : 0 ≤ A85N12.net a 4 := sum_nonneg fun _ _ => abs_nonneg _
  unfold full A85N12.fee
  linarith only [A85N12.split_marked a,A85N12.split_net a,a.cost,h4,P13.hpos (above hn)]

/-- No expense for a lower estimate of the cubic moment or for mixed triples. -/
theorem pure (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N + B76N17.singleErr N + A80N17.wideErr N ≤
      0.020946511589175749 * H N := by
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  linarith only [ht,(Next75A17.pure_bounds hn he).2,R71A10.scale_sharp hn he,
    A85N04.error_budget hn he,P13.hpos (above hn)]

def credit (N : ℕ) := carry N + (Band59.short N).card + B76N17.singleErr N + A80N17.wideErr N

theorem credit_ge (hn : threshold ≤ N) (he : Even N) :
    ((Band59.short N).card:ℝ) ≤ credit N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold credit
  linarith only [carry_nn hn he,hs,hw]

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N :=
  (Nat.cast_nonneg _).trans (credit_ge hn he)

/-- The branch with no signed rank residual. -/
theorem direct (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    2.50024815166260968 * H N + 5.56224263952337021 * (H N / log N) +
      credit N + A85N12.net a 4 <
    A79N08.higher N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hp := P13.hpos (above hn)
  unfold A79N08.higher credit carry B81N20.margin
  linarith only [A85N12.balance a hn he,A79N04.book hn,Balance78.separate hn,
    Product86.off_diagonal hn he,pure hn he,corrected a hn,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem pair_cost (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N + A85N11.returned N +
      0.1004 * (A85N12.net a 1 + A85N12.net a 3 + A85N12.net a 4) ≤
    A85N11.rest N + 0.034409552685082658 * H N := by
  have h2 : A85N12.net a 2 ≤ Bias79.error N (modulus a.B) a.Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have hp := A86N14.pair_price a hn he
  unfold A86N14.pad at hp
  linarith only [hp,h2,A85N12.split_net a,a.cost,A85N11.account hn,
    A86N11.incidence hn he,P13.hpos (above hn)]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.41063461831086186 * H N + 0.990079189835159897 * (H N / log N) +
      0.178 * credit N <
    openCost N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have h := direct a hn he
  have hn' (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A79N08.higher at h
  have hp := P13.hpos (above hn)
  unfold openCost
  linarith only [h,pair_cost a hn he,hn' 1,hn' 3,hn' 4,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.33167644131086186 * H N + 0.990079189835159897 * (H N / log N) +
      0.178 * credit N + refund N <
    due N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := joint hn he
  unfold openCost at h
  linarith only [h,B86N11.net_cap hn he]

#print axioms corrected
#print axioms pure
#print axioms direct
#print axioms joint
#print axioms margin

section Rectangle
/-!
Price only the weight left on the mixed rectangle after subtracting
the 0.03875 incidence at each actual pair.  The proof below adapts
the B86N11 interpolation to this different affine weight.
-/
open BQ16 Base57 Duo55
open V04 (size)
open A81N07 (box d left right stage u actual paid selected missed)
open private Article169.A81N07.facts Article169.A81N07.region Article169.A81N07.X
  Article169.A81N07.base_lower Article169.A81N07.rad Article169.A81N07.free_sub
  Article169.A81N07.moment Article169.A81N07.stage_eq from A81N07
open private Article169.A78N02.scale from A78N02
open private Article169.A77N01.log_down from A77N01
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.B86N11.factor Article169.B86N11.left_upper Article169.B86N11.err
  Article169.B86N11.discrepancy Article169.B86N11.wt Article169.B86N11.act from B86N11
variable {x : ℕ × ℕ}
local notation "rad" => Article169.A81N07.rad
local notation "facts" => Article169.A81N07.facts
local notation "region" => Article169.A81N07.region
local notation "X₀" => Article169.A81N07.X
local notation "deltaErr" => Article169.B86N11.err
local notation "actualPair" => Article169.B86N11.act
attribute [local irreducible] Mertens52.eps
private def plane (r s : ℝ) := (9.386834430*s - 1.150556554)*r + (0.767094981*s - 0.089077026)
private def residue (r s : ℝ) :=
  plane r s * (0.499899-r-s) - (s-0.1165)*(3.56214521*0.105)

private theorem vertical {r s : ℝ} (hr : 0 ≤ r) (hs : 0.1345 ≤ s) (hu : s ≤ 0.16675)
    (hl : 0 ≤ residue r 0.1345) (hh : 0 ≤ residue r 0.16675) :
    0 ≤ residue r s := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
  unfold residue plane at *
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hl,mul_nonneg (sub_nonneg.mpr hs) hh,
    mul_nonneg (show 0 ≤ 9.386834430*r+0.767094981 by positivity) h]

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
    mul_nonneg (show 0 ≤ 9.386834430*s-1.150556554 by linarith only [hs]) h]

private def wt (N : ℕ) (x : ℕ × ℕ) := size N x.2 - 0.1165
private def main (N : ℕ) (x : ℕ × ℕ) :=
  plane (size N x.1) (size N x.2) * (Z13.a x.1 * Z13.a x.2)
private theorem point (hn : threshold ≤ N) (he : Even N) (hx : x ∈ box N) :
    wt N x * actualPair N x ≤ X₀ N * main N x + 0.05025 * deltaErr N (d x) := by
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

private theorem surface (hn : threshold ≤ N) : (∑ x ∈ box N, main N x) ≤ 0.003020257394 := by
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
      (9.386834430*my - 1.150556554*sy)*mx + (0.767094981*my-0.089077026*sy)*sx := by
    rw [A81N07.box,sum_product,mul_comm _ mx,mul_comm _ sx]
    dsimp only [mx,my,sx,sy]
    simp only [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold main plane
    ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_right (show 9.386834430*my - 1.150556554*sy ≤ 0.05543458165 by
    linarith only [hy,hl]) hm
  have h2 := mul_le_mul_of_nonneg_right (show 0.767094981*my-0.089077026*sy ≤ 0.005593355661 by
    linarith only [hy,hl]) hs
  have hu : sx ≤ 0.247604 := Article169.B86N11.left_upper hn
  linarith only [h1,h2,hu,hx]

theorem mixed (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, wt N x * actualPair N x) ≤ 0.03230944 * H N := by
  have ht := sum_le_sum fun x hx => point hn he (x:=x) hx
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hm := mul_le_mul_of_nonneg_left (surface hn) hX
  unfold Article169.A81N07.X at ht hm
  linarith only [ht,hm,Article169.A78N02.scale hn he,
    Article169.B86N11.discrepancy hn he,P13.hpos (above hn)]

#print axioms mixed

/-- A charge only for exceptions and very short products. -/
theorem missed_bound (hn : threshold ≤ N) :
    actual N ≤ (∑ p ∈ Unified77.free N, A81N07.hits N p) + 243 * (H N / 10^150) := by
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
  rw [paid,← sum_sdiff (Article169.A81N07.free_sub hn)] at hb
  unfold missed at hsum
  linarith only [BN09.exceptional_card hn,hb,hsum,ht]

theorem transposed (hn : threshold ≤ N) :
    B86N11.overlap N + B86N11.spare N =
      (∑ x ∈ box N, wt N x * actualPair N x) + 0.03875 * actual N := by
  have h (x : ℕ × ℕ) : actualPair N x =
      ∑ p ∈ stage N, if d x ∣ N-p then (1:ℝ) else 0 := by
    rw [Article169.B86N11.act,← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  have ht : actual N = ∑ x ∈ box N, actualPair N x := A81N07.transpose hn
  rw [B86N11.spare,add_comm,sub_add_cancel,ht,mul_sum,← sum_add_distrib]
  simp only [← add_mul,wt,show ∀ s : ℝ, s - 0.1165 + 0.03875 = s - 0.07775 by intro s; ring]
  simp only [h,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm (s:=box N)]
  rfl

theorem mixed_paid (hn : threshold ≤ N) (he : Even N) :
    B86N11.overlap N + B86N11.spare N ≤ 0.032309440000000001 * H N +
      0.03875 * (∑ p ∈ Unified77.free N, A81N07.hits N p) := by
  linarith only [transposed hn,mixed hn he,missed_bound hn,P13.hpos (above hn)]
#print axioms missed_bound
#print axioms transposed
#print axioms mixed_paid
end Rectangle

theorem expense (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N - 0.356 * A78N17.plus00 N + refund N ≤
      due N + 0.08304134553158641 * H N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have h2 : A85N12.net a 2 ≤ Bias79.error N (modulus a.B) a.Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have hp := A86N14.pair_price a hn he
  unfold A86N14.pad at hp
  unfold B86N11.refund
  linarith only [hp,h2,a.cost,A85N11.account hn,mixed_paid hn he,B86N11.partition hn,
    B86N11.double_cap hn he,P13.hpos (above hn)]

theorem settled (hn : threshold ≤ N) (he : Even N) :
    0.36200282546435811 * H N + 0.990079189835159897 * (H N / log N) +
      0.178 * credit N + refund N <
    due N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have h := direct a hn he
  have h4 : 0 ≤ A85N12.net a 4 := sum_nonneg fun _ _ => abs_nonneg _
  unfold A79N08.higher at h
  have hp := P13.hpos (above hn)
  linarith only [h,expense hn he,h4,hp,div_nonneg hp.le (log_natCast_nonneg N)]
#print axioms expense
#print axioms settled

section Medium
open private Article169.BQ16.side_eq from Route60.Q16
open A81N07 (right u)
open A85N11 (adjusted live)
open V04 (size)
open BQ16 (countAt)
open private Article169.A81N07.facts Article169.A81N07.mid_cnt
  Article169.A81N07.moment Article169.A81N07.cnt from A81N07
open private Article169.A86N11.split_interval Article169.A86N11.off_sub from A86N11
open private Article169.A77N01.log_down from A77N01
open private Article169.A79N07.off_pay from A79N07
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.Next75A19.strip from Next75A19
local notation "facts" => Article169.A81N07.facts
variable {p q i : ℕ}

private theorem bands (hn : threshold ≤ N) :
    right N = J12a.band N 3 ∪ J12a.band N 4 ∪ J12a.band N 5 := by
  rw [right,(Article169.A86N11.split_interval hn (by norm_num : (0.1345:ℝ) ≤ 0.15175)
    (by norm_num : (0.15175:ℝ) ≤ 0.16675)).1,
    (Article169.A86N11.split_interval hn (by norm_num : (0.1345:ℝ) ≤ 0.14275)
    (by norm_num : (0.14275:ℝ) ≤ 0.15175)).1,BD11.band_eq hn (by decide : 3 < 16),
    BD11.band_eq hn (by decide : 4 < 16),BD11.band_eq hn (by decide : 5 < 16)]
  norm_num [Range52.edge,Tables.edges,List.getD,Article169.Next75A19.strip]

private theorem subset (hn : threshold ≤ N) : right N ⊆ G19.late N := by
  rw [bands hn]
  exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)

private theorem cap (hn : threshold ≤ N) (hq : q ∈ right N) :
    R70A12.mult N q ≤ 1.0321 := by
  have hu := (facts hn hq).2.2.2.le
  have aux (i : ℕ) (hi : i < 16) (hp : q ∈ J12a.band N i)
      (hs : 0 ≤ BE15.slope i) (hc : BE15.offset i + BE15.slope i * 0.16675 ≤ 1.0321) :
      R70A12.mult N q ≤ 1.0321 := by
    have h0 : (0:ℝ) ≤ R70A12.gain i := by unfold R70A12.gain; positivity
    have h1 := (le_add_of_nonneg_right h0).trans (R70A12.factor_gain hn hi hp)
    have h2 := BE15.factor hn hi hp
    have h3 := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at h3
    refine h1.trans (h2.trans ?_)
    have hh := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ BE15.slope i from Rat.cast_nonneg.mpr hs)
    unfold size at hh
    linarith only [h3,hh]
  rw [bands hn] at hq
  rcases mem_union.mp hq with h|h
  · rcases mem_union.mp h with h|h
    · exact aux 3 (by decide) h (by decide +kernel) (by decide +kernel)
    exact aux 4 (by decide) h (by decide +kernel) (by decide +kernel)
  exact aux 5 (by decide) h (by decide +kernel) (by decide +kernel)

def mark (N p : ℕ) := ∑ q ∈ right N, if q ∣ N-p then size N q - 0.1165 else 0

theorem mark_nn (hn : threshold ≤ N) (p : ℕ) : 0 ≤ mark N p := by
  refine sum_nonneg fun q hq => ite_nonneg ?_ le_rfl
  linarith only [(facts hn hq).2.2.1]

theorem medium_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, mark N p) ≤
      0.096018416983 * H N + 0.05025 * B76N17.singleErr N := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hx : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hlog : 0.214931485 ≤ ∑ q ∈ right N, Z13.a q := by
    have h : 0.2149314857 ≤ log (0.16675/0.1345) := by
      apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
    exact le_trans (by linarith only [h]) (BD11.interval_lower hn
      (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.16675) (by norm_num))
  have hy : (∑ q ∈ right N, size N q * Z13.a q) ≤ 0.16675-0.1345 + 1/10^12 := by
    simpa only [right,size,Z13.a,mul_one_div] using
      Article169.A81N07.moment hn (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.16675)
  have hh (q : ℕ) (hq : q ∈ right N) :
      (size N q - 0.1165) * S14.count N q ≤ (X * 1.0321) *
        ((size N q - 0.1165) * Z13.a q) + 0.05025 * excess N (R70A12.wide N) q := by
    obtain ⟨hp,_,hl,hu⟩ := facts hn hq
    have hw : 0 ≤ size N q - 0.1165 := by linarith only [hl]
    have ht := Charge55.pointwise hn he (subset hn hq) (R70A12.wide N)
    refine (mul_le_mul_of_nonneg_left ht hw).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by linarith only [hu]) (abs_nonneg _))
    have ha : 0 ≤ Z13.a q := div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
    have hh := mul_le_mul_of_nonneg_left (cap hn hq) (mul_nonneg (mul_nonneg hw hx) ha)
    unfold R70A12.mult Z13.a X at hh
    unfold scalar X Z13.a
    convert hh using 1 <;> ring
  have he' : (∑ q ∈ right N, excess N (R70A12.wide N) q) ≤ B76N17.singleErr N :=
    sum_le_sum_of_subset_of_nonneg (subset hn) fun _ _ _ => abs_nonneg _
  have hs := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at hs
  have hw : (∑ p ∈ V20.survivors N, mark N p) =
      ∑ q ∈ right N, (size N q - 0.1165) * S14.count N q := by
    unfold mark S14.count
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [hw]
  have hq := mul_le_mul_of_nonneg_left (show (∑ q ∈ right N, size N q * Z13.a q) -
      0.1165 * (∑ q ∈ right N, Z13.a q) ≤ 0.032250000001 - 0.1165 * 0.214931485 by
      linarith only [hlog,hy]) (mul_nonneg hx (by norm_num : (0:ℝ) ≤ 1.0321))
  unfold X at hq hs
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  linarith only [hs,hq,he',R71A10.scale_sharp hn he,P13.hpos (above hn)]

#print axioms medium_price

/-- Once all witnesses in [0.1345,0.16675) are bought,
no row with a mark from this interval remains. -/
def bare (N : ℕ) := (live N).filter fun p => u N p = 0 ∧ Base60.b N p ≤ 1
def bareDue (N : ℕ) := ∑ p ∈ bare N, adjusted N p

theorem mark_pay (hn : threshold ≤ N) (hp : p ∈ live N) (hu : 0 < u N p) :
    adjusted N p ≤ mark N p + 0.03875 * A81N07.hits N p := by
  have hf := (mem_filter.mp hp).1
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hq : 0 < ((right N).filter fun q => q ∣ N-p).card :=
    hu.trans_eq (Article169.A81N07.mid_cnt hn p).symm
  obtain ⟨q,hq⟩ := card_pos.mp hq
  obtain ⟨hm,hd⟩ := mem_filter.mp hq
  have hq' : q ∉ Base60.off N p := by
    intro hx
    have h := (mem_filter.mp hx).1
    rw [Article169.BQ01.other_eq] at h
    rw [bands hn] at hm
    have hlevel : Tables.level N q = 1 ∨ Tables.level N q = 2 :=
      (mem_union.mp h).imp (fun h : q ∈ J12a.band N 1 => (mem_filter.mp h).2) (fun h : q ∈ J12a.band N 2 => (mem_filter.mp h).2)
    rcases mem_union.mp hm with h|h
    · rcases mem_union.mp h with h|h <;> have := (mem_filter.mp h).2 <;> omega
    have := (mem_filter.mp h).2
    omega
  have hqo : q ∈ A79N07.others N p := mem_sdiff.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨(facts hn hm).1,hd,(zero_lt_one.trans (mem_filter.mp hs).2.1).ne'⟩,hq'⟩
  have ht := single_le_sum (f:=Base57.pay N) (fun i _ => BG01.pay_nonneg N i) hqo
  have hr : Exact78.raw N p + (∑ q ∈ A79N07.others N p, Base57.pay N q) = 0.178 := by
    rw [Exact78.raw,Base57.score,Base57.cost,Article169.A79N07.off_pay,A79N07.others,
      sum_sdiff_eq_sub (Article169.A86N11.off_sub hn hp)]
    ring
  have hk : size N q - 0.1165 ≤ mark N p := by
    rw [mark,← sum_filter]
    exact single_le_sum (f:=fun q => size N q - 0.1165)
      (fun q h => by linarith only [(facts hn (mem_filter.mp h).1).2.2.1]) (mem_filter.mpr ⟨hm,hd⟩)
  have hpay : 0.2945 - size N q ≤ Base57.pay N q := le_max_right _ _
  linarith only [A85N11.adjusted_eq hf hn,hk,hr,ht,hpay,
    Nat.cast_nonneg (α:=ℝ) ((Base60.b N p).choose 2),Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]

theorem medium_paid (hn : threshold ≤ N) (he : Even N) :
    A85N11.rest N ≤ bareDue N + B86N11.paired N +
      (0.096018416983 * H N + 0.05025 * B76N17.singleErr N) +
      0.03875 * (∑ p ∈ Unified77.free N, A81N07.hits N p) := by
  have hf : live N ⊆ Unified77.free N := filter_subset _ _
  have hv : live N ⊆ V20.survivors N :=
    fun _ hp => (mem_inter.mp (Support77.clean hn (hf hp))).1
  have hm := (sum_le_sum_of_subset_of_nonneg hv
    (fun p _ _ => mark_nn hn p)).trans (medium_price hn he)
  have hh : (∑ p ∈ live N, A81N07.hits N p) ≤ ∑ p ∈ Unified77.free N, A81N07.hits N p :=
    sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => by unfold A81N07.hits; positivity)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hm)
    (mul_le_mul_of_nonneg_left hh (by norm_num)))
  rw [A85N11.rest,bareDue,bare,B86N11.paired,A86N11.doubles,sum_filter,sum_filter,
    mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have ha := (mem_filter.mp hp).2
  have hh : 0 ≤ A81N07.hits N p := by unfold A81N07.hits; positivity
  have hx := mark_nn hn p
  by_cases hu : 0 < u N p
  · have hk := mark_pay hn hp hu
    split_ifs <;> linarith only [hk,ha]
  have hb : Base60.b N p ≤ 2 := by
    rcases (A85N11.active hn (hf hp) ha).2 with h|h|h <;> omega
  split_ifs <;> first | omega | linarith only [ha,hh,hx]
#print axioms mark_pay
#print axioms medium_paid

def bareRefund (N : ℕ) := A85N11.returned N + 0.356 * A78N17.plus00 N +
  A86N11.unused N 0.0221

theorem bareRefund_nn (hn : threshold ≤ N) : 0 ≤ bareRefund N :=
  add_nonneg (add_nonneg (A85N11.returned_nn N)
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))) (A86N11.unused_nn hn (by norm_num))

theorem bare_expense (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N - 0.356 * A78N17.plus00 N + bareRefund N ≤
    bareDue N + 0.14675032251458641 * H N + 0.05025 * B76N17.singleErr N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have h2 : A85N12.net a 2 ≤ Bias79.error N (modulus a.B) a.Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have hp := A86N14.pair_price a hn he
  unfold A86N14.pad at hp
  unfold bareRefund
  linarith only [hp,h2,a.cost,A85N11.account hn,medium_paid hn he,
    B86N11.double_cap hn he,P13.hpos (above hn)]

theorem bare_margin (hn : threshold ≤ N) (he : Even N) :
    0.29829384848135811 * H N + 0.990079189835159897 * (H N / log N) +
      0.178 * (carry N + (Band59.short N).card) + bareRefund N <
    bareDue N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have h := direct a hn he
  have h4 : 0 ≤ A85N12.net a 4 := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold A79N08.higher credit at h
  have hp := P13.hpos (above hn)
  linarith only [h,bare_expense hn he,h4,hp,hs,hw,div_nonneg hp.le (log_natCast_nonneg N)]

/-- The remaining weights are exactly the positive mass after the
payments at all primes outside the first two side intervals. -/
theorem bare_identity (hn : threshold ≤ N) :
    bareDue N + (∑ p ∈ bare N, ∑ q ∈ A79N07.others N p, Base57.pay N q) =
      0.178 * (bare N).card := by
  rw [bareDue,← sum_add_distrib,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hl,hu,hb⟩ := mem_filter.mp hp
  have hf := (mem_filter.mp hl).1
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have he := Article169.BQ16.side_eq hv
  have eq := A85N11.adjusted_eq hf hn
  rw [Nat.choose_eq_zero_of_lt (show Base60.b N p < 2 by omega),
    Nat.choose_eq_zero_of_lt (show countAt N p 2 < 3 by omega),A81N07.hits,hu] at eq
  simp only [Nat.cast_zero,mul_zero,add_zero,sub_zero] at eq
  rw [eq,Exact78.raw,Base57.score,Base57.cost,Article169.A79N07.off_pay,A79N07.others,
    sum_sdiff_eq_sub (Article169.A86N11.off_sub hn hl)]
  ring

theorem count_support (hn : threshold ≤ N) (he : Even N) :
    1.6758081375357197 * H N + 5.56224263952337 * (H N / log N) +
      ((Band59.short N).card:ℝ) + carry N + (500/89) * (bareRefund N +
        ∑ p ∈ bare N, ∑ q ∈ A79N07.others N p, Base57.pay N q) <
    ((bare N).card:ℝ) + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hp := P13.hpos (above hn)
  linarith only [bare_identity hn,bare_margin hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms bare_expense
#print axioms bare_margin
#print axioms bare_identity
#print axioms count_support
end Medium

/-! Final option. The pure cubic error is already included, at full
weight, in Window79.extra. Cancel it there, retaining the other terms. -/
open private Article169.A79N13.anchor_upper from A79N13

def surplus (N : ℕ) := carry N - A79N13.anchorErr N

theorem surplus_ge (hn : threshold ≤ N) (he : Even N) :
    (500/89) * A79N04.reserve N + A79N13.returned N + A79N13.gain N +
      A81N13.extra N + (500/89) * (A81N04.earlyRebate N + A81N04.retainedRebate N) ≤
    surplus N := by
  have h := carry_ge hn he
  unfold Window79.extra at h
  unfold surplus
  linarith only [h,A79N04.Estimate.fee_nonneg N]

theorem surplus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ surplus N := by
  linarith only [surplus_ge hn he,A79N04.reserve_nonneg N,A79N13.returned_nonneg N,
    A79N13.gain_nonneg N,A81N13.extra_nonneg hn,A81N04.earlyRebate_nonneg N,
    A81N04.retainedRebate_nonneg N]

theorem principal (hn : threshold ≤ N) (he : Even N) :
    0.36203622467723099 * H N + 0.990079189835159897 * (H N / log N) +
      0.178 * (surplus N + (Band59.short N).card) + refund N <
    due N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hp := P13.hpos (above hn)
  have h4 : 0 ≤ A85N12.net a 4 := sum_nonneg fun _ _ => abs_nonneg _
  unfold surplus carry B81N20.margin
  linarith only [A85N12.balance a hn he,A79N04.book hn,Balance78.separate hn,
    Product86.off_diagonal hn he,Article169.A79N13.anchor_upper hn he,corrected a hn,hp,
    h4,expense hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem count_of_due (hn : threshold ≤ N) (he : Even N)
    (h : due N - refund N ≤ 0.36203622467723099 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,principal hn he,surplus_nn hn he,
    Nat.cast_nonneg (α:=ℝ) (Band59.short N).card,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

#print axioms surplus_nn
#print axioms principal
#print axioms count_of_due
end Article169.C86N14
