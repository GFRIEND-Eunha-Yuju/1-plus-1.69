import Rank86
import B86N11
import B86N18

/-! Settle the mixed incidence once at its signed price. The stage and
the free set differ on exceptional rows and on some short semiprimes.
Both differences are paid explicitly before the rectangle is estimated. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.C86N20
open Finset Real Sift Charge55 BQ16 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (box d left right stage u actual paid selected missed hits)
open A85N11 (live adjusted returned)
open B86N11 (spare receipt overlap paired due refund)
open private Article169.A81N07.facts Article169.A81N07.region
 Article169.A81N07.X Article169.A81N07.base_lower Article169.A81N07.rad
 Article169.A81N07.free_sub Article169.A81N07.moment Article169.A81N07.stage_eq from A81N07
open private Article169.A78N02.scale from A78N02
open private Article169.A77N01.log_down from A77N01
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.B86N11.wt Article169.B86N11.act Article169.B86N11.err
  Article169.B86N11.discrepancy Article169.B86N11.factor Article169.B86N11.left_upper from B86N11
open private Article169.A78N13.main_bounds Article169.A78N13.pair_debits
  Article169.A78N13.same Article169.A78N13.mixed Article169.A78N13.nn from A78N13
open private Article169.A86N11.errors from A86N11
variable {N p q : ℕ} {x : ℕ × ℕ}
local notation "rad" => Article169.A81N07.rad
local notation "facts" => Article169.A81N07.facts
local notation "region" => Article169.A81N07.region
local notation "X₀" => Article169.A81N07.X
local notation "act" => Article169.B86N11.act
local notation "err" => Article169.B86N11.err
attribute [local irreducible] Mertens52.eps

/-- The contribution not shared between the raw rectangle and the free rows. -/
theorem lost_hits (hn : threshold ≤ N) :
    actual N - ∑ p ∈ Unified77.free N, hits N p ≤ 243 * (H N / 10^150) := by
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
  have h : paid N = (∑ p ∈ missed N, hits N p) + ∑ p ∈ Unified77.free N, hits N p :=
    (sum_sdiff (Article169.A81N07.free_sub hn)).symm
  linarith only [h,hsum,ht,hb,BN09.exceptional_card hn,P13.hpos (above hn)]

/- Recompute the majorant at the net endpoints. The signs of both
slopes keep the direction of the one-dimensional moment estimates. -/
open private Article169.Next75A19.strip from Next75A19
open private Article169.A86N11.split_interval from A86N11
local notation "strip" => Article169.Next75A19.strip

private def arc (t s : ℝ) := t^2 - (s-0.150625)^2
private def inside (N : ℕ) (t : ℝ) := strip N (0.150625-t) (0.150625+t)
private def curve (N : ℕ) (t : ℝ) := ∑ q ∈ inside N t, arc t (size N q) * Z13.a q

private theorem curve_step (hn : threshold ≤ N) {t : ℝ}
    (ht : 0 ≤ t) (hu : t + 0.000001 ≤ 0.016125) :
    curve N t + ((t+0.000001)^2-t^2) * (11.99*t-2/10^12) ≤
      curve N (t+0.000001) := by
  have hl : 0 < 0.150625 - t := by linarith
  have hh : 0 < 0.150625 + t := by linarith
  have hm : 11.99*t - 2/10^12 ≤ ∑ q ∈ inside N t, Z13.a q := by
    refine le_trans ?_ (BD11.interval_lower hn (a:=0.150625-t) (b:=0.150625+t)
      (by linarith) (by linarith) (by linarith))
    refine sub_le_sub ?_ le_rfl
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (div_pos hh hl))
    rw [inv_div,le_sub_comm,div_le_iff₀ hh]
    linarith only [ht,mul_le_mul_of_nonneg_left hu ht]
  have hs : inside N t ⊆ inside N (t+0.000001) := by
    have hl' := Article169.A86N11.split_interval hn
      (show 0.150625-(t+0.000001) ≤ 0.150625-t by linarith) (show 0.150625-t ≤ 0.150625+t by linarith)
    have hu' := Article169.A86N11.split_interval hn
      (show 0.150625-(t+0.000001) ≤ 0.150625+t by linarith)
      (show 0.150625+t ≤ 0.150625+(t+0.000001) by linarith)
    unfold inside
    rw [hu'.1,hl'.1]
    exact subset_trans subset_union_right subset_union_left
  have h0 : 0 ≤ (t+0.000001)^2-t^2 := by linarith only [ht]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm h0)).trans ?_
  unfold curve
  rw [mul_sum,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · exact sum_le_sum fun p _ => by unfold arc; exact le_of_eq (by ring)
  intro q hq _
  obtain ⟨hp,_,ha,hb⟩ := facts hn hq
  apply mul_nonneg _ (div_nonneg zero_le_one (sub_nonneg.mpr
    (by exact_mod_cast hp.one_le : (1:ℝ) ≤ q)))
  unfold arc
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le)]

private theorem curve_total (hn : threshold ≤ N) :
    0.00003348396 ≤ ∑ q ∈ right N, arc 0.016125 (size N q) * Z13.a q := by
  have aux (k : ℕ) (hk : k * (0.000001:ℝ) ≤ 0.016125) :
      7.99 * (k * (0.000001:ℝ))^3 - 0.000001 * (k * (0.000001:ℝ)) ≤
        curve N (k * (0.000001:ℝ)) := by
    induction k with
    | zero => simp [curve,inside,Article169.Next75A19.strip]
    | succ k ih =>
      push_cast at hk ⊢
      rw [add_mul,one_mul] at hk ⊢
      have ht : 0 ≤ (k:ℝ) * 0.000001 := by positivity
      have hs := curve_step hn ht hk
      linarith only [hs,ih (by linarith only [hk]),hk,sq_nonneg ((k:ℝ) * 0.000001)]
  have h := aux 16125 (by norm_num)
  rw [show (↑(16125:ℕ):ℝ)*0.000001 = 0.016125 by norm_num] at h
  unfold curve inside at h
  rw [show (0.150625:ℝ)-0.016125=0.1345 by norm_num,
    show (0.150625:ℝ)+0.016125=0.16675 by norm_num] at h
  exact (by norm_num : (0.00003348396:ℝ) ≤ 7.99*0.016125^3-0.000001*0.016125).trans h

private def plane (r s : ℝ) := (9.38683443*s - 1.15055655)*r + (0.767094981*s - 0.0890770269)
private def residue (r s : ℝ) :=
  plane r s * (0.499899-r-s) - (s-0.1165)*(3.56214521*0.105)

private theorem vertical {r s : ℝ} (hr : 0.105 ≤ r) (hs : 0.1345 ≤ s) (hu : s ≤ 0.16675)
    (hl : 0 ≤ residue r 0.1345) (hh : 0 ≤ residue r 0.16675) :
    1.75 * arc 0.016125 s ≤ residue r s := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
  unfold residue plane arc at *
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hl,mul_nonneg (sub_nonneg.mpr hs) hh,
    mul_nonneg (show 0 ≤ 9.38683443*r+0.767094981-1.75 by linarith only [hr]) h]

private theorem kernel {r s : ℝ} (hr : 0.105 ≤ r) (ht : r ≤ 0.1345)
    (hs : 0.1345 ≤ s) (hu : s ≤ 0.16675) :
    (s-0.1165)*((3.56214521*0.105)/(0.499899-(r+s))) ≤ plane r s - 6.7 * arc 0.016125 s := by
  rw [← mul_div_assoc,div_le_iff₀ (by linarith only [hu,ht] : 0 < 0.499899-(r+s))]
  have hl := vertical (r:=0.105) (by norm_num) hs hu
    (by norm_num [residue,plane]) (by norm_num [residue,plane])
  have hh := vertical (r:=0.1345) (by norm_num) hs hu
    (by norm_num [residue,plane]) (by norm_num [residue,plane])
  have h := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ht)
  have hw := mul_nonneg (by linarith only [hr,hs] : 0 ≤ 1.75 - 6.7*(0.499899-r-s))
    (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu))
  unfold residue plane arc at *
  linarith only [hw,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hl),mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hh),
    mul_nonneg (show 0 ≤ 9.38683443*s-1.15055655 by linarith only [hs]) h]

private def wt (N : ℕ) (x : ℕ × ℕ) := size N x.2 - 0.1165
private def main (N : ℕ) (x : ℕ × ℕ) :=
  (plane (size N x.1) (size N x.2) - 6.7 * arc 0.016125 (size N x.2)) * (Z13.a x.1 * Z13.a x.2)
private theorem cell (hn : threshold ≤ N) (he : Even N) (hx : x ∈ box N) :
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

private theorem surface (hn : threshold ≤ N) : (∑ x ∈ box N, main N x) ≤ 0.0029647111 := by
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
  let w := ∑ q ∈ right N, arc 0.016125 (size N q) * Z13.a q
  have hw : 0.00003348396 ≤ w := curve_total hn
  have hsx : 0.2476 ≤ sx := by
    have h : 0.247601 ≤ log (0.1345/0.105) := by
      apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
    exact le_trans (by linarith only [h]) (BD11.interval_lower hn
      (by norm_num : (0.01:ℝ) ≤ 0.105) (by norm_num : (0.105:ℝ) ≤ 0.1345) (by norm_num))
  have e : (∑ x ∈ box N, main N x) =
      (9.38683443*my - 1.15055655*sy)*mx + (0.767094981*my-0.0890770269*sy - 6.7*w)*sx := by
    rw [A81N07.box,sum_product,mul_comm _ mx,mul_comm _ sx]
    dsimp only [mx,my,sx,sy,w]
    simp only [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold main plane
    ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_right (show 9.38683443*my - 1.15055655*sy ≤ 0.05543459 by
    linarith only [hy,hl]) hm
  have h2 := mul_le_mul_of_nonneg_right (show 0.767094981*my-0.0890770269*sy - 6.7*w ≤ 0.005593356 - 6.7*0.00003348396 by
    linarith only [hy,hl,hw]) hs
  have hu : sx ≤ 0.247604 := Article169.B86N11.left_upper hn
  linarith only [h1,h2,hu,hx]

theorem net_rectangle (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, wt N x * act N x) ≤ 0.03171541 * H N := by
  have ht := sum_le_sum fun x hx => cell hn he (x:=x) hx
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hm := mul_le_mul_of_nonneg_left (surface hn) hX
  unfold Article169.A81N07.X at ht hm
  linarith only [ht,hm,Article169.A78N02.scale hn he,
    Article169.B86N11.discrepancy hn he,P13.hpos (above hn)]

/-- The original mixed refund is retained, including on rows with
several mixed incidences. Only the price of the full rectangle changes. -/
theorem actual_rebate (hn : threshold ≤ N) (he : Even N) :
    overlap N + spare N - 0.03875 * (∑ p ∈ Unified77.free N, hits N p) ≤
      0.031715411 * H N := by
  have h (x : ℕ × ℕ) : act N x =
      ∑ p ∈ stage N, if d x ∣ N-p then (1:ℝ) else 0 := by
    rw [Article169.B86N11.act,← V04.sift_mark,expand _ _ _ (is_prime _ _),
      Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  have ht : overlap N + spare N =
      (∑ x ∈ box N, wt N x * act N x) + 0.03875 * actual N := by
    rw [spare,add_comm,sub_add_cancel,A81N07.transpose hn,mul_sum,← sum_add_distrib]
    unfold receipt
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    change _ = wt N x * act N x + 0.03875 * act N x
    rw [← add_mul,show wt N x + 0.03875 = Article169.B86N11.wt N x by
      unfold wt Article169.B86N11.wt;ring,h]
    simp only [mul_sum,mul_ite,mul_one,mul_zero]
  linarith only [ht,net_rectangle hn he,lost_hits hn,P13.hpos (above hn)]

/-- The same pair can be given an ordinary fee and a positive
two-side payment. Charge their sum against the one pair moment. -/
def pairBill (N : ℕ) :=
  (∑ p ∈ V20.survivors N, A85N11.pair N p) + 0.0221 * A86N11.countPairs N

theorem pair_upper (hn : threshold ≤ N) (he : Even N) :
    pairBill N ≤ 0.050740744266406 * H N := by
  obtain ⟨h1,h2,h3⟩ := Article169.A78N13.main_bounds hn he
  unfold pairBill A86N11.countPairs
  simp only [A85N11.pair,sum_add_distrib,← mul_sum]
  simp only [BQ16.diag,cross] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3,(Article169.A86N11.errors hn he).1,
    Article169.A78N13.pair_debits N,Article169.A78N13.nn N (Article169.A78N13.same N 1),
    Article169.A78N13.nn N (Article169.A78N13.mixed N),P13.hpos (above hn)]

theorem paired_eq (hn : threshold ≤ N) :
    paired N + A86N11.unused N 0.0221 = 0.0221 * A86N11.countPairs N := by
  have heq : (∑ p ∈ A86N11.doubles N, max (0.0221 - adjusted N p) 0) =
      ((A86N11.doubles N).card:ℝ) * 0.0221 - paired N := by
    rw [paired,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    refine sum_congr rfl fun p hp => max_eq_left (sub_nonneg.mpr ?_)
    obtain ⟨hl,hb⟩ := mem_filter.mp hp
    obtain ⟨hf,ha⟩ := mem_filter.mp hl
    rcases (A85N11.active hn hf ha).2 with h|h|h
    · omega
    · omega
    exact h.2.2
  rw [A86N11.unused,heq]
  ring

def saving (N : ℕ) := 0.050740744266406 * H N - pairBill N

theorem saving_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ saving N :=
  sub_nonneg.mpr (pair_upper hn he)

theorem higher (hn : threshold ≤ N) (he : Even N) :
    A79N08.higher N ≤ (500/89) * (due N - refund N - saving N +
        0.082456155266406 * H N) := by
  unfold A79N08.higher refund saving pairBill
  linarith only [A85N11.account hn,B86N11.partition hn,paired_eq hn,actual_rebate hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    2.13574489614428 * H N + 6.189014563191332844 * (H N / log N) + Rank86.kept N <
      A81N14.residual N + (500/89) * (due N - refund N - saving N) +
        ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [Rank86.margin hn he,higher hn he,P13.hpos (above hn)]

theorem budget (hn : threshold ≤ N) (he : Even N) :
    0.04359462242768 * H N + 1.10164 * (H N / log N) + 0.178 * Rank86.kept N <
      due N - refund N - saving N +
        0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hp := P13.hpos (above hn)
  linarith only [joint hn he,B86N18.residual_bound hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : due N - refund N ≤ 0.04359462242768 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,budget hn he,saving_nn hn he,Rank86.kept_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- Receipts from the anchor class are disjoint from the two
unanchored classes whose mixed and double payments were reduced. -/
def anchorCredit (N : ℕ) :=
  A85N18.relief N + 1.39099 * A86N18.unused N 0.001248 +
    A86N18.spare N + A86N18.refund N

theorem anchor_nn (hn : threshold ≤ N) : 0 ≤ anchorCredit N := by
  unfold anchorCredit
  linarith only [A85N18.relief_nn N,A86N18.unused_nn N 0.001248,
    A86N18.spare_nn N,B86N18.refund_nn hn]

theorem full (hn : threshold ≤ N) (he : Even N) :
    0.04359462242768 * H N + 1.10164 * (H N / log N) +
      saving N + 0.178 * (Rank86.kept N + anchorCredit N) <
    due N - refund N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hp := P13.hpos (above hn)
  unfold anchorCredit
  linarith only [joint hn he,A86N18.residual_absolute hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms lost_hits
#print axioms net_rectangle
#print axioms actual_rebate
#print axioms pair_upper
#print axioms joint
#print axioms budget
#print axioms point
#print axioms full
end Article169.C86N20
