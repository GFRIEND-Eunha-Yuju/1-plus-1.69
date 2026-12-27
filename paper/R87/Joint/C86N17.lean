import Close86

/-! Net the actual side-by-medium incidence payment against the mixed
rectangle before applying the upper sieve. All old refunds survive. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.C86N17
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (box d left right stage u)
open A85N11 (live adjusted returned)
open private Article169.A81N07.facts Article169.A81N07.region Article169.A81N07.inj
 Article169.A81N07.X Article169.A81N07.base_lower Article169.A81N07.rad
 Article169.A81N07.free_sub Article169.A81N07.moment Article169.A81N07.stage_eq
 Article169.A81N07.side_cnt Article169.A81N07.mid_cnt Article169.A81N07.cnt
 Article169.A81N07.small_price from A81N07
open private Article169.A85N11.Shift.corrected Article169.A85N11.Shift.rectangle_cost from A85N11
open private Article169.Next75A19.strip from Next75A19
open private Article169.A78N02.scale from A78N02
open private Article169.A77N01.log_down from A77N01
open private Article169.A86N11.split_interval Article169.A86N11.off_sub from A86N11
open private Article169.A79N07.off_pay from A79N07
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.BQ01.other_eq from Route60.Q01
variable {N p q : ℕ} {x : ℕ × ℕ}
local notation "strip" => Article169.Next75A19.strip
local notation "rad" => Article169.A81N07.rad
local notation "facts" => Article169.A81N07.facts
local notation "region" => Article169.A81N07.region
local notation "X₀" => Article169.A81N07.X
attribute [local irreducible] Mertens52.eps


open A81N07 (actual paid selected missed)
open B86N11 (overlap paired due refund spare receipt)
open private Article169.B86N11.factor Article169.B86N11.err
  Article169.B86N11.discrepancy Article169.B86N11.left_upper
  Article169.B86N11.act Article169.B86N11.wt from B86N11
open private Article169.A86N11.errors from A86N11
open private Article169.A78N13.main_bounds Article169.A78N13.pair_debits
  Article169.A78N13.nn Article169.A78N13.same Article169.A78N13.mixed from A78N13
private def plane (r s : ℝ) := (9.38683442970*s - 1.15055655426)*r + (0.76709498098*s - 0.08907702694)
private def residue (r s : ℝ) :=
  plane r s * (0.499899-r-s) - (s-0.1165)*(3.56214521*0.105)

private theorem vertical {r s : ℝ} (hr : 0 ≤ r) (hs : 0.1345 ≤ s) (hu : s ≤ 0.16675)
    (hl : 0 ≤ residue r 0.1345) (hh : 0 ≤ residue r 0.16675) :
    0 ≤ residue r s := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
  unfold residue plane at *
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hl,mul_nonneg (sub_nonneg.mpr hs) hh,
    mul_nonneg (show 0 ≤ 9.38683442970*r+0.76709498098 by positivity) h]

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
    mul_nonneg (show 0 ≤ 9.38683442970*s-1.15055655426 by linarith only [hs]) h]

private def wt (N : ℕ) (x : ℕ × ℕ) := size N x.2 - 0.1165
private def main (N : ℕ) (x : ℕ × ℕ) :=
  plane (size N x.1) (size N x.2) * (Z13.a x.1 * Z13.a x.2)
private theorem point (hn : threshold ≤ N) (he : Even N) (hx : x ∈ box N) :
    wt N x * Article169.B86N11.act N x ≤ X₀ N * main N x + 0.05025 * Article169.B86N11.err N (d x) := by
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

private theorem surface (hn : threshold ≤ N) : (∑ x ∈ box N, main N x) ≤ 0.00302025735 := by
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
      (9.38683442970*my - 1.15055655426*sy)*mx + (0.76709498098*my-0.08907702694*sy)*sx := by
    rw [A81N07.box,sum_product,mul_comm _ mx,mul_comm _ sx]
    dsimp only [mx,my,sx,sy]
    simp only [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold main plane
    ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_right (show 9.38683442970*my - 1.15055655426*sy ≤ 0.05543458159 by
    linarith only [hy,hl]) hm
  have h2 := mul_le_mul_of_nonneg_right (show 0.76709498098*my-0.08907702694*sy ≤ 0.00559335546 by
    linarith only [hy,hl]) hs
  have hu : sx ≤ 0.247604 := Article169.B86N11.left_upper hn
  linarith only [h1,h2,hu,hx]

theorem mixed (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, wt N x * Article169.B86N11.act N x) ≤ 0.03230943932 * H N := by
  have ht := sum_le_sum fun x hx => point hn he (x:=x) hx
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hm := mul_le_mul_of_nonneg_left (surface hn) hX
  unfold Article169.A81N07.X at ht hm
  linarith only [ht,hm,Article169.A78N02.scale hn he,
    Article169.B86N11.discrepancy hn he,P13.hpos (above hn)]


theorem joint_rectangle (hn : threshold ≤ N) (he : Even N) :
    overlap N + spare N - 0.03875 * actual N ≤ 0.03230943932 * H N := by
  have hi := mixed hn he
  have ht : (∑ x ∈ box N, Article169.B86N11.wt N x * Article169.B86N11.act N x) =
      ∑ p ∈ stage N, receipt N p := by
    have h (x : ℕ × ℕ) : Article169.B86N11.act N x =
        ∑ p ∈ stage N, if d x ∣ N-p then (1:ℝ) else 0 := by
      rw [Article169.B86N11.act,← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
      refine sum_congr rfl fun p _ => ?_
      unfold indicator V04.mark
      split_ifs <;> ring
    simp only [h,mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm]
    rfl
  rw [spare,add_comm (overlap N),sub_add_cancel,← ht,A81N07.transpose hn,mul_sum,← sum_sub_distrib]
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) hi
  unfold wt Article169.B86N11.wt Article169.B86N11.act
  ring

theorem cleared_hits (hn : threshold ≤ N) :
    actual N - (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤ H N / 10^130 := by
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
  linarith only [BN09.exceptional_card hn,hb,hsum,ht,P13.hpos (above hn)]

theorem net_mixed (hn : threshold ≤ N) (he : Even N) :
    overlap N + spare N - 0.03875 * (∑ p ∈ Unified77.free N, A81N07.hits N p)
      ≤ 0.032309439321 * H N := by
  linarith only [joint_rectangle hn he,cleared_hits hn,P13.hpos (above hn)]

theorem charged (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N + returned N + spare N +
      A86N11.unused N 0.0221 ≤ B86N11.due N + 0.083050183625 * H N := by
  obtain ⟨h1,h2,h3⟩ := Article169.A78N13.main_bounds hn he
  have h := A85N11.account hn
  simp only [A85N11.pair,sum_add_distrib,← mul_sum] at h
  simp only [BQ16.diag,cross] at h1 h2 h3
  linarith only [h,h1,h2,h3,net_mixed hn he,B86N11.partition hn,
    B86N11.double_cap hn he,P13.hpos (above hn),(Article169.A86N11.errors hn he).1,
    Article169.A78N13.pair_debits N,Article169.A78N13.nn N (Article169.A78N13.same N 1),
    Article169.A78N13.nn N (Article169.A78N13.mixed N)]

theorem thin_bound (hn : threshold ≤ N) (he : Even N) :
    0.043000594069 * H N < Close86.thinCost N + 0.178 * Close86.gap N := by
  have h := Rank86.margin hn he
  unfold A79N08.higher at h
  unfold Close86.thinCost Close86.credit Close86.gap refund
  linarith only [h,charged hn he,A86N18.residual_absolute hn he,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N)
    (h : B86N11.due N - refund N ≤ 0.043000594069 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have h₁ := thin_bound hn he
  unfold Close86.thinCost Close86.gap at h₁
  linarith only [h₁,h,Close86.credit_nn hn he]

#print axioms joint_rectangle
#print axioms charged
#print axioms thin_bound
#print axioms count

section Signed

set_option maxHeartbeats 70000000
open Tables
open A86N17 (hold)
open private Article169.BE09.part from Route56.E09
open private Article169.BP16.split2 Article169.BP16.decomp Article169.BP16.mix
  Article169.BP16.cut from Route59.P16
open private Article169.BN16.length_le from Route58.N16
local notation "P" => Article169.BE09.part
local notation "mix" => Article169.BP16.mix
local notation "cut₀" => Article169.BP16.cut

def ticket (s : List ℕ) : ℤ := BE10.graded true s + BE10.extra s +
    A86N17.gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) + P hold 2 s

private def add (u : List ℕ) (i : ℕ) : ℤ :=
  mix hold 1 u [i] - Duo55.fee i
private def augmented (u : List ℕ) (i : ℕ) : ℤ :=
  add u i + (u.count 0 : ℤ) *
    ((if i = 3 then 32770000 else 0) + (if i = 4 then 15840000 else 0))

-- Dual price per remaining cost unit.
private def slope (u : List ℕ) : ℤ :=
  if u == [0, 0, 0] then 50943396 else
  if u == [0, 0, 1] then 211075 else
  if u == [0, 0, 2] then 34953048 else
  if u == [0, 1, 1] then 192336 else
  if u == [0, 1, 2] then 124180 else
  if u == [0, 2, 2] then 99282 else
  if u == [0, 0, 0, 0] then 533439 else
  if u == [0, 0, 0, 1] then 474618 else
  if u == [0, 0, 0, 2] then 449720 else
  if u == [0, 0, 1, 1] then 422149 else
  if u == [0, 0, 1, 2] then 390899 else
  if u == [0, 0, 2, 2] then 366001 else
  if u == [0, 1, 1, 1] then 403411 else
  if u == [0, 1, 1, 2] then 332078 else
  if u == [0, 1, 2, 2] then 307180 else
  if u == [0, 2, 2, 2] then 282282 else
  if u == [0, 0, 0, 0, 0] then 800159 else
  if u == [0, 0, 0, 0, 1] then 741337 else
  if u == [0, 0, 0, 0, 2] then 716439 else
  if u == [0, 0, 0, 1, 1] then 682516 else
  if u == [0, 0, 0, 1, 2] then 657618 else
  if u == [0, 0, 0, 2, 2] then 632720 else
  if u == [0, 0, 1, 1, 1] then 633224 else
  if u == [0, 0, 1, 1, 2] then 598797 else
  if u == [0, 0, 1, 2, 2] then 573899 else
  if u == [0, 0, 2, 2, 2] then 549001 else
  if u == [0, 1, 1, 1, 1] then 614485 else
  if u == [0, 1, 1, 1, 2] then 539976 else
  if u == [0, 1, 1, 2, 2] then 515078 else
  if u == [0, 1, 2, 2, 2] then 490180 else
  if u == [0, 2, 2, 2, 2] then 465282 else
  if u == [0, 0, 0, 0, 0, 0] then 1066878 else
  if u == [0, 0, 0, 0, 0, 1] then 1008057 else
  if u == [0, 0, 0, 0, 0, 2] then 983159 else
  if u == [0, 0, 0, 0, 1, 1] then 949236 else
  if u == [0, 0, 0, 0, 1, 2] then 924338 else
  if u == [0, 0, 0, 0, 2, 2] then 899440 else
  if u == [0, 0, 0, 1, 1, 1] then 890414 else
  if u == [0, 0, 0, 1, 1, 2] then 865516 else
  if u == [0, 0, 0, 1, 2, 2] then 840619 else
  if u == [0, 0, 0, 2, 2, 2] then 815721 else
  if u == [0, 0, 1, 1, 1, 1] then 844298 else
  if u == [0, 0, 1, 1, 1, 2] then 806695 else
  if u == [0, 0, 1, 1, 2, 2] then 781797 else
  if u == [0, 0, 1, 2, 2, 2] then 756899 else
  if u == [0, 0, 2, 2, 2, 2] then 732002 else
  if u == [0, 1, 1, 1, 1, 1] then 825559 else
  if u == [0, 1, 1, 1, 1, 2] then 753890 else
  if u == [0, 1, 1, 1, 2, 2] then 722976 else
  if u == [0, 1, 1, 2, 2, 2] then 698078 else
  if u == [0, 1, 2, 2, 2, 2] then 673180 else
  if u == [0, 2, 2, 2, 2, 2] then 648282 else
  if u == [0, 0, 0, 0, 0, 0, 0] then 1333597 else
  if u == [0, 0, 0, 0, 0, 0, 1] then 1274776 else
  if u == [0, 0, 0, 0, 0, 0, 2] then 1249878 else
  if u == [0, 0, 0, 0, 0, 1, 1] then 1215955 else
  if u == [0, 0, 0, 0, 0, 1, 2] then 1191057 else
  if u == [0, 0, 0, 0, 0, 2, 2] then 1166159 else
  if u == [0, 0, 0, 0, 1, 1, 1] then 1157134 else
  if u == [0, 0, 0, 0, 1, 1, 2] then 1132236 else
  if u == [0, 0, 0, 0, 1, 2, 2] then 1107338 else
  if u == [0, 0, 0, 0, 2, 2, 2] then 1082440 else
  if u == [0, 0, 0, 1, 1, 1, 1] then 1098312 else
  if u == [0, 0, 0, 1, 1, 1, 2] then 1073415 else
  if u == [0, 0, 0, 1, 1, 2, 2] then 1048517 else
  if u == [0, 0, 0, 1, 2, 2, 2] then 1023619 else
  if u == [0, 0, 0, 2, 2, 2, 2] then 998721 else
  if u == [0, 0, 1, 1, 1, 1, 1] then 1055373 else
  if u == [0, 0, 1, 1, 1, 1, 2] then 1014593 else
  if u == [0, 0, 1, 1, 1, 2, 2] then 989695 else
  if u == [0, 0, 1, 1, 2, 2, 2] then 964798 else
  if u == [0, 0, 1, 2, 2, 2, 2] then 939900 else
  if u == [0, 0, 2, 2, 2, 2, 2] then 915002 else
  if u == [0, 1, 1, 1, 1, 1, 1] then 1045511 else
  if u == [0, 1, 1, 1, 1, 1, 2] then 1004829 else
  if u == [0, 1, 1, 1, 1, 2, 2] then 964147 else
  if u == [0, 1, 1, 1, 2, 2, 2] then 923465 else
  if u == [0, 1, 1, 2, 2, 2, 2] then 882782 else
  if u == [0, 1, 2, 2, 2, 2, 2] then 856181 else
  if u == [0, 2, 2, 2, 2, 2, 2] then 831283 else
  if u == [0, 0, 0, 0, 0, 0, 0, 0] then 1600317 else
  if u == [0, 0, 0, 0, 0, 0, 0, 1] then 1541495 else
  if u == [0, 0, 0, 0, 0, 0, 0, 2] then 1516598 else
  if u == [0, 0, 0, 0, 0, 0, 1, 1] then 1482674 else
  if u == [0, 0, 0, 0, 0, 0, 1, 2] then 1457776 else
  if u == [0, 0, 0, 0, 0, 0, 2, 2] then 1432878 else
  if u == [0, 0, 0, 0, 0, 1, 1, 1] then 1423853 else
  if u == [0, 0, 0, 0, 0, 1, 1, 2] then 1398955 else
  if u == [0, 0, 0, 0, 0, 1, 2, 2] then 1374057 else
  if u == [0, 0, 0, 0, 0, 2, 2, 2] then 1349159 else
  if u == [0, 0, 0, 0, 1, 1, 1, 1] then 1365032 else
  if u == [0, 0, 0, 0, 1, 1, 1, 2] then 1340134 else
  if u == [0, 0, 0, 0, 1, 1, 2, 2] then 1315236 else
  if u == [0, 0, 0, 0, 1, 2, 2, 2] then 1290338 else
  if u == [0, 0, 0, 0, 2, 2, 2, 2] then 1265440 else
  if u == [0, 0, 0, 1, 1, 1, 1, 1] then 1306211 else
  if u == [0, 0, 0, 1, 1, 1, 1, 2] then 1281313 else
  if u == [0, 0, 0, 1, 1, 1, 2, 2] then 1256415 else
  if u == [0, 0, 0, 1, 1, 2, 2, 2] then 1231517 else
  if u == [0, 0, 0, 1, 2, 2, 2, 2] then 1206619 else
  if u == [0, 0, 0, 2, 2, 2, 2, 2] then 1181721 else
  if u == [0, 0, 1, 1, 1, 1, 1, 1] then 1266447 else
  if u == [0, 0, 1, 1, 1, 1, 1, 2] then 1222492 else
  if u == [0, 0, 1, 1, 1, 1, 2, 2] then 1197594 else
  if u == [0, 0, 1, 1, 1, 2, 2, 2] then 1172696 else
  if u == [0, 0, 1, 1, 2, 2, 2, 2] then 1147798 else
  if u == [0, 1, 1, 1, 1, 1, 1, 1] then 1296450 else
  if u == [0, 1, 1, 1, 1, 1, 1, 2] then 1255768 else
  if u == [0, 1, 1, 1, 1, 1, 2, 2] then 1215086 else
  if u == [0, 1, 1, 1, 1, 2, 2, 2] then 1174403 else
  if u == [0, 0, 0, 0, 0, 0, 0, 0, 0] then 1867036 else
  if u == [0, 0, 0, 0, 0, 0, 0, 0, 1] then 1808215 else
  if u == [0, 0, 0, 0, 0, 0, 0, 0, 2] then 1783317 else
  if u == [0, 0, 0, 0, 0, 0, 0, 1, 1] then 1749394 else
  if u == [0, 0, 0, 0, 0, 0, 0, 1, 2] then 1724496 else
  if u == [0, 0, 0, 0, 0, 0, 0, 2, 2] then 1699598 else
  if u == [0, 0, 0, 0, 0, 0, 1, 1, 1] then 1690572 else
  if u == [0, 0, 0, 0, 0, 0, 1, 1, 2] then 1665674 else
  if u == [0, 0, 0, 0, 0, 0, 1, 2, 2] then 1640777 else
  if u == [0, 0, 0, 0, 0, 1, 1, 1, 1] then 1631751 else

  0


-- On the two critical fibres, use the integer number of 191-unit
-- blocks. The distinguished mark is removed before rounding.
private def unit (u : List ℕ) : ℕ :=
  if u == [0,0,0] || u == [0,0,2] then 191 else 1
private def tokens (u : List ℕ) (i : ℕ) := X08.pr i / unit u
private def room (u : List ℕ) (i : ℕ) :=
  (1148 - ((u.map X08.pr).sum + X08.pr i)) / unit u

private theorem token_cost (u r : List ℕ) :
    (r.map (tokens u)).sum * unit u ≤ (r.map X08.pr).sum := by
  induction r with
  | nil => simp
  | cons j r ih =>
    simp only [List.map_cons,List.sum_cons,add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih

private def seed (u : List ℕ) : Prop :=
  0 ≤ slope u ∧ ∀ i ∈ List.range 16, 3 ≤ i →
    augmented u i ≤ slope u * tokens u i ∧
    (i = 3 ∨ i = 4 → ticket u + augmented u i +
        slope u * room u i ≤ 0)
private instance (u : List ℕ) : Decidable (seed u) := by unfold seed; infer_instance
private def cert (k : ℕ) : Prop :=
  ∀ u ∈ X01.enum cut₀ k 1 0, 0 < u.count 0 → (u.map X08.pr).sum + 154 ≤ 1148 → seed u
private instance (k : ℕ) : Decidable (cert k) := by unfold cert; infer_instance
private theorem tested (k : ℕ) (hk : k ≤ 9) : cert k := by
  interval_cases k <;> decide +kernel

private theorem tail_zero (f : List ℕ → ℤ)
    (hf : ∀ i ∈ List.range 16, 3 ≤ i → ∀ j ∈ List.range 16, 3 ≤ j → f [i,j] = 0)
    (t : List ℕ) (ht : ∀ i ∈ t, 3 ≤ i ∧ i < 16) : P f 2 t = 0 := by
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hm,hl⟩ := List.mem_sublistsLen.mp hv
  match v with
  | [i,j] =>
    have hi := ht i (hm.subset (by simp))
    have hj := ht j (hm.subset (by simp))
    exact hf i (List.mem_range.mpr hi.2) hi.1 j (List.mem_range.mpr hj.2) hj.1
  | [] | [_] | _::_::_::_ => simp at hl

private theorem expand_ticket (u t : List ℕ) (hu : ∀ i ∈ u, i < 3)
    (ht : ∀ i ∈ t, 3 ≤ i ∧ i < 16) :
    ticket (u++t) = ticket u + (t.map (add u)).sum := by
  have h0 := tail_zero hold (by decide +kernel) t ht
  have hd := tail_zero (BE10.debitPair true) (by decide +kernel) t ht
  have hm : P (mix (BE10.debitPair true) 1 u) 1 t = 0 := by
    have he : ∀ i ∈ List.range 16, 3 ≤ i → ∀ j ∈ List.range 3,
        BE10.debitPair true [j,i] = 0 := by decide +kernel
    simp only [Article169.BE09.part,Article169.BP16.mix,List.sublistsLen_one,List.map_map,Function.comp_def]
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    apply List.sum_eq_zero
    intro b hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    rw [List.mem_reverse] at hi hj
    exact he i (List.mem_range.mpr (ht i hi).2) (ht i hi).1 j (List.mem_range.mpr (hu j hj))
  have ha : (t.map (add u)).sum = P (mix hold 1 u) 1 t - (t.map Duo55.fee).sum := by
    simp only [Article169.BE09.part,List.sublistsLen_one,List.map_map,Function.comp_def,
      List.map_reverse,List.sum_reverse]
    clear h0 hd hm ht
    induction t with
    | nil => simp
    | cons i t ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold add
      ring
  have hz (i : ℕ) (hi : i < 3) : (u++t).count i = u.count i := by
    rw [List.count_append,List.count_eq_zero.mpr (fun h => hi.not_ge (ht i h).1),add_zero]
  have ho : 0 ∉ t := fun h => (by decide : ¬3 ≤ 0) (ht _ h).1
  have hh : Duo55.hits (u++t) = Duo55.hits u := by
    rw [Duo55.hits,Duo55.hits,List.filter_append,
      List.filter_eq_nil_iff.mpr (fun i h e => (ht i h).1.not_gt (of_decide_eq_true e)),List.append_nil]
  unfold ticket BE10.graded BE10.extra
  rw [hh,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide),List.map_append,List.sum_append,
    Article169.BP16.split2 hold, h0,ha]
  change (180000000 - _ - P (BE10.debitPair true) 2 (u++t)) + _ + _ + _ = _
  rw [Article169.BP16.split2 (BE10.debitPair true),hd,hm]
  simp only [List.mem_append,ho,or_false,Article169.BE09.part]
  ring

private theorem charge_tail (u t : List ℕ) (ht : ∀ i ∈ t, 3 ≤ i ∧ i < 16)
    (hc : (u.map X08.pr).sum + (t.map X08.pr).sum ≤ 1148) (hv : seed u)
    (hm : 3 ∈ t ∨ 4 ∈ t) :
    ticket u + (t.map (augmented u)).sum ≤ 0 := by
  obtain ⟨i,hi,hk⟩ : ∃ i ∈ t, i = 3 ∨ i = 4 := by
    rcases hm with h|h
    · exact ⟨3,h,Or.inl rfl⟩
    · exact ⟨4,h,Or.inr rfl⟩
  have he := (hv.2 i (List.mem_range.mpr (ht _ hi).2) (ht _ hi).1).2 hk
  have sub : ∀ j ∈ t.erase i, j ∈ t := fun _ hj => List.mem_of_mem_erase hj
  have h : ((t.erase i).map (augmented u)).sum ≤
      slope u * (((t.erase i).map (tokens u)).sum:ℤ) := by
    generalize t.erase i = r at sub ⊢
    induction r with
    | nil => simp
    | cons a l ih =>
      have hm := ht a (sub _ List.mem_cons_self)
      have hb := (hv.2 a (List.mem_range.mpr hm.2) hm.1).1
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
      exact add_le_add hb (ih (fun _ hp => sub _ (List.mem_cons_of_mem _ hp)))
  have ht' := List.perm_cons_erase hi
  rw [(ht'.map X08.pr).sum_eq,List.map_cons,List.sum_cons] at hc
  rw [(ht'.map (augmented u)).sum_eq,List.map_cons,List.sum_cons]
  have ha : (((t.erase i).map (tokens u)).sum:ℤ) ≤ (room u i:ℤ) := by
    apply Int.ofNat_le.mpr
    unfold room
    apply (Nat.le_div_iff_mul_le (by unfold unit; split <;> decide : 0 < unit u)).mpr
    exact (token_cost u (t.erase i)).trans (by omega)
  linarith only [he,h,mul_le_mul_of_nonneg_left ha hv.1]

private theorem charge_eq (u t : List ℕ) :
    (t.map (augmented u)).sum = (t.map (add u)).sum + (u.count 0:ℤ) *
      (32770000 * t.count 3 + 15840000 * t.count 4) := by
  induction t with
  | nil => simp
  | cons i t ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq]
    unfold augmented
    split_ifs <;> push_cast <;> ring

open Book52
private theorem incidence_price (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    (s.count 0:ℤ) * (32770000 * s.count 3 + 15840000 * s.count 4) ≤ max (-ticket s) 0 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have hc := BD16.low_cost hm hr
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hi : ∀ i ∈ V20.low N (N-p), i < 16 :=
    fun i h ↦ of_decide_eq_true (List.mem_filter.mp h).2
  dsimp only
  generalize V20.low N (N-p) = s at hc hs hi ⊢
  obtain ⟨u,t,rfl,hu',ht⟩ := Article169.BP16.decomp s hs

  have ht' (i : ℕ) (h : i ∈ t) := And.intro (ht i h) (hi i (List.mem_append_right u h))
  have hz : 0 ∉ t := fun h => (by decide : ¬3 ≤ 0) (ht _ h)
  have ha : 3 ∉ u := fun h => (by decide : ¬3 < 3) (hu' _ h)
  have hb : 4 ∉ u := fun h => (by decide : ¬4 < 3) (hu' _ h)
  simp only [List.count_append,List.count_eq_zero.mpr ha,List.count_eq_zero.mpr hb,
    List.count_eq_zero.mpr hz,zero_add,add_zero]
  by_cases hu0 : 0 < u.count 0
  · by_cases hm0 : 3 ∈ t ∨ 4 ∈ t
    · rw [List.map_append,List.sum_append] at hc
      have hcost : 154 ≤ (t.map X08.pr).sum := by
        rcases hm0 with h|h
        · rw [((List.perm_cons_erase h).map X08.pr).sum_eq,List.map_cons,List.sum_cons]
          exact (show 154 ≤ X08.pr 3 by decide).trans (Nat.le_add_right _ _)
        · rw [((List.perm_cons_erase h).map X08.pr).sum_eq,List.map_cons,List.sum_cons]
          exact (show 154 ≤ X08.pr 4 by decide).trans (Nat.le_add_right _ _)
      have hul : 100 * u.length ≤ (u.map X08.pr).sum := by
        have hs₁ : (u.map (fun _ => 100:ℕ → ℕ)).sum ≤ (u.map X08.pr).sum := by
          apply List.sum_le_sum
          intro i h
          exact (show ∀ j ∈ List.range 3, 100 ≤ X08.pr j by decide) i (List.mem_range.mpr (hu' i h))
        simpa [List.map_const',List.sum_replicate,mul_comm] using hs₁
      have hm : u ∈ X01.enum Article169.BP16.cut u.length 1 0 := by
        apply X01.mem_enum (hs.sublist (List.sublist_append_left u t)) rfl
        · exact fun i h ↦ ⟨Nat.zero_le _,(hu' i h).trans (by decide)⟩
        · rw [List.sum_eq_zero (by
            intro z h
            obtain ⟨i,hi',rfl⟩ := List.mem_map.mp h
            exact ite_eq_left (hu' i hi'))]
          decide
        · intro i j hij _
          unfold Article169.BP16.cut
          split_ifs <;> omega
      have ht₁ := charge_tail u t ht' (by omega) (tested u.length (by omega) u hm hu0 (by omega)) hm0
      rw [charge_eq] at ht₁
      rw [expand_ticket u t hu' ht']
      exact le_trans (by linarith only [ht₁]) (le_max_left _ _)
    push Not at hm0
    simp [List.count_eq_zero.mpr hm0.1,List.count_eq_zero.mpr hm0.2]
  simp [Nat.eq_zero_of_not_pos hu0]

open private Article169.A86N17.reserve_eq from A86N17
open private Article169.BQ12.incl from Route60.Q12
def signedPay (N p : ℕ) : ℝ := (ticket (V20.low N (N-p)):ℝ) / 10^7

theorem signed_rebate (hp : p ∈ V20.survivors N) : signedPay N p ≤ W N (N-p) := by
  have h := A86N17.point hp
  dsimp only [BP16.credit] at h
  rw [signedPay,W,ite_eq_left (mem_filter.mp hp).2,V20.units_low]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (show ticket (V20.low N (N-p)) ≤ units (V20.low N (N-p)) by
    unfold ticket
    omega)

theorem returned_all (hn : threshold ≤ N) : A86N17.rest N =
    ∑ p ∈ V20.survivors N, (W N (N-p) - signedPay N p) := by
  rw [A86N17.rest,sub_eq_iff_eq_add',Article169.A86N17.reserve_eq N]
  simp only [BQ16.diag,BQ16.cross,Base58.triples,Third58.refund,Fine66.tri,Fine66.cube,
    BQ14.sideTriples,BP16.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [Base60.b,Base60.h,Base60.a,countAt,BN01.card hn hp,
    BN01.band_card hp (by decide : 0 < 16),BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  rw [signedPay,W,ite_eq_left (mem_filter.mp hp).2,V20.units_low]
  unfold BP16.credit ticket A86N17.gain
  push_cast
  ring

def credit (N : ℕ) := ∑ p ∈ V20.survivors N, max (-signedPay N p) 0
def gross (N : ℕ) := ∑ p ∈ Angle.live N, max (signedPay N p) 0

theorem credit_pairs (_hn : threshold ≤ N) :
    3.277 * cross N 0 3 + 1.584 * cross N 0 4 ≤ credit N := by
  simp only [credit,cross,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := Int.cast_le (R:=ℝ) |>.mpr (incidence_price hp)
  push_cast at h
  simp only [countAt,BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 3 < 16),BN01.band_card hp (by decide : 4 < 16)]
  unfold signedPay
  rcases le_total 0 (-((ticket (V20.low N (N-p)):ℝ))) with hm|hm
  · rw [max_eq_left hm] at h
    exact le_trans (by linarith only [h]) (le_max_left _ _)
  rw [max_eq_right hm] at h
  exact le_trans (by linarith only [h]) (le_max_right _ _)

open private Article169.A81N17.rate Article169.A81N17.off from A81N17
open private Article169.A80N17.cellErr Article169.A80N17.expanded from A80N17
open private Article169.A77N06.grid Article169.A77N06.blocks Article169.A77N06.fibers from A77N06
open private Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17
local notation "ce" => Article169.A80N17.cellErr
private theorem one_cell (hn : threshold ≤ N) (he : Even N)
    {i : ℕ} (hi : (0,i) ∈ Article169.A77N06.grid) :
    ce N 0 i ≤ 0.000187690000000002 * H N := by
  have hs : ce N 0 i ≤ A80N17.wideErr N := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun t ht => mem_union_right _ (mem_biUnion.mpr ⟨(0,i),hi,ht⟩)
    exact fun _ _ _ => abs_nonneg _
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [hs,h1,h2,A85N04.error_budget hn he]

theorem credit_floor (hn : threshold ≤ N) (he : Even N) : 0.58277 * H N ≤ credit N := by
  have h3 : 0.1205 * Article169.Next75A17.base N - ce N 0 3 ≤ cross N 0 3 := by
    rw [show (0.1205:ℝ) = ((0.1205:ℚ):ℝ) by norm_num]
    exact Article169.A81N17.off (i:=0) (j:=3) hn he (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  have h4 : 0.1192 * Article169.Next75A17.base N - ce N 0 4 ≤ cross N 0 4 := by
    rw [show (0.1192:ℝ) = ((0.1192:ℚ):ℝ) by norm_num]
    exact Article169.A81N17.off (i:=0) (j:=4) hn he (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel)
  have hp := P13.hpos (above hn)
  linarith only [credit_pairs hn,h3,h4,one_cell (i:=3) hn he (by decide +kernel),
    one_cell (i:=4) hn he (by decide +kernel),Article169.Next75A17.base_id N,
    R71A08.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem other_signed (hn : threshold ≤ N) :
    A85N05.other N + Ledger77.refund N + credit N ≤ gross N + A86N17.rest N := by
  have hs : Angle.live N ⊆ V20.survivors N :=
    fun _ hp => Article169.BQ12.incl hn hp
  have h₁ : (∑ p ∈ Angle.live N, W N (N-p)) + (∑ p ∈ Angle.live N, max (-signedPay N p) 0)
      = gross N + ∑ p ∈ Angle.live N, (W N (N-p) - signedPay N p) := by
    rw [gross,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases le_total (signedPay N p) 0 with h|h
    · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h]; ring
    rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h]; ring
  have h₂ : (∑ p ∈ V20.survivors N \ Angle.live N, max (-signedPay N p) 0) ≤
      (∑ p ∈ pool N \ Angle.live N, max (-W N (N-p)) 0) +
        ∑ p ∈ V20.survivors N \ Angle.live N, (W N (N-p) - signedPay N p) := by
    have ht : V20.survivors N \ Angle.live N ⊆ pool N \ Angle.live N :=
      fun _ hp => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hp).1).1,(mem_sdiff.mp hp).2⟩
    refine le_trans ?_ (add_le_add (sum_le_sum_of_subset_of_nonneg ht
      (f := fun p => max (-W N (N-p)) 0) (fun _ _ _ => le_max_right _ _)) le_rfl)
    rw [← sum_add_distrib]
    refine sum_le_sum fun p hp => max_le ?_ ?_
    · linarith only [le_max_left (-W N (N-p)) 0]
    linarith only [signed_rebate (mem_sdiff.mp hp).1,le_max_right (-W N (N-p)) 0]
  rw [A85N05.other,credit,returned_all hn,← sum_sdiff hs,← sum_sdiff hs (f := fun p =>
    W N (N-p) - signedPay N p)]
  linarith only [h₁,h₂]

theorem other_bound (hn : threshold ≤ N) (he : Even N) :
    A85N05.other N + 0.58277 * H N + Ledger77.refund N ≤ gross N + A86N17.rest N := by
  linarith only [other_signed hn,credit_floor hn he]

theorem row_margin (hn : threshold ≤ N) (he : Even N) :
    16.043753344622625556 * H N + Ledger77.refund N <
      gross N + 18 * Close86.gap N := by
  have h := A86N17.count_lower hn he
  rw [A85N05.bill_eq hn] at h
  have hx : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  unfold A86N17.saved at h
  unfold Close86.gap
  linarith only [h,other_bound hn he,Product86.off_diagonal hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N),hx,hs,A79N17.singleCredit_nonneg N,
    A86N17.pairCredit_nonneg N,A78N06.tripleSlack_nonneg hn he,A78N17.plus_nonneg N,
    A86N17.splitSaving_nonneg hn he]

#print axioms credit_pairs
#print axioms credit_floor
#print axioms other_bound
#print axioms row_margin

end Signed

end Article169.C86N17
