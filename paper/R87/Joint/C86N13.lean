import Rank86
import B86N11
import B86N18

/-! Cancel the shift in the mixed weight *before* taking a sieve upper
bound. The same multiplicity occurs in the signed free-row account, up to
the exceptional set and tiny two-factor complements. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.C86N13
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (box d left right stage u hits actual selected paid missed)
open A85N11 (live adjusted returned)
open B86N11 (overlap spare due refund)
open private Article169.A81N07.facts Article169.A81N07.region
 Article169.A81N07.X Article169.A81N07.base_lower Article169.A81N07.rad
 Article169.A81N07.free_sub Article169.A81N07.moment Article169.A81N07.stage_eq from A81N07
open private Article169.Next75A19.strip from Next75A19
open private Article169.A78N02.scale from A78N02
open private Article169.A77N01.log_down from A77N01
open private Article169.BQ16.side_eq Article169.BQ16.diag_eq Article169.BQ16.cross_eq from Route60.Q16
open private Article169.B86N11.left_upper Article169.B86N11.factor Article169.B86N11.err
  Article169.B86N11.discrepancy Article169.B86N11.act Article169.B86N11.wt from B86N11
open private Article169.A86N11.errors from A86N11
open private Article169.A78N13.nn Article169.A78N13.pair_debits Article169.A78N13.debit
  Article169.A78N13.same Article169.A78N13.mixed Article169.A78N13.sieve from A78N13
variable {N p q : ℕ} {x : ℕ × ℕ}
local notation "rad" => Article169.A81N07.rad
local notation "facts" => Article169.A81N07.facts
local notation "region" => Article169.A81N07.region
local notation "X₀" => Article169.A81N07.X
local notation "act" => Article169.B86N11.act
local notation "err" => Article169.B86N11.err
attribute [local irreducible] Mertens52.eps

open private Article169.A86N11.split_interval from A86N11
local notation "slab" => Article169.Next75A19.strip

/-- A curvature rebate from nested intervals. -/
def curv (a b u : ℝ) := (u-a)*(b-u)
def moment₂ (N : ℕ) (a b : ℝ) :=
  ∑ p ∈ slab N a b, curv a b (size N p) * Z13.a p

private theorem moment_nn (hn : threshold ≤ N) (a b : ℝ) : 0 ≤ moment₂ N a b := by
  refine sum_nonneg fun p hp => ?_
  obtain ⟨pr,_,hl,hr⟩ := facts hn hp
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le))
    (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le)))

private theorem layer (hn : threshold ≤ N) {a b c e : ℝ}
    (ha : a ≤ c) (hc : c ≤ e) (hb : e ≤ b) (hs : c-a = b-e) :
    moment₂ N c e + (c-a)*(b-c)*(∑ p ∈ slab N c e, Z13.a p) ≤ moment₂ N a b := by
  have sub : slab N c e ⊆ slab N a b := by
    rw [(Article169.A86N11.split_interval hn ha (hc.trans hb)).1,
        (Article169.A86N11.split_interval hn hc hb).1]
    exact Subset.trans subset_union_left subset_union_right
  unfold moment₂
  rw [mul_sum,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (f:= fun p =>
    curv a b (size N p) * Z13.a p) ?_)
  · refine le_of_eq (sum_congr rfl fun p _ => ?_)
    unfold curv
    rw [show e = b - (c-a) by linarith only [hs]]
    ring
  intro p hp _
  obtain ⟨pr,_,hl,hr⟩ := facts hn hp
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le))
    (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le)))

private theorem mass_lower (hn : threshold ≤ N) {c e B : ℝ}
    (hc : 0.01 ≤ c) (hce : c ≤ e) (he : e ≤ B) (hB : B ≤ 1) :
    e-c-1/10^10 ≤ B * (∑ p ∈ slab N c e, Z13.a p) := by
  have hc0 : 0 < c := by linarith
  have he0 := hc0.trans_le hce
  have hh := Real.log_le_sub_one_of_pos (show 0 < c/e by positivity)
  rw [← inv_div e c,Real.log_inv,inv_div] at hh
  have ht : 1 - log (e/c) ≤ c/e := by linarith only [hh]
  have hm : log (e/c) - 1/10^10 ≤ ∑ p ∈ slab N c e, Z13.a p := by
    apply le_trans _ (BD11.interval_lower hn hc hce (he.trans hB))
    linarith
  have hw : 0 ≤ ∑ p ∈ slab N c e, Z13.a p := by
    refine sum_nonneg fun p hp => ?_
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (facts hn hp).1.one_le))
  linarith only [(le_div_iff₀ he0).mp ht,mul_le_mul_of_nonneg_left hm he0.le,
    mul_le_mul_of_nonneg_right he hw,he,hB]

theorem curvature (hn : threshold ≤ N) {x h B : ℝ} (hh : 0 ≤ h) (hB : B ≤ 1)
    (n : ℕ) (ha : 0.01 ≤ x-n*h) (hb : x+n*h ≤ B) :
    (4*(n:ℝ)^3-3*(n:ℝ)^2-n)/3*h^3 - ((n:ℝ)*h)^2/10^10 ≤
      B * moment₂ N (x-n*h) (x+n*h) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,sub_zero] at *
    norm_num
    exact mul_nonneg (by linarith) (moment_nn hn _ _)
  | succ n ih =>
    push_cast at ha hb ⊢
    have h0 : 0 ≤ (n:ℝ)*h := by positivity
    have hl : 0.01 ≤ x-n*h := by linarith
    have hu : x+n*h ≤ B := by linarith
    have hc : x-n*h ≤ x+n*h := by linarith
    have h1 := layer hn (a:=x-((n:ℝ)+1)*h) (b:=x+((n:ℝ)+1)*h) (c:=x-n*h) (e:=x+n*h)
      (by linarith) hc (by linarith) (by ring)
    have h2 := mass_lower hn hl hc hu hB
    have h3 : 0 ≤ ((x-n*h)-(x-((n:ℝ)+1)*h))*((x+((n:ℝ)+1)*h)-(x-n*h)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith only [ih hl hu,mul_le_mul_of_nonneg_left h1 (show 0 ≤ B by linarith),
      mul_le_mul_of_nonneg_left h2 h3]

#print axioms curvature

/-- The bilinear interpolant at the four endpoints is rounded upwards.
The vertical and horizontal differences both have nonpositive curvature. -/
private def plane (r s : ℝ) := (9.38683443*s - 1.150556554)*r + (0.767094981*s - 0.089077026)
private def residue (r s : ℝ) :=
  plane r s * (0.499899-r-s) - (s-0.1165)*(3.56214521*0.105)

private theorem vertical {r s : ℝ} (hr : 0.105 ≤ r) (hs : 0.1345 ≤ s) (hu : s ≤ 0.16675)
    (hl : 0 ≤ residue r 0.1345) (hh : 0 ≤ residue r 0.16675) :
    1.75 * curv 0.1345 0.16675 s ≤ residue r s := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
  unfold residue plane curv at *
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hl,mul_nonneg (sub_nonneg.mpr hs) hh,
    mul_nonneg (show 0 ≤ 9.38683443*r+0.767094981-1.75 by linarith only [hr]) h]

private theorem kernel {r s : ℝ} (hr : 0.105 ≤ r) (ht : r ≤ 0.1345)
    (hs : 0.1345 ≤ s) (hu : s ≤ 0.16675) :
    (s-0.1165)*((3.56214521*0.105)/(0.499899-(r+s))) ≤
      plane r s - (0.42 * curv 0.105 0.1345 r + 6.72 * curv 0.1345 0.16675 s) := by
  rw [← mul_div_assoc,div_le_iff₀ (by linarith only [hu,ht] : 0 < 0.499899-(r+s))]
  have hl := vertical (r:=0.105) (by norm_num) hs hu
    (by norm_num [residue,plane]) (by norm_num [residue,plane])
  have hh := vertical (r:=0.1345) (by norm_num) hs hu
    (by norm_num [residue,plane]) (by norm_num [residue,plane])
  have h := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ht)
  have g := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
  have gx := mul_nonneg (show 0 ≤ 9.38683443*s-1.150556554-0.42*(0.499899-(r+s))
    by linarith only [hr,hs]) h
  have gy := mul_nonneg (show 0 ≤ 1.75-6.72*(0.499899-(r+s)) by linarith only [hr,hs]) g
  unfold residue plane curv at *
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht),mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hr),
    gx,gy]

private def wt (N : ℕ) (x : ℕ × ℕ) := size N x.2 - 0.1165
private def flat (N : ℕ) (x : ℕ × ℕ) :=
  plane (size N x.1) (size N x.2) * (Z13.a x.1 * Z13.a x.2)
private def main (N : ℕ) (x : ℕ × ℕ) :=
  (plane (size N x.1) (size N x.2) -
    (0.42 * curv 0.105 0.1345 (size N x.1) + 6.72 * curv 0.1345 0.16675 (size N x.2))) *
    (Z13.a x.1 * Z13.a x.2)

private theorem point (hn : threshold ≤ N) (he : Even N) (hx : x ∈ A81N07.box N) :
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

private theorem flat_bound (hn : threshold ≤ N) : (∑ x ∈ A81N07.box N, flat N x) ≤ 0.003020258 := by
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
  have e : (∑ x ∈ A81N07.box N, flat N x) =
      (9.38683443*my - 1.150556554*sy)*mx + (0.767094981*my-0.089077026*sy)*sx := by
    rw [A81N07.box,sum_product,mul_comm _ mx,mul_comm _ sx]
    dsimp only [mx,my,sx,sy]
    simp only [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold flat plane
    ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_right (show 9.38683443*my - 1.150556554*sy ≤ 0.055434582 by
    linarith only [hy,hl]) hm
  have h2 := mul_le_mul_of_nonneg_right (show 0.767094981*my-0.089077026*sy ≤ 0.005593356 by
    linarith only [hy,hl]) hs
  have hu : sx ≤ 0.247604 := Article169.B86N11.left_upper hn
  linarith only [h1,h2,hu,hx]

private theorem surface (hn : threshold ≤ N) : (∑ x ∈ A81N07.box N, main N x) ≤ 0.002961613 := by
  have hx : 0.00003181 ≤ moment₂ N 0.105 0.1345 := by
    have h := curvature hn (x:=0.11975) (h:=0.00000001475) (B:=0.1345)
      (by norm_num) (by norm_num) 1000000 (by norm_num) (by norm_num)
    rw [show (0.11975:ℝ)-(↑(1000000:ℕ):ℝ)*0.00000001475 = 0.105 by norm_num,
        show (0.11975:ℝ)+(↑(1000000:ℕ):ℝ)*0.00000001475 = 0.1345 by norm_num] at h
    norm_num at h ⊢
    linarith only [h]
  have hy : 0.00003352 ≤ moment₂ N 0.1345 0.16675 := by
    have h := curvature hn (x:=0.150625) (h:=0.000000016125) (B:=0.16675)
      (by norm_num) (by norm_num) 1000000 (by norm_num) (by norm_num)
    rw [show (0.150625:ℝ)-(↑(1000000:ℕ):ℝ)*0.000000016125 = 0.1345 by norm_num,
        show (0.150625:ℝ)+(↑(1000000:ℕ):ℝ)*0.000000016125 = 0.16675 by norm_num] at h
    norm_num at h ⊢
    linarith only [h]
  have hl : 0.2476038 ≤ ∑ p ∈ left N, Z13.a p := by
    have h : 0.2476038488 ≤ log (0.1345/0.105) := by
      apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
    exact le_trans (by linarith only [h]) (BD11.interval_lower hn
      (by norm_num : (0.01:ℝ) ≤ 0.105) (by norm_num : (0.105:ℝ) ≤ 0.1345) (by norm_num))
  have hr : 0.21493148 ≤ ∑ q ∈ right N, Z13.a q := by
    have h : 0.2149314857 ≤ log (0.16675/0.1345) := by
      apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
    exact le_trans (by linarith only [h]) (BD11.interval_lower hn
      (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.16675) (by norm_num))
  have eq : (∑ x ∈ A81N07.box N, flat N x) - (∑ x ∈ A81N07.box N, main N x) =
      0.42 * (moment₂ N 0.105 0.1345 * (∑ q ∈ right N, Z13.a q)) +
      6.72 * ((∑ p ∈ left N, Z13.a p) * moment₂ N 0.1345 0.16675) := by
    rw [← sum_sub_distrib,A81N07.box,sum_product]
    unfold moment₂ left right
    simp only [sum_mul]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    unfold main flat
    ring
  linarith only [eq,flat_bound hn,mul_le_mul hx hr (by norm_num) (moment_nn hn _ _),
    mul_le_mul hl hy (by norm_num) (le_trans (by norm_num) hl)]

theorem mixed_price (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ A81N07.box N, wt N x * act N x) ≤ 0.031682299 * H N := by
  have ht := sum_le_sum fun x hx => point hn he (x:=x) hx
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hm := mul_le_mul_of_nonneg_left (surface hn) hX
  unfold Article169.A81N07.X at ht hm
  linarith only [ht,hm,Article169.A78N02.scale hn he,
    Article169.B86N11.discrepancy hn he,P13.hpos (above hn)]


#print axioms mixed_price

theorem actual_le (hn : threshold ≤ N) :
    actual N ≤ (∑ p ∈ Unified77.free N, hits N p) + 250 * (H N / 10^150) := by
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
  linarith only [h,hb,ht,hsum,BN09.exceptional_card hn,P13.hpos (above hn)]

theorem shift (hn : threshold ≤ N) :
    overlap N + spare N =
      (∑ x ∈ A81N07.box N, wt N x * act N x) + 0.03875 * actual N := by
  have h (x : ℕ × ℕ) : act N x =
      ∑ p ∈ stage N, if d x ∣ N-p then (1:ℝ) else 0 := by
    rw [Article169.B86N11.act,← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring

  rw [A81N07.transpose hn,mul_sum,← sum_add_distrib]
  have heq : (∑ x ∈ A81N07.box N, (wt N x * act N x + 0.03875 * act N x)) =
      ∑ x ∈ A81N07.box N, Article169.B86N11.wt N x * act N x := by
    refine sum_congr rfl fun x _ => ?_
    unfold wt Article169.B86N11.wt
    ring
  refine Eq.trans ?_ heq.symm
  simp only [h,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  unfold spare B86N11.receipt
  ring

theorem cancelled (hn : threshold ≤ N) (he : Even N) :
    overlap N + spare N ≤ 0.031682300 * H N +
      0.03875 * ∑ p ∈ Unified77.free N, hits N p := by
  linarith only [shift hn,actual_le hn,mixed_price hn he,P13.hpos (above hn)]

#print axioms cancelled

theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, A85N11.pair N p) ≤ 0.040323898207 * H N := by
  have hd (i : ℕ) (hi : i < 3) : BQ16.diag N i ≤
      (∑ t ∈ Article169.A78N13.same N i, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.same N i) := by
    rw [Article169.BQ16.diag_eq N hi]
    exact Article169.A78N13.sieve hn he _
  have h2 : cross N 1 2 ≤ (∑ t ∈ Article169.A78N13.mixed N, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.mixed N) := by
    rw [Article169.BQ16.cross_eq (by decide : 1 < 3) (by decide : 2 < 3) (by decide)]
    exact Article169.A78N13.sieve hn he _
  have h1 := hd 1 (by decide)
  have h3 := hd 2 (by decide)
  obtain ⟨u,v,w⟩ := A81N13.values hn he
  simp only [A85N11.pair,sum_add_distrib,← mul_sum]
  simp only [BQ16.diag,cross] at h1 h2 h3
  linarith only [h1,h2,h3,u,v,w,P13.hpos (above hn),(Article169.A86N11.errors hn he).1,
    Article169.A78N13.pair_debits N,Article169.A78N13.nn N (Article169.A78N13.same N 1),
    Article169.A78N13.nn N (Article169.A78N13.mixed N)]

theorem pair_count (hn : threshold ≤ N) (he : Even N) :
    A86N11.countPairs N ≤ 0.470854420423 * H N := by
  have hd (i : ℕ) (hi : i < 3) : BQ16.diag N i ≤
      (∑ t ∈ Article169.A78N13.same N i, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.same N i) := by
    rw [Article169.BQ16.diag_eq N hi]
    exact Article169.A78N13.sieve hn he _
  have h2 : cross N 1 2 ≤ (∑ t ∈ Article169.A78N13.mixed N, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.mixed N) := by
    rw [Article169.BQ16.cross_eq (by decide : 1 < 3) (by decide : 2 < 3) (by decide)]
    exact Article169.A78N13.sieve hn he _
  have h1 := hd 1 (by decide)
  have h3 := hd 2 (by decide)
  obtain ⟨u,v,w⟩ := A81N13.values hn he
  unfold A86N11.countPairs
  linarith only [h1,h2,h3,u,v,w,P13.hpos (above hn),(Article169.A86N11.errors hn he).1,
    Article169.A78N13.pair_debits N]

theorem double_cap (hn : threshold ≤ N) (he : Even N) :
    B86N11.paired N + A86N11.unused N 0.0221 ≤ 0.010405882692 * H N := by
  have heq : (∑ p ∈ A86N11.doubles N, max (0.0221 - adjusted N p) 0) =
      ((A86N11.doubles N).card:ℝ) * 0.0221 - B86N11.paired N := by
    rw [B86N11.paired,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    refine sum_congr rfl fun p hp => max_eq_left (sub_nonneg.mpr ?_)
    obtain ⟨hl,hb⟩ := mem_filter.mp hp
    obtain ⟨hf,ha⟩ := mem_filter.mp hl
    rcases (A85N11.active hn hf ha).2 with h|h|h
    · omega
    · omega
    exact h.2.2
  rw [A86N11.unused,heq]
  linarith only [pair_count hn he,P13.hpos (above hn)]

theorem high (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N - 0.356 * A78N17.plus00 N + refund N ≤
      B86N11.due N + 0.082412080899 * H N := by
  unfold refund
  linarith only [A85N11.account hn,B86N11.partition hn,double_cap hn he,
    cancelled hn he,pair_price hn he]

/-- Keep all positive terms of the single-anchor estimate available. -/
def reserve (N : ℕ) : ℝ :=
  A85N18.relief N + 1.39099 * A86N18.unused N 0.001248 + A86N18.spare N + A86N18.refund N

theorem reserve_nn (hn : threshold ≤ N) : 0 ≤ reserve N := by
  unfold reserve
  linarith only [A85N18.relief_nn N,A86N18.unused_nn N 0.001248,
    A86N18.spare_nn N,B86N18.refund_nn hn]

theorem margin_full (hn : threshold ≤ N) (he : Even N) :
    0.043638696795 * H N + 0.178 * (Rank86.kept N + reserve N) + refund N +
      1.101644592248 * (H N / log N) <
    B86N11.due N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := Rank86.margin hn he
  unfold A79N08.higher at h
  have hp := P13.hpos (above hn)
  unfold reserve
  linarith only [h,high hn he,A86N18.residual_absolute hn he,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms margin_full

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.043638696795 * H N + 0.178 * Rank86.kept N + refund N +
      1.101644592248 * (H N / log N) <
    B86N11.due N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := Rank86.margin hn he
  unfold A79N08.higher at h
  have hp := P13.hpos (above hn)
  linarith only [h,high hn he,B86N18.residual_bound hn he,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms high
#print axioms margin

theorem close (hn : threshold ≤ N) (he : Even N)
    (hd : B86N11.due N - refund N ≤ 0.043638696795 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [margin hn he,hd,Rank86.kept_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

#print axioms close

end Article169.C86N13
