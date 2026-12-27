import Close88
import A88N02

/-! A rectangular lower sieve for a side and a late prime. We keep
the unmarked single-side rows separate from the negative part. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.B89N02
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (stage u right)
open C86N02 (row latePay outside)
open private Article169.A81N07.facts Article169.A81N07.X Article169.A81N07.base_lower
 Article169.A81N07.rad Article169.A81N07.free_sub Article169.A81N07.moment Article169.A81N07.stage_eq
 Article169.A81N07.side_cnt Article169.A81N07.mid_cnt Article169.A81N07.cnt from A81N07
open private Article169.A85N11.Shift.corrected Article169.A85N11.Shift.one_strip
 Article169.A85N11.Shift.injective_sum from A85N11
open private Article169.A78N02.scale from A78N02
open private Article169.BQ05.collect from Route60.Q05
open private Article169.A86N11.split_interval from A86N11
open private Article169.Next75A19.strip from Next75A19
open private Article169.C86N03.secant Article169.C86N03.V Article169.C86N03.diff from C86N03
open private Article169.A77N01.log_down from A77N01
open private Article169.BQ16.side_eq from Route60.Q16
variable {N p q : ℕ} {t : Finset ℕ}
local notation "rad" => Article169.A81N07.rad
local notation "X₀" => Article169.A81N07.X
attribute [local irreducible] Mertens52.eps

open private Article169.A88N02.discrepancy Article169.A88N02.err
  Article169.A88N02.main Article169.A88N02.log_level Article169.A88N02.seen
  Article169.A88N02.obs from A88N02
open A81N07 (d selected missed)
local notation "facts" => Article169.A81N07.facts
local notation "strip" => Article169.Next75A19.strip
local notation "err" => Article169.A88N02.err
local notation "main" => Article169.A88N02.main
variable {x : ℕ × ℕ}

def short (N : ℕ) := strip N 0.105 0.117
def late (N : ℕ) := strip N 0.16675 0.17875
def box (N : ℕ) := short N ×ˢ late N
def sideHits (N p : ℕ) := (short N).filter fun q => q ∣ N-p
def lateHits (N p : ℕ) := (late N).filter fun q => q ∣ N-p
def weight (N p : ℕ) : ℝ := (sideHits N p).card * ((lateHits N p).card:ℝ)
def actual (N : ℕ) := ∑ p ∈ stage N, weight N p

private theorem inj (hn : threshold ≤ N) : Set.InjOn d ↑(box N) := by
  intro x hx y hy eq
  obtain ⟨hr,hs⟩ := mem_product.mp (show x ∈ box N from hx)
  obtain ⟨hr',hs'⟩ := mem_product.mp (show y ∈ box N from hy)
  obtain ⟨pr,_,_,ur⟩ := facts hn hr
  obtain ⟨pr',_,_,_⟩ := facts hn hr'
  obtain ⟨ps',_,ls',_⟩ := facts hn hs'
  change x.1*x.2 = y.1*y.2 at eq
  have hne : x.1 ≠ y.2 := fun h => by rw [h] at ur; linarith only [ur,ls']
  have hd : x.1 ∣ y.1 := ((Nat.coprime_primes pr ps').mpr hne).dvd_of_dvd_mul_right
    (show x.1 ∣ y.1*y.2 by rw [← eq]; exact dvd_mul_right _ _)
  have he := ((Nat.dvd_prime pr').mp hd).resolve_left pr.ne_one
  rw [← he] at eq
  exact Prod.ext he (Nat.mul_left_cancel pr.pos eq)

private theorem region (hn : threshold ≤ N) (hx : x ∈ box N) :
    0 < d x ∧ (d x).Coprime N ∧ Ideal53.separated N (d x) 0.105 ∧
    size N (d x) = size N x.1 + size N x.2 ∧
    0.27175 ≤ size N (d x) ∧ size N (d x) ≤ 0.297 := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨pr,cr,lr,ur⟩ := facts hn hr
  obtain ⟨ps,cs,ls,us⟩ := facts hn hs
  have he : size N (d x) = size N x.1 + size N x.2 := by
    rw [size,d,Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast ps.ne_zero),add_div]
    rfl
  exact ⟨Nat.mul_pos pr.pos ps.pos,cr.mul_left cs,fun t ht =>
    (V04.coprime_small pr lr t ht).mul_left
      (V04.coprime_small ps (show 0.105 ≤ size N x.2 by linarith only [ls]) t ht),
    he,by linarith only [he,lr,ls],by linarith only [he,ur,us]⟩

private theorem one_strip (hn : threshold ≤ N) {a b : ℝ} (ha : 0.105 ≤ a) (hb : b ≤ 0.17875)
    (hab : a ≤ b) : (∑ q ∈ strip N a b, Z13.a q) ≤ 1 := by
  have hl := Article169.A81N07.moment hn (by linarith : 0.01 ≤ a) hab
  have h : 0.105 * (∑ q ∈ strip N a b, Z13.a q) ≤ b-a + 1/10^12 := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun q hq => ?_) hl
    obtain ⟨pr,_,hr,_⟩ := facts hn hq
    rw [Z13.a,mul_one_div]
    exact div_le_div_of_nonneg_right (ha.trans hr) (sub_nonneg.mpr
      (by exact_mod_cast pr.one_lt.le))
  linarith only [ha,hb,h]


private theorem rectangle_cost (hn : threshold ≤ N) :
    (∑ m ∈ (box N).image d, (1:ℝ)/m.totient) ≤ 1 := by
  rw [sum_image (inj hn)]
  have h : (∑ x ∈ box N, (1:ℝ)/(d x).totient) =
      (∑ r ∈ short N, Z13.a r) * (∑ q ∈ late N, Z13.a q) := by
    rw [show (∑ r ∈ short N, Z13.a r) * (∑ q ∈ late N, Z13.a q) =
         ∑ x ∈ box N, Z13.a x.1 * Z13.a x.2 by simp only [box,sum_product,← mul_sum,← sum_mul]]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    obtain ⟨pr,_,_,hr⟩ := facts hn h₁
    obtain ⟨pq,_,hq,_⟩ := facts hn h₂
    have hne : x.1 ≠ x.2 := fun h => by rw [h] at hr; linarith only [hr,hq]
    have ht : 1/((d x).totient:ℝ) = Z13.a x.1 * Z13.a x.2 := by
      rw [show d x = modulus {x.1,x.2} by rw [modulus,prod_pair hne]; rfl]
      have hh : ∀ q ∈ ({x.1,x.2} : Finset ℕ), q.Prime := by simp [pr,pq]
      rw [← Z13.rho_eq hh,Y05.rho,prod_pair hne]
    exact ht
  rw [h]
  have hn0 : 0 ≤ ∑ q ∈ late N, Z13.a q := by
    refine sum_nonneg fun q hq => ?_
    have hp := (facts hn hq).1
    exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le))
  exact (mul_le_of_le_one_left hn0
    (one_strip hn (le_refl (0.105:ℝ)) (by norm_num : (0.117:ℝ) ≤ 0.17875) (by norm_num))).trans
    (one_strip hn (by norm_num : (0.105:ℝ) ≤ 0.16675) (le_refl (0.17875:ℝ)) (by norm_num))

private theorem errors (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, err false N (d x)) ≤ 0.000187 * H N := by
  rw [← sum_image (inj hn)]
  refine Article169.A88N02.discrepancy hn he false _ ?_ ?_ (rectangle_cost hn)
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨h1,h2,h3,_⟩ := region hn hx
    exact ⟨h1,h2,h3⟩
  intro m hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  exact (region hn hx).2.2.2.2.2

private theorem kernel (hn : threshold ≤ N) {m : ℕ}
    (hl : 0.27175 ≤ size N m) (hu : size N m ≤ 0.297) :
    4.06726894 - 14.03 * size N m ≤ Kernel53.factor false N 0.105 (rad N m) := by
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,Article169.A88N02.log_level hn hu]
  by_cases hx : size N m ≤ 0.289899
  · have hc := Article169.C86N03.secant (l:=Article169.C86N03.V 0.289899)
      (r:=Article169.C86N03.V 0.269) (v:=Article169.C86N03.V (size N m))
      (k:=4.06726894) (m:=14.03)
      (by norm_num [Article169.C86N03.V]) (by norm_num [Article169.C86N03.V])
      (by norm_num [Article169.C86N03.V])
      (by unfold Article169.C86N03.V; linarith only [hx])
      (by unfold Article169.C86N03.V; linarith only [hl])
      (by norm_num) (by norm_num) (by norm_num [Article169.C86N03.V,Article169.C86N03.diff])
      (by norm_num [Article169.C86N03.V,Article169.C86N03.diff])
    rw [show 0.499899-0.105*Article169.C86N03.V (size N m) =
      size N m by unfold Article169.C86N03.V; ring] at hc
    rw [show (0.499899-size N m)/0.105 = Article169.C86N03.V (size N m) by
      unfold Article169.C86N03.V; ring]
    linarith only [hc,Positive54.eps_small]
  push Not at hx
  rw [buchstabf_le_two _ (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.105)]; linarith only [hx])]
  linarith only [hx,Positive54.eps_small]


private theorem row_price (hn : threshold ≤ N) (he : Even N) (hx : x ∈ box N) :
    X₀ N * (14.03 * (0.289898 - size N x.1 - size N x.2) *
      (Z13.a x.1 * Z13.a x.2)) ≤ main false N (d x) := by
  obtain ⟨_,_,_,hs,hl,hu⟩ := region hn hx
  have hf : 14.03 * (0.289898-size N x.1-size N x.2) ≤
      Kernel53.factor false N 0.105 (rad N (d x)) := by
    linarith only [kernel hn hl hu,hs]
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  obtain ⟨pr,_,_,hr⟩ := facts hn h₁
  obtain ⟨pq,_,hq,_⟩ := facts hn h₂
  have hne : x.1 ≠ x.2 := fun h => by rw [h] at hr; linarith only [hr,hq]
  have ht : 1/((d x).totient:ℝ) = Z13.a x.1 * Z13.a x.2 := by
    rw [show d x = modulus {x.1,x.2} by rw [modulus,prod_pair hne]; rfl]
    have hh : ∀ q ∈ ({x.1,x.2} : Finset ℕ), q.Prime := by simp [pr,pq]
    rw [← Z13.rho_eq hh,Y05.rho,prod_pair hne]
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  rw [← ht]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity :
    (0:ℝ) ≤ 1/((d x).totient:ℝ))) hX).trans_eq ?_
  unfold Article169.A81N07.X Article169.A88N02.main Ideal53.price
  ring

private def mass (s : Finset ℕ) := ∑ q ∈ s, Z13.a q
private def mlog (N : ℕ) (s : Finset ℕ) := ∑ q ∈ s, size N q * Z13.a q

private theorem rectangle (hn : threshold ≤ N) :
    0.000047569 ≤ 0.289898 * (mass (short N)*mass (late N)) -
      mlog N (short N)*mass (late N) - mass (short N)*mlog N (late N) := by
  have h1 : 0.108213584 ≤ mass (short N) := by
    have h : 0.1082135846 ≤ log (0.117/0.105) := by
      apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
    exact le_trans (by linarith only [h]) (BD11.interval_lower hn
      (by norm_num : (0.01:ℝ) ≤ 0.105) (by norm_num : (0.105:ℝ) ≤ 0.117) (by norm_num))
  have h2 : 0.069492496 ≤ mass (late N) := by
    have h : 0.0694924967 ≤ log (0.17875/0.16675) := by
      apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
    exact le_trans (by linarith only [h]) (BD11.interval_lower hn
      (by norm_num : (0.01:ℝ) ≤ 0.16675) (by norm_num : (0.16675:ℝ) ≤ 0.17875) (by norm_num))
  have hx : mlog N (short N) ≤ 0.117-0.105 + 1/10^12 := by
    simpa only [mlog,short,size,Z13.a,mul_one_div] using
      Article169.A81N07.moment hn (by norm_num : (0.01:ℝ) ≤ 0.105) (by norm_num : (0.105:ℝ) ≤ 0.117)
  have hy : mlog N (late N) ≤ 0.17875-0.16675 + 1/10^12 := by
    simpa only [mlog,late,size,Z13.a,mul_one_div] using
      Article169.A81N07.moment hn (by norm_num : (0.01:ℝ) ≤ 0.16675) (by norm_num : (0.16675:ℝ) ≤ 0.17875)
  linarith only [h1,h2,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    mul_le_mul_of_nonneg_right hx ((by norm_num : (0:ℝ) ≤ 0.069492496).trans h2),
    mul_le_mul_of_nonneg_left hy ((by norm_num : (0:ℝ) ≤ 0.108213584).trans h1)]

theorem transpose (hn : threshold ≤ N) :
    actual N = ∑ x ∈ box N, Article169.A88N02.obs N (d x) := by
  simp only [Article169.A88N02.seen]
  rw [sum_comm,actual]
  refine sum_congr rfl fun p hp => ?_
  have eq : ((box N).filter fun x => d x ∣ N-p) =
      ((short N).filter fun q => q ∣ N-p) ×ˢ ((late N).filter fun q => q ∣ N-p) := by
    refine Finset.ext fun x => ?_
    constructor
    · intro hx
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hr,dvd_trans (dvd_mul_right _ _) hm⟩,
        mem_filter.mpr ⟨hq,dvd_trans (dvd_mul_left _ _) hm⟩⟩
    intro hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨hr,hd⟩ := mem_filter.mp ha
    obtain ⟨hq,he⟩ := mem_filter.mp hb
    have hne : x.1 ≠ x.2 := by
      intro h
      have hr' := (facts hn hr).2.2.2
      rw [h] at hr'
      linarith only [hr',(facts hn hq).2.2.1]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,
      ((Nat.coprime_primes (facts hn hr).1 (facts hn hq).1).mpr hne).mul_dvd_of_dvd_of_dvd hd he⟩

  rw [sum_boole,eq,card_product,Nat.cast_mul]
  rfl

theorem stage_lower (hn : threshold ≤ N) (he : Even N) :
    0.0069503 * H N ≤ actual N := by
  have ht : (∑ x ∈ box N, main false N (d x)) ≤ actual N + 0.000187 * H N := by
    rw [transpose hn]
    refine le_trans ?_ (add_le_add le_rfl (errors hn he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have hh := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (d x) (rad N (d x))).1
    rw [Article169.A88N02.err,abs_sub_comm]
    exact (sub_le_iff_le_add'.mp (le_abs_self _)).trans (add_le_add hh le_rfl)
  suffices 0.0071373 * H N ≤ ∑ x ∈ box N, main false N (d x) by linarith only [this,ht]
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hh : 0.0071373 * H N ≤ X₀ N * (14.03 * (0.289898 * (mass (short N)*mass (late N)) -
      mlog N (short N)*mass (late N) - mass (short N)*mlog N (late N))) := by
    linarith only [Article169.A81N07.base_lower hn he,P13.hpos (above hn),mul_le_mul_of_nonneg_left (rectangle hn) hX]
  refine hh.trans ?_
  have sep (f g : ℕ → ℝ) :
      (∑ r ∈ short N, f r) * (∑ q ∈ late N, g q) =
      ∑ x ∈ box N, f x.1 * g x.2 := by
    simp only [box,sum_product,← mul_sum,← sum_mul]
  simp only [mass,mlog,sep]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun x hx => le_trans ?_ (row_price hn he hx)
  exact le_of_eq (by ring)

#print axioms stage_lower

/-- Multiplicity control before discarding nonsquarefree rows. -/
private theorem capacity (hn : threshold ≤ N) (hp : p ∈ stage N)
    {a b c e : ℝ} (h : b ≤ c) :
    a * (Article169.A81N07.cnt N p a b:ℝ) +
      c * (Article169.A81N07.cnt N p c e:ℝ) < 1 := by
  let S := (strip N a b).filter fun q => q ∣ N-p
  let T := (strip N c e).filter fun q => q ∣ N-p
  have hs : Disjoint S T := by
    refine disjoint_left.mpr fun q hq hq' => ?_
    exact (facts hn (mem_filter.mp hq).1).2.2.2.not_ge
      (h.trans (facts hn (mem_filter.mp hq').1).2.2.1)
  have hall : ∀ q ∈ S ∪ T, Nat.Prime q ∧ q ∣ N-p := by
    intro q hq
    rcases mem_union.mp hq with hq|hq <;>
      exact ⟨(facts hn (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  have hd : (∏ q ∈ S ∪ T, q) ∣ N-p :=
    (Q10.forall_dvd_iff_prod_dvd _ _ fun q hq => (hall q hq).1).mp fun q hq => (hall q hq).2
  have hm := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have pr := (mem_filter.mp hm.1).2
  have hlt := mem_range.mp (mem_filter.mp hm.1).1
  have hl := Nat.sub_lt (pr.pos.trans hlt) pr.pos
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hsum : ∑ q ∈ S ∪ T, size N q < 1 := by
    unfold size
    rw [← sum_div,← Real.log_prod (fun q hq =>
      (Nat.cast_pos (α:=ℝ) |>.mpr (hall q hq).1.pos).ne'),← Nat.cast_prod,div_lt_one hL]
    exact Real.log_lt_log (Nat.cast_pos.mpr (Finset.prod_pos (fun q hq => (hall q hq).1.pos)))
      (Nat.cast_lt.mpr ((Nat.le_of_dvd (zero_lt_one.trans hm.2.1) hd).trans_lt hl))
  rw [sum_union hs] at hsum
  refine lt_of_le_of_lt (add_le_add ?_ ?_) hsum
  · change a * (S.card:ℝ) ≤ _
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => (facts hn (mem_filter.mp hq).1).2.2.1
  · change c * (T.card:ℝ) ≤ _
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => (facts hn (mem_filter.mp hq).1).2.2.1

theorem short_budget (hn : threshold ≤ N) (hp : p ∈ stage N) :
    0.105 * ((sideHits N p).card:ℝ) + 0.16675 * ((lateHits N p).card:ℝ) < 1 :=
  capacity hn hp (a:=0.105) (e:=0.17875) (by norm_num : (0.117:ℝ) ≤ 0.16675)

theorem side_budget (hn : threshold ≤ N) (hp : p ∈ stage N) :
    0.105 * (Base60.b N p:ℝ) + 0.1345 * (u N p:ℝ) < 1 := by
  rw [← Article169.A81N07.side_cnt hn (mem_filter.mp hp).1,← Article169.A81N07.mid_cnt hn p]
  exact capacity hn hp le_rfl

private theorem capWeight (hn : threshold ≤ N) (hp : p ∈ stage N) :
    weight N p ≤ 45 := by
  have h := short_budget hn hp
  have h1 : ((sideHits N p).card:ℝ) < 10 := by
    linarith only [h,Nat.cast_nonneg (α:=ℝ) (lateHits N p).card]
  have h2 : ((lateHits N p).card:ℝ) < 6 := by
    linarith only [h,Nat.cast_nonneg (α:=ℝ) (sideHits N p).card]
  have h₁ : (sideHits N p).card < 10 := by exact_mod_cast h1
  have h₂ : (lateHits N p).card < 6 := by exact_mod_cast h2
  unfold weight
  exact_mod_cast (show (sideHits N p).card * (lateHits N p).card ≤ 45 from
    Nat.mul_le_mul (show (sideHits N p).card ≤ 9 by omega) (show (lateHits N p).card ≤ 5 by omega))

private theorem tiny (hn : threshold ≤ N) (hp : p ∈ missed N)
    (hw : 0 < weight N p) : N-p ≤ Side75A09.cutoff N := by
  have h1 : (sideHits N p).Nonempty := by
    by_contra hh
    simp [weight,not_nonempty_iff_eq_empty.mp hh] at hw
  have h2 : (lateHits N p).Nonempty := by
    by_contra hh
    simp [weight,not_nonempty_iff_eq_empty.mp hh] at hw
  obtain ⟨r,hr⟩ := h1
  obtain ⟨s,hs⟩ := h2
  obtain ⟨ha,hc⟩ := mem_inter.mp (mem_sdiff.mp hp).1
  have hlen : (N-p).primeFactorsList.length ≤ 2 := by
    rcases (A81N07.two_only hp).1 with h|⟨a,b,pa,pb,_,e⟩
    · simp [Nat.primeFactorsList_prime h]
    rw [e,(Nat.perm_primeFactorsList_mul pa.ne_zero pb.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime pa,Nat.primeFactorsList_prime pb]
  obtain ⟨hk,hsize⟩ := BG19.clean_sizes hc

  have hu := (facts hn (mem_filter.mp hr).1)
  have hv := (facts hn (mem_filter.mp hs).1)
  have hne : r ≠ s := by intro e; subst s; linarith only [hu.2.2.2,hv.2.2.1]
  have hpos := zero_lt_one.trans (mem_filter.mp (mem_filter.mp ha).1).2.1
  have hl : ({r,s} : Finset ℕ) ⊆ (N-p).primeFactors := by
    refine insert_subset (Nat.mem_primeFactors.mpr ⟨hu.1,(mem_filter.mp hr).2,hpos.ne'⟩) ?_
    exact singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hv.1,(mem_filter.mp hs).2,hpos.ne'⟩)
  have heq := eq_of_subset_of_card_le hl (by rw [hk,card_pair hne]; exact hlen)
  have ur := hu.2.2.2
  have us := hv.2.2.2
  rw [← heq,sum_pair hne] at hsize
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hu : log (N-p : ℕ) < 0.30125 * log N :=
    (div_lt_iff₀ hL).mp (show size N (N-p) < 0.30125 by linarith only [ur,us,hsize])
  by_contra! hn'
  have h := log_le_log (by positivity : (0:ℝ) < Side75A09.cutoff N + 1)
    (show (Side75A09.cutoff N:ℝ) + 1 ≤ (N-p:ℕ) by exact_mod_cast Nat.succ_le_of_lt hn')
  have hb := Side75A09.improved_edge hn
  unfold Side75A09.edge b170 at hb
  linarith only [hL,hu,h,hb]

def incidence (N : ℕ) := ∑ p ∈ Unified77.free N, weight N p

theorem free_lower (hn : threshold ≤ N) (he : Even N) :
    0.00695029 * H N ≤ incidence N := by
  have hs : selected N ⊆ stage N := inter_subset_left
  have hex : stage N \ selected N ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hc => h' (mem_inter.mpr ⟨h,hc⟩)⟩
  have hb : (∑ p ∈ stage N \ selected N, weight N p) ≤
      45 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    refine (sum_le_sum (g:=fun _ => (45:ℝ)) fun p hp => capWeight hn (mem_sdiff.mp hp).1).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hex)) (by norm_num)
  let S := (missed N).filter fun p => 0 < weight N p
  have hc : S.card ≤ (Icc 1 (Side75A09.cutoff N)).card := by
    have psmall (p : ℕ) (hp : p ∈ S) : 1 < N-p :=
      (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_sdiff.mp
        (mem_filter.mp hp).1).1).1).1).2.1
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      exact mem_Icc.mpr ⟨(psmall p hp).le,tiny hn (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩
    intro p hp q hq eq
    have := psmall p hp
    have := psmall q hq
    dsimp only at eq
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ht : (S.card:ℝ) ≤ H N / 10^150 :=
    (Nat.cast_le.mpr hc).trans ((Nat.floor_le (show 0 ≤ Sector.tiny N by
      unfold Sector.tiny; positivity)).trans (Sector.tiny_bound hn))
  have hsum : (∑ p ∈ missed N, weight N p) ≤ 45 * S.card := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    unfold S
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    split
    · exact capWeight hn (hs (mem_sdiff.mp hp).1)
    exact le_of_not_gt ‹_›
  have h := stage_lower hn he
  rw [actual,← sum_sdiff hs,← sum_sdiff (Article169.A81N07.free_sub hn)] at h
  unfold missed at hsum
  unfold incidence
  linarith only [h,hb,hsum,ht,BN09.exceptional_card hn,P13.hpos (above hn)]

#print axioms free_lower

open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.Next75A18.limits from Next75A18

theorem late_paid (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0.11575 * ((lateHits N p).card:ℝ) ≤ latePay N p := by
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have hs : lateHits N p ⊆ A79N07.others N p \ C86N02.marks N p := by
    intro r hr
    obtain ⟨h,hd⟩ := mem_filter.mp hr
    obtain ⟨pr,_,hl,_⟩ := facts hn h
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,hd,(zero_lt_one.trans (mem_filter.mp hv).2.1).ne'⟩,?_⟩,?_⟩
    · intro he
      have h' := (mem_filter.mp he).1
      rw [Article169.BQ01.other_eq] at h'
      rcases mem_union.mp h' with h1|h2
      · have ht := Article169.Next75A18.limits hn (by decide : 1 < 16) h1
        norm_num [Range52.edge,Tables.edges,List.getD] at ht
        linarith only [ht,hl]
      have ht := Article169.Next75A18.limits hn (by decide : 2 < 16) h2
      norm_num [Range52.edge,Tables.edges,List.getD] at ht
      linarith only [ht,hl]
    · intro he
      exact ((facts hn (mem_filter.mp he).1).2.2.2).not_ge hl
  unfold latePay
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => BG01.pay_nonneg _ _)
  refine sum_le_sum fun q hq => ?_
  refine le_trans ?_ (le_max_right _ _)
  unfold Base57.y
  linarith only [(facts hn (mem_filter.mp hq).1).2.2.2]

theorem side_le (hn : threshold ≤ N) (hp : p ∈ stage N) :
    (sideHits N p).card ≤ Base60.b N p := by
  rw [← Article169.A81N07.side_cnt hn (mem_filter.mp hp).1]
  have hs : short N ⊆ strip N 0.105 0.1345 := by
    rw [(Article169.A86N11.split_interval hn (by norm_num : (0.105:ℝ) ≤ 0.117)
      (by norm_num : (0.117:ℝ) ≤ 0.1345)).1]
    exact subset_union_left
  exact card_le_card (filter_subset_filter _ hs)

private theorem price (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0.0165357 * weight N p ≤ A88N11.keep N p := by
  have hp := (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have ht := late_paid hn hf
  unfold A88N11.keep weight
  split
  · rename_i h
    rw [show (sideHits N p).card = 0 by have := side_le hn hp; omega,Nat.cast_zero,zero_mul,mul_zero]
    exact le_max_right _ _
  by_cases hl : (lateHits N p).card = 0
  · simp only [hl,Nat.cast_zero,mul_zero] at ht ⊢
    exact ht
  have h₁ : (1:ℝ) ≤ (lateHits N p).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
  have h₂ : ((sideHits N p).card:ℝ) < 8 := by linarith only [short_budget hn hp,h₁]
  have h₃ : (sideHits N p).card < 8 := by exact_mod_cast h₂
  have h₄ : ((sideHits N p).card:ℝ) ≤ 7 := by exact_mod_cast (show (sideHits N p).card ≤ 7 by omega)
  linarith only [mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (α:=ℝ) (lateHits N p).card),ht,h₁]

#print axioms price

/-- These two possible shortfalls are disjoint. The second involves
only an actual hit of the narrow side interval. -/
def light (N p : ℕ) : Prop := Base60.b N p = 1 ∧ u N p = 1 ∧ latePay N p < 0.083066
def lone (N p : ℕ) : Prop := Base60.b N p = 1 ∧ u N p = 0 ∧
  (sideHits N p).card = 1 ∧ (lateHits N p).card = 1 ∧ latePay N p < 0.20475
def weakMixed (N : ℕ) := (Unified77.free N).filter (light N)
def weakLate (N : ℕ) := (Unified77.free N).filter (lone N)

theorem separated (N : ℕ) : Disjoint (weakMixed N) (weakLate N) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have hm := (mem_filter.mp hp).2.2.1
  have hl := (mem_filter.mp hq).2.2.1
  omega

private theorem bounds (hn : threshold ≤ N) (hp : p ∈ stage N) :
    Base60.b N p < 10 ∧ u N p < 8 ∧ (lateHits N p).card < 6 ∧
    1050 * Base60.b N p + 1345 * u N p < 10000 := by
  have hb := side_budget hn hp
  have h1 : (Base60.b N p:ℝ) < 10 := by linarith only [hb,Nat.cast_nonneg (α:=ℝ) (u N p)]
  have h2 : (u N p:ℝ) < 8 := by linarith only [hb,Nat.cast_nonneg (α:=ℝ) (Base60.b N p)]
  have h3 : ((lateHits N p).card:ℝ) < 6 := by
    linarith only [short_budget hn hp,Nat.cast_nonneg (α:=ℝ) (sideHits N p).card]
  have h4 : 1050 * (Base60.b N p:ℝ) + 1345 * (u N p:ℝ) < 10000 := by linarith only [hb]
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3,by exact_mod_cast h4⟩

set_option maxHeartbeats 15000000 in
private theorem joint_table : ∀ b ∈ range 10, ∀ t ∈ range 8, ∀ l ∈ range 6,
    1050*b + 1345*t < 10000 →
    b*t + b*l = 0 ∨ (b = 1 ∧ t = 1 ∧ l = 0) ∨ (b = 1 ∧ t = 0 ∧ l = 1) ∨
    83066*(b*t) + 26750*(b*l) + 178000 ≤ 178000*(t+b.choose 2) + 115750*l := by
  decide +kernel

theorem joint_row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0.083066 * A81N07.hits N p + 0.02675 * weight N p ≤ max 0 (-row N p) +
      (if light N p then (0.083066:ℝ) else 0) +
      (if lone N p then (0.02675:ℝ) else 0) := by
  have hp := (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  obtain ⟨hb,hu,hl,ht⟩ := bounds hn hp
  have h := joint_table _ (mem_range.mpr hb) _ (mem_range.mpr hu) _ (mem_range.mpr hl) ht
  have hs := side_le hn hp
  have hw : weight N p ≤ (Base60.b N p:ℝ) * (lateHits N p).card :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (Nat.cast_nonneg _)
  have h0 : 0 ≤ max 0 (-row N p) := le_max_left _ _
  have h1 : 0 ≤ (if light N p then (0.083066:ℝ) else 0) := by split <;> norm_num
  have h2 : 0 ≤ (if lone N p then (0.02675:ℝ) else 0) := by split <;> norm_num
  have hn0 := le_max_right 0 (-row N p)
  conv_lhs at hn0 => unfold row
  have hc := Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)
  unfold A81N07.hits
  rcases h with h|⟨h,h',h''⟩|⟨h,h',h''⟩|h
  · have hh : Base60.b N p * u N p = 0 := by omega
    have hk : Base60.b N p * (lateHits N p).card = 0 := by omega
    have hx := congrArg (Nat.cast : ℕ → ℝ) hh
    have hy := congrArg (Nat.cast : ℕ → ℝ) hk
    push_cast at hx hy
    linarith only [hx,hy,hw,h0,h1,h2]
  · simp only [h,h',h'',Nat.cast_one,Nat.cast_zero,
      Nat.choose_eq_zero_of_lt (by decide : 1 < 2)] at hw hn0 ⊢
    by_cases hh : latePay N p < 0.083066
    · rw [ite_eq_left (show light N p from ⟨h,h',hh⟩)]
      linarith only [hw,h0,h2]
    linarith only [hw,hn0,hc,h1,h2,le_of_not_gt hh]
  · simp only [h,h',h'',Nat.cast_one,Nat.cast_zero,Nat.choose_eq_zero_of_lt (by decide : 1 < 2)]
      at hw hn0 ⊢
    by_cases hz : (sideHits N p).card = 0
    · simp only [weight,hz,Nat.cast_zero,zero_mul]
      linarith only [h0,h1,h2]
    by_cases hh : latePay N p < 0.20475
    · rw [ite_eq_left (show lone N p from ⟨h,h',by omega,h'',hh⟩)]
      linarith only [hw,h0,h1]
    linarith only [hw,hn0,hc,h1,h2,le_of_not_gt hh]
  have hh := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hh
  linarith only [hh,hn0,hc,h1,h2,hw,late_paid hn hf]

theorem joint_negative (hn : threshold ≤ N) (he : Even N) :
    0.01286377653790465 * H N ≤ A88N02.negative N +
      0.083066 * (weakMixed N).card + 0.02675 * (weakLate N).card := by
  have hh := sum_le_sum (s:=Unified77.free N) fun p hp => joint_row hn hp
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,
    ← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  unfold weakMixed weakLate A88N02.negative
  have hw := free_lower hn he
  unfold incidence at hw
  linarith only [hh,hw,A86N11.incidence hn he,P13.hpos (above hn)]

#print axioms joint_negative

open A88N11 (signedSaving keep cap fee)
open A85N11 (adjusted)
open C86N01 (blank)
open Cut87 (bill)
open private Article169.A88N11.cap_nn from A88N11
open private Article169.C86N02.rate_nn from C86N02

/-- All medium incidences from rows carrying exactly one side.
The negative and signed estimates use this statistic in opposite directions. -/
def simple (N p : ℕ) : ℝ := if Base60.b N p = 1 then (u N p:ℝ) else 0
def singles (N : ℕ) := ∑ p ∈ Unified77.free N, simple N p

theorem weakMixed_le (N : ℕ) : ((weakMixed N).card:ℝ) ≤ singles N := by
  unfold weakMixed singles
  rw [← sum_boole]
  refine sum_le_sum fun p hp => ?_
  by_cases h : light N p
  · simp [simple,h,h.1,h.2.1]
  simp only [ite_eq_right h,simple]
  split <;> positivity

private theorem pairs_table : ∀ b ∈ range 10, ∀ t ∈ range 8,
    1050*b + 1345*t < 10000 → b ≠ 1 → b*t ≤ 10*b.choose 2 := by
  decide +kernel

theorem mixed_floor (hn : threshold ≤ N) (he : Even N) :
    0.0027167052920714 * H N ≤ 0.178 * A88N02.mixedPairs N + 0.0178 * singles N := by
  have h : (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤
      10 * A88N02.mixedPairs N + singles N := by
    rw [A88N02.mixedPairs,singles,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hs := (mem_inter.mp (Article169.A81N07.free_sub hn hp)).1
    obtain ⟨hb,hu,_,ht⟩ := bounds hn hs
    by_cases h : 1 ≤ u N p
    · rw [ite_eq_left h,simple,A81N07.hits]
      split
      · rename_i heq
        rw [heq,Nat.cast_one,one_mul]
        exact le_add_of_nonneg_left (by positivity)
      rename_i hne
      rw [add_zero]
      exact_mod_cast pairs_table _ (mem_range.mpr hb) _ (mem_range.mpr hu) ht hne
    simp [A81N07.hits,simple,show u N p = 0 by omega]
  linarith only [h,A86N11.incidence hn he,P13.hpos (above hn)]

private theorem signed_table : ∀ b ∈ range 10, ∀ t ∈ range 8,
    1050*b + 1345*t < 10000 → 2 ≤ b →
    178000 + 55625*(b*t) + 178000*b.choose 2 ≤ 178000*(b+b.choose 3+t) := by
  decide +kernel

theorem signed_row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    row N p + A88N11.fee N p + keep N p + 0.055625 * A81N07.hits N p +
      0.122375 * simple N p ≤ (if p ∈ blank N then adjusted N p else 0) + cap N p := by
  by_cases hz : Base60.b N p = 0
  · simpa [A81N07.hits,simple,hz] using A88N11.signed_row hn hf
  have hs := (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  obtain ⟨hb,hu,_,ht⟩ := bounds hn hs
  have hn' : p ∉ blank N := fun h => hz (mem_filter.mp h).2.1
  rw [ite_eq_right hn']
  by_cases hh : Base60.b N p = 1
  · norm_num [row,A88N11.fee,keep,cap,A81N07.hits,simple,hh,Nat.choose]
    linarith
  have ht' := Nat.cast_le (α:=ℝ) |>.mpr
    (signed_table _ (mem_range.mpr hb) _ (mem_range.mpr hu) ht (by omega))
  push_cast at ht'
  simp [row,A88N11.fee,keep,cap,A81N07.hits,simple,hz,hh]
  linarith only [ht']

private theorem paid (hn : threshold ≤ N) :
    Close87.left N + signedSaving N + 0.178 * A86N11.countPairs N +
      0.122375 * singles N + 0.055625 * (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤
      Cut87.bill N (blank N) + ∑ p ∈ stage N, cap N p := by
  have hs : Unified77.free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have ht : Unified77.free N ⊆ V20.survivors N :=
    fun _ hf => (mem_inter.mp (Support77.clean hn hf)).1
  have hc := sum_le_sum_of_subset_of_nonneg hs (f:=cap N)
    (fun p hp _ => Article169.A88N11.cap_nn (mem_filter.mp hp).1)
  have hb : (Unified77.free N).filter (fun p => p ∈ blank N) = blank N := by
    ext p
    rw [mem_filter,and_iff_right_of_imp]
    intro h
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have h := sum_le_sum fun p (hp : p ∈ Unified77.free N) => signed_row hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hb] at h
  have hp : (∑ p ∈ V20.survivors N \ Unified77.free N, (Balance78.fee N p + A85N11.pair N p +
      0.0221 * (Base60.b N p).choose 2)) =
        ∑ p ∈ V20.survivors N \ Unified77.free N, A88N11.fee N p := by
    refine sum_congr rfl fun p h => ?_
    unfold A88N11.fee
    linarith only [A85N11.paid_pair (mem_sdiff.mp h).1]
  have hx := C86N02.net_identity hn
  rw [C86N02.outside,hp,sum_sdiff_eq_sub ht] at hx
  have heq : (∑ p ∈ V20.survivors N, A88N11.fee N p) =
      0.178 * A86N11.countPairs N + 0.0115 * Fine66.cube N 2 := by
    rw [A86N11.pair_count,Fine66.cube]
    simp only [A88N11.fee,sum_add_distrib,← mul_sum]
  unfold Close87.left Panel87.credit signedSaving Cut87.bill singles
  linarith only [h,hc,hx,heq]

theorem side (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + signedSaving N + 0.122375 * singles N ≤ Cut87.bill N (blank N) + 0.409149214465 * H N := by
  have h3 := (sum_le_sum_of_subset_of_nonneg (s:=stage N) (t:=V20.survivors N)
    (f:=fun p => ((Base60.b N p).choose 3:ℝ)) (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
    (C86N03.cube_upper hn he)
  have h := paid hn
  simp only [cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  have hu := C86N08.singles_upper hn he
  have hl := C86N08.stage_lower hn he
  unfold C86N08.singles at hu
  unfold C86N08.stagePairs at hl
  linarith only [h,hu,hl,h3,C86N08.pairs_lower hn he,A86N11.incidence hn he,P13.hpos (above hn)]

theorem marked (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (Cut87.plain N \ blank N) - Panel87.credit N + signedSaving N + 0.122375 * singles N ≤
      0.409149214465 * H N := by
  have hs : blank N ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
    have := (mem_filter.mp h).2.2
    omega
  unfold Cut87.bill
  rw [sum_sdiff_eq_sub hs]
  have h := side hn he
  change Cut87.bill N (Cut87.plain N) - Panel87.credit N + signedSaving N + 0.122375 * singles N ≤
    Cut87.bill N (blank N) + 0.409149214465 * H N at h
  unfold Cut87.bill at h
  linarith only [h]


theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Bill88.saved N + 0.122375 * singles N ≤ 0.806650414465 * H N := by
  have h : A88N11.inner N ⊆ A88N10.target N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨hr,(mem_filter.mp hb).2.1⟩
  have ht : bill N (A88N11.inner N) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg h fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  unfold Bill88.saved
  linarith only [A88N10.zero_bill hn he,marked hn he,A88N11.panel_split N,ht]

#print axioms mixed_floor
#print axioms absolute

private theorem spare_row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0.0165357 * weight N p + (if lone N p then (0.0992143:ℝ) else 0) ≤ keep N p := by
  split
  · rename_i h
    obtain ⟨hb,hu,hs,hl,_⟩ := h
    have ht := late_paid hn hf
    simp only [hl,Nat.cast_one] at ht
    simp [keep,weight,hb,hs,hl]
    linarith only [ht]
  rw [add_zero]
  exact price hn hf

theorem saved_floor (hn : threshold ≤ N) (he : Even N) :
    0.00011492791035 * H N + 0.0992143 * (weakLate N).card +
      0.356 * A78N17.plus00 N + Balance87.credit N + bill N (A88N11.removed N) ≤
    Bill88.saved N := by
  have h := sum_le_sum (s:=Unified77.free N) fun p hp => spare_row hn hp
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at h
  have hst : 0 ≤ ∑ p ∈ stage N \ Unified77.free N, C86N02.debit N p :=
    sum_nonneg fun _ _ => sum_nonneg fun _ hq =>
      Article169.C86N02.rate_nn hn (mem_filter.mp hq).1
  have h3 : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hw := free_lower hn he
  unfold incidence at hw
  unfold Bill88.saved signedSaving weakLate
  linarith only [h,hst,h3,hw,P13.hpos (above hn)]

theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + 0.122375 * singles N + 0.0992143 * (weakLate N).card +
      0.356 * A78N17.plus00 N + Balance87.credit N + bill N (A88N11.removed N) ≤
      0.80653548655465 * H N := by
  linarith only [absolute hn he,saved_floor hn he]

theorem reserve_lower (hn : threshold ≤ N) (he : Even N) :
    0.01291429653790465 * H N + 0.356 * A78N17.plus00 N + Balance87.credit N +
      A88N14.unusedError N ≤ Bill88.reserve N + 0.083066 * (weakMixed N).card +
      0.02675 * (weakLate N).card := by
  unfold Bill88.reserve Panel87.credit
  linarith only [joint_negative hn he,A88N02.credit_identity hn,A88N13.outside_lower hn he]

theorem survivor_upper (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (Reduce88.survivor N) + 0.01291429653790465 * H N +
        0.356 * A78N17.plus00 N + Balance87.credit N + A88N14.unusedError N ≤
      bill N (Reduce88.survivor N) + 0.083066 * (weakMixed N).card +
        0.02675 * (weakLate N).card := by
  unfold Bill88.net
  linarith only [reserve_lower hn he]

#print axioms net_upper
#print axioms survivor_upper

/-- Only the unpaid part of a single-side medium incidence.
In particular this is zero whenever b ≠ 1, u = 0 or the late fee suffices. -/
def shortfall (N : ℕ) :=
  ∑ p ∈ Unified77.free N, max 0 (0.0178 * simple N p - latePay N p)

theorem internal (hn : threshold ≤ N) (he : Even N) :
    0.0027167052920714 * H N ≤
      A88N02.markedLate N + 0.178 * A88N02.mixedPairs N + shortfall N := by
  have hs : 0.0178 * singles N ≤ A88N02.markedLate N + shortfall N := by
    rw [singles,mul_sum,A88N02.markedLate,sum_filter,shortfall,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    split
    · linarith only [le_max_right 0 (0.0178 * simple N p - latePay N p)]
    rename_i h
    have hh : simple N p = 0 := by simp [simple,show u N p = 0 by omega]
    rw [hh,mul_zero,zero_add]
    exact le_max_left _ _
  linarith only [mixed_floor hn he,hs]

/-- The lone late exception pays its own exact incidence and drops out. -/
theorem negative_one (hn : threshold ≤ N) (he : Even N) :
    0.012677856280404658 * H N ≤
      A88N02.negative N + 0.083066 * (weakMixed N).card := by
  have h : 0.083066 * (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤
      A88N02.negative N + 0.083066 * (weakMixed N).card := by
    unfold weakMixed A88N02.negative
    rw [mul_sum,mul_comm (0.083066:ℝ) (↑(Finset.card _)),← nsmul_eq_mul,← sum_const,
      sum_filter,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hs : (if lone N p then (0.02675:ℝ) else 0) ≤ 0.02675 * weight N p := by
      split
      · rename_i h
        obtain ⟨_,_,h1,h2,_⟩ := h
        simp [weight,h1,h2]
      unfold weight
      positivity
    linarith only [joint_row hn hp,hs]
  linarith only [h,A86N11.incidence hn he]

theorem survivor_one (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (Reduce88.survivor N) + 0.012728376280404658 * H N +
      0.356 * A78N17.plus00 N + Balance87.credit N + A88N14.unusedError N ≤
      bill N (Reduce88.survivor N) + 0.083066 * (weakMixed N).card := by
  unfold Bill88.net Bill88.reserve Panel87.credit
  linarith only [negative_one hn he,A88N02.credit_identity hn,A88N13.outside_lower hn he]

/-- At level .499899 a medium and a late prime already exhaust the
positive lower kernel for any cutoff at or above .0993245. -/
theorem late_barrier (hn : threshold ≤ N) {q r : ℕ} (hq : q ∈ right N)
    (hr : 0 < r) (hs : 0.16675 ≤ size N r) {c D₀ : ℝ} (hc : 0.0993245 ≤ c)
    (hlev : ((q * r:ℕ):ℝ) * Kernel53.level N c D₀ ≤ (N:ℝ)^(0.499899:ℝ)) :
    Kernel53.factor false N c D₀ = 0 - 25000 * Mertens52.eps := by
  have hd := (facts hn hq).1.pos
  have hsize := (facts hn hq).2.2.1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have lN := log_pos hN
  have h0 := zero_lt_one.trans hN
  have hz : 0 < Core53.z N c := Real.rpow_pos_of_pos h0 _
  have hv : 0 < Kernel53.level N c D₀ := hz.trans_le (le_max_left _ _)
  have hm := Real.log_le_log (mul_pos (show (0:ℝ) < (q * r:ℕ) by
    exact_mod_cast Nat.mul_pos hd hr) hv) hlev
  rw [log_mul (by exact_mod_cast (Nat.mul_pos hd hr).ne') hv.ne',
    Nat.cast_mul,log_mul (by exact_mod_cast hd.ne') (by exact_mod_cast hr.ne'),
    log_rpow h0] at hm
  have h1 := (le_div_iff₀ lN).mp hsize
  have h2 := (le_div_iff₀ lN).mp hs
  have h3 := mul_le_mul_of_nonneg_right hc lN.le
  have hl : log (Kernel53.level N c D₀) / log (Core53.z N c) ≤ 2 := by
    rw [Core53.z,log_rpow h0,div_le_iff₀ (mul_pos (by linarith only [hc]) lN)]
    linarith only [hm,h1,h2,h3,lN]
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,buchstabf_le_two _ hl]

#print axioms internal
#print axioms survivor_one
#print axioms late_barrier

/-- Alternative settlement against the *actual* mixed-row overlap,
which is not to be credited a second time. -/
theorem overlap_row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0.05675 * A81N07.hits N p ≤ max 0 (-row N p) +
      (if p ∈ B86N11.mixedRows N then adjusted N p else 0) := by
  have hn0 : 0 ≤ (if p ∈ B86N11.mixedRows N then adjusted N p else 0) := by
    split
    · rename_i h
      exact (mem_filter.mp (mem_filter.mp h).1).2.le
    exact le_rfl
  by_cases h : light N p
  · obtain ⟨hb,hu,_⟩ := h
    have he : (C86N02.marks N p).card = 1 := (Article169.A81N07.mid_cnt hn p).trans hu
    have hd : 0.018 ≤ C86N02.debit N p := by
      obtain ⟨q,hq⟩ := card_eq_one.mp he
      have hm : q ∈ C86N02.marks N p := hq.symm ▸ mem_singleton_self _
      have hl := (facts hn (mem_filter.mp hm).1).2.2.1
      rw [C86N02.debit,hq,sum_singleton,C86N02.rate]
      linarith only [hl]
    have hadd : adjusted N p ≤ (if p ∈ B86N11.mixedRows N then adjusted N p else 0) := by
      by_cases ha : 0 < adjusted N p
      · have hm : p ∈ B86N11.mixedRows N := mem_filter.mpr
          ⟨mem_filter.mpr ⟨hf,ha⟩,hb,hu⟩
        rw [ite_eq_left hm]
      exact (le_of_not_gt ha).trans hn0
    have hn' := le_max_right 0 (-row N p)
    conv_lhs at hn' => unfold row
    have ha := A85N11.adjusted_eq hf hn
    rw [C86N02.raw_split hn hf] at ha
    simp only [A81N07.hits,hb,hu,Nat.cast_one,Nat.choose_eq_zero_of_lt (by decide : 1 < 2),
      Nat.cast_zero] at ha hn' ⊢
    linarith only [ha,hn',hadd,hd]
  have ht := joint_row hn hf
  rw [ite_eq_right h] at ht
  have hs : (if lone N p then (0.02675:ℝ) else 0) ≤ 0.02675 * weight N p := by
    split
    · rename_i h
      obtain ⟨_,_,h1,h2,_⟩ := h
      simp [weight,h1,h2]
    unfold weight
    positivity
  have hx : 0 ≤ A81N07.hits N p := by unfold A81N07.hits; positivity
  linarith only [ht,hs,hn0,hx]

theorem overlap_lower (hn : threshold ≤ N) (he : Even N) :
    0.00866140591713775 * H N ≤ A88N02.negative N + B86N11.overlap N := by
  have heq : (Unified77.free N).filter (fun p => p ∈ B86N11.mixedRows N) =
      B86N11.mixedRows N := by
    ext p
    rw [mem_filter,and_iff_right_of_imp]
    intro h
    exact (mem_filter.mp (mem_filter.mp h).1).1
  have ht := sum_le_sum (s:=Unified77.free N) fun p hp => overlap_row hn hp
  rw [← mul_sum,sum_add_distrib,← sum_filter,heq] at ht
  unfold A88N02.negative B86N11.overlap
  linarith only [ht,A86N11.incidence hn he]

#print axioms overlap_lower
end Article169.B89N02
