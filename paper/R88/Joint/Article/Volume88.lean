import Close88
import A88N20
/-! Limits of charging the remaining side triples at the full switched
volume. All third primes are counted before the primality test on the
complement. This is a lower bound on a particular upper majorant. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Volume88
open Finset Real A88N15
open V04 (size)
open C86N05 (partners)
open A88N20 (price tails)
open private Article169.Next75A19.strip from Next75A19
open private Article169.A81N07.facts from A81N07
local notation "strip" => Article169.Next75A19.strip
variable {N r s : ℕ}

def window (N : ℕ) := products N 0.105 0.1345 0.27 0.56725
def high (N : ℕ) := window N \ Prefix88.active N 350000
def charge (N : ℕ) := Switch88.rate N * volume N (high N)
def pairs (N : ℕ) := strip N 0.105 0.1345 ×ˢ strip N 0.16675 0.432
def mulPair (x : ℕ × ℕ) := x.1*x.2

theorem facts (hn : threshold ≤ N) (h : (r,s) ∈ pairs N) :
    r.Prime ∧ s.Prime ∧ r < s ∧ r*s ∈ window N := by
  obtain ⟨hr,hs⟩ := mem_product.mp h
  obtain ⟨pr,_,lr,ur⟩ := Article169.A81N07.facts hn hr
  obtain ⟨ps,_,ls,us⟩ := Article169.A81N07.facts hn hs
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have lt (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (h : size N a < size N b) : a < b := by
    by_contra! he
    exact h.not_ge (div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr hb.pos) (Nat.cast_le.mpr he)) hL.le)
  have hrs := lt r s pr ps (by linarith only [ur,ls])
  have hsum : log ((r*s:ℕ):ℝ) < log N := by
    rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne']
    unfold size at ur us
    linarith only [(div_lt_iff₀ hL).mp ur,(div_lt_iff₀ hL).mp us,hL]
  have hN : r*s < N := by
    by_contra! he
    have hp : 0 < (N:ℝ) := by
      by_contra! h
      rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hL
      exact lt_irrefl _ hL
    exact hsum.not_ge (log_le_log hp (Nat.cast_le.mpr he))
  have hrN := (Nat.le_mul_of_pos_right r ps.pos).trans_lt hN
  have hsN := (Nat.le_mul_of_pos_left s pr.pos).trans_lt hN
  exact ⟨pr,ps,hrs,mem_products.mpr ⟨r,s,mem_filter.mpr ⟨mem_range.mpr hrN,pr⟩,
    mem_filter.mpr ⟨mem_range.mpr hsN,ps⟩,lr,ur.le,ls,by linarith only [lr,ls],
    by linarith only [ur,us],hN.le,rfl⟩⟩

theorem inj (hn : threshold ≤ N) : Set.InjOn mulPair (↑(pairs N)) := by
  rintro ⟨r,s⟩ h ⟨a,b⟩ h' he
  obtain ⟨pr,ps,hrs,_⟩ := facts hn h
  obtain ⟨pa,pb,hab,_⟩ := facts hn h'
  change r*s = a*b at he
  have e : s = b := (second pr ps hrs).symm.trans
    ((congrArg (fun m : ℕ => m/m.minFac) he).trans (second pa pb hab))
  subst b
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right ps.pos he) rfl

theorem tail_sub (hn : threshold ≤ N) (h : (r,s) ∈ pairs N) :
    tails N r s ⊆ partners N (r*s) := by
  obtain ⟨pr,ps,_,_⟩ := facts hn h
  intro t ht
  obtain ⟨hl,hh⟩ := mem_filter.mp ht
  obtain ⟨hle,pt⟩ := Nat.mem_primesLE.mp hl
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have hv := (Nat.le_floor_iff (by positivity : 0 ≤ (N:ℝ)/r/s)).mp hle
  rw [le_div_iff₀ hs,le_div_iff₀ hr] at hv
  have hl : r*s*t ≤ N := by
    rw [mul_comm (t:ℝ), mul_comm _ (r:ℝ),← mul_assoc] at hv
    exact_mod_cast hv
  have he : 1 < r*s := one_lt_mul_of_lt_of_le pr.one_lt ps.one_le
  have htN : t < N := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_right he pt.pos) hl
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr htN,pt⟩,
    by linarith only [hh,log_natCast_nonneg N]⟩,hl⟩

theorem cover (hn : threshold ≤ N) : A88N20.volume N ≤ volume N (window N) := by
  have hs : (pairs N).image mulPair ⊆ window N := by
    intro m hm
    obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hm
    exact (facts hn h).2.2.2
  rw [volume_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun m _ _ =>
    mul_nonneg (unit_nonneg N m) (Nat.cast_nonneg _))
  rw [sum_image (inj hn),A88N20.volume,← sum_product' ]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨pr,ps,hrs,_⟩ := facts hn hx
  have hp := (Article169.A81N07.facts hn (mem_product.mp hx).2).2.2.1
  have hw : A88N20.price N x.2 = unit N (mulPair x) := by
    rw [A88N20.price,mulPair,unit_eq pr ps hrs,max_eq_right (by linarith only [hp])]
  rw [hw]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (tail_sub hn hx))) (unit_nonneg _ _)

theorem majorant (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (portion N (high N)) ≤ charge N + H N / 10^99 :=
  Band88.switch_bill hn he (Band88.admissible hn (show high N ⊆ window N from sdiff_subset))

theorem charge_floor (hn : threshold ≤ N) :
    0.323432136717057784 * H N ≤ charge N := by
  have hs : Prefix88.active N 350000 ⊆ window N := by
    intro m hm
    obtain ⟨r,s,hr,ht,hl,hu,hs,ha,hb,hn',e⟩ := mem_products.mp (mem_filter.mp hm).1
    exact mem_products.mpr ⟨r,s,hr,ht,hl,hu,hs,ha,by linarith only [hb],hn',e⟩
  have hsum : volume N (high N) + volume N (Prefix88.active N 350000) = volume N (window N) := by
    simp only [volume_eq]
    exact sum_sdiff hs
  have hu := mul_le_mul_of_nonneg_left (Prefix88.vol hn 350000) (Band88.rate_nn N)
  rw [Band88.to_H] at hu
  have hgrid : (grid (Prefix88.quote 350000):ℝ) ≤ 9659155611 :=
    by exact_mod_cast Prefix88.price350
  have h := mul_le_mul_of_nonneg_left ((A88N20.volume_floor hn).trans (cover hn))
    (Band88.rate_nn N)
  rw [Band88.to_H,← hsum,mul_add] at h
  unfold charge
  linarith only [h,hu,mul_le_mul_of_nonneg_right hgrid (P13.hpos (above hn)).le,
    P13.hpos (above hn)]

theorem needed (hn : threshold ≤ N) {refund : ℝ}
    (h : charge N - refund ≤ 0.091291247986103125 * H N) :
    0.232140888730954659 * H N ≤ refund := by
  linarith only [charge_floor hn,h]

open private Article169.A88N15.identify from A88N15
open Reduce88 (survivor)
open Cut87 (bill)
open V04 (size)
open Charge55

def sideRows (N : ℕ) := (survivor N).filter fun p => Base60.b N p ≠ 0

theorem side_cover (hn : threshold ≤ N) :
    sideRows N ⊆ portion N (high N) := by
  intro p hp
  obtain ⟨hu,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hm,h3,h⟩ := Reduce88.shape hn hu
  rcases h with hh|⟨hb',_⟩
  · exact (hb hh.1).elim
  have ht : p ∈ triples N := mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb',h3⟩
  refine mem_filter.mpr ⟨ht,mem_sdiff.mpr ⟨?_,fun h =>
    (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨ht,h⟩)⟩⟩
  obtain ⟨_,_,r,s,t,hr,hs,htt,hrs,hst,e,h1,h2,hsl,hub,_⟩ := factors hn ht
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp htt).2
  have eq : firstTwo (N-p) = r*s := congrArg Prod.fst
    (Article169.A88N15.identify pr ps pt hrs hst e)
  rw [eq]
  exact mem_products.mpr ⟨r,s,hr,hs,h1,h2.le,hsl,by linarith only [h1,hsl],hub.le,
    (Nat.le_mul_of_pos_right _ pt.pos).trans (e.trans_le (Nat.sub_le N p)),rfl⟩

theorem side_bound (hn : threshold ≤ N) (he : Even N) :
    bill N (sideRows N) ≤ charge N + H N / 10^99 := by
  refine le_trans ?_ (majorant hn he)
  refine sum_le_sum_of_subset_of_nonneg (side_cover hn) fun p hp _ => ?_
  have hh : p ∈ B86N11.thin N := (mem_filter.mp (mem_filter.mp hp).1).1
  exact (mem_filter.mp (mem_filter.mp hh).1).2.le

theorem split (hn : threshold ≤ N) :
    bill N (survivor N) = bill N (A88N10.target N) + bill N (sideRows N) := by
  have e : (survivor N).filter (fun p => Base60.b N p = 0) = A88N10.target N := by
    ext p
    constructor
    · intro hp
      obtain ⟨hu,hb⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hu).1).1,hb⟩
    intro hp
    obtain ⟨hr,hb⟩ := mem_filter.mp hp
    have h3 : (N-p).primeFactorsList.length = 3 := by
      rcases (Panel87.shape hn hr).2.2 with h|h
      · exact h.2.1
      exact (zero_ne_one (hb.symm.trans h.1)).elim
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr,h3⟩,fun hc => ?_⟩,hb⟩
    exact zero_ne_one (hb.symm.trans (mem_filter.mp (mem_filter.mp hc).1).2.1)
  unfold bill sideRows
  rw [← e]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem joint (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (survivor N) ≤
      0.3975012 * H N + charge N + H N / 10^99 - Bill88.reserve N := by
  rw [Bill88.net,split hn]
  linarith only [A88N10.zero_bill hn he,side_bound hn he]

theorem separate (hn : threshold ≤ N)
    (h : 0.3975012 * H N + charge N + H N / 10^99 - Bill88.reserve N ≤
      0.091291247986103125 * H N) :
    0.629642088730954659 * H N + H N / 10^99 ≤ Bill88.reserve N := by
  linarith only [charge_floor hn,h]

#print axioms side_cover
#print axioms side_bound
#print axioms split
#print axioms joint
#print axioms separate

#print axioms facts
#print axioms inj
#print axioms tail_sub
#print axioms cover
#print axioms majorant
#print axioms charge_floor
#print axioms needed
end Article169.Volume88
