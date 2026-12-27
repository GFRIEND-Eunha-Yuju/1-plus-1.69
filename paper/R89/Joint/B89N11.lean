import Close88
import A88N11
import A88N13
import C86N03

/-! A lower sieve for a side prime and a late prime. Only the second
prime is invoiced. In particular the medium interval already in the
signed account is disjoint from this payment. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.B89N11
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (d stage selected missed u)
open C86N02 (latePay)
open A88N11 (keep)
open private Article169.Next75A19.strip from Next75A19
open private Article169.A81N07.facts Article169.A81N07.X Article169.A81N07.base_lower
  Article169.A81N07.rad Article169.A81N07.moment Article169.A81N07.free_sub
  Article169.A81N07.side_cnt Article169.A81N07.mid_cnt Article169.A81N07.cnt from A81N07
open private Article169.A86N11.split_interval Article169.A86N11.plane Article169.A86N11.bounds
  Article169.A86N11.mass Article169.A86N11.first Article169.A86N11.width from A86N11
open private Article169.A88N13.discrepancy Article169.A88N13.err Article169.A88N13.main
  Article169.A88N13.obs Article169.A88N13.seen Article169.A88N13.log_level from A88N13
open private Article169.C86N03.V Article169.C86N03.diff Article169.C86N03.secant from C86N03
open private Article169.A77N01.log_down from A77N01
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.Next75A18.limits from Next75A18
local notation "strip" => Article169.Next75A19.strip
local notation "facts" => Article169.A81N07.facts
local notation "X₀" => Article169.A81N07.X
local notation "rad" => Article169.A81N07.rad
local notation "V₀" => Article169.C86N03.V
local notation "obs" => Article169.A88N13.obs
local notation "err" => Article169.A88N13.err false
local notation "wide" => Article169.A86N11.width
attribute [local irreducible] Mertens52.eps
variable {N p q r : ℕ} {x : ℕ × ℕ} {a b c : ℝ}

def side (N : ℕ) := strip N 0.105 0.123
def late (N : ℕ) := strip N 0.16675 0.1834
def box (N : ℕ) := side N ×ˢ late N
def active (N : ℕ) := (box N).filter fun x => size N (d x) ≤ 0.297
def incidence (N : ℕ) := ∑ x ∈ box N, obs N (d x)

private theorem inj (hn : threshold ≤ N) : Set.InjOn d ↑(box N) := by
  intro x hx y hy eq
  obtain ⟨hr,_⟩ := mem_product.mp (show x ∈ box N from hx)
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
    0.27175 ≤ size N (d x) ∧ size N (d x) ≤ 0.3064 ∧
    1/((d x).totient:ℝ) = Z13.a x.1 * Z13.a x.2 := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨pr,cr,lr,ur⟩ := facts hn hr
  obtain ⟨ps,cs,ls,us⟩ := facts hn hs
  have hsz : size N (d x) = size N x.1 + size N x.2 := by
    rw [size,d,Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast ps.ne_zero),add_div]
    rfl
  refine ⟨Nat.mul_pos pr.pos ps.pos,cr.mul_left cs,fun t ht =>
    (V04.coprime_small pr lr t ht).mul_left
      (V04.coprime_small ps (show 0.105 ≤ size N x.2 by linarith only [ls]) t ht),
    hsz,by linarith only [hsz,lr,ls],by linarith only [hsz,ur,us],?_⟩
  have hne : x.1 ≠ x.2 := fun h => by rw [h] at ur; linarith only [ur,ls]
  rw [show d x = modulus {x.1,x.2} by rw [modulus,prod_pair hne]; rfl]
  have hh : ∀ q ∈ ({x.1,x.2} : Finset ℕ), q.Prime := by simp [pr,ps]
  rw [← Z13.rho_eq hh,Y05.rho,prod_pair hne]

private theorem strip_mass (hn : threshold ≤ N) (ha : 0.105 ≤ a) (hb : b ≤ 0.19)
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

theorem error_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ active N, err N (d x)) ≤ 0.000187 * H N := by
  have hs : active N ⊆ box N := filter_subset _ _
  have hi : Set.InjOn d ↑(active N) := (inj hn).mono (fun _ hx => hs hx)
  rw [← sum_image hi]
  refine Article169.A88N13.discrepancy hn he false _ ?_ ?_ ?_
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨a,b,c,_⟩ := region hn (hs hx)
    exact ⟨a,b,c⟩
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hx).2
  rw [sum_image hi]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  have h : (∑ x ∈ box N, (1:ℝ)/(d x).totient) =
      (∑ r ∈ side N, Z13.a r) * (∑ s ∈ late N, Z13.a s) := by
    rw [sum_mul_sum,← sum_product']
    exact sum_congr rfl fun x hx => (region hn hx).2.2.2.2.2.2
  rw [h]
  have ha : 0 ≤ ∑ r ∈ side N, Z13.a r :=
    sum_nonneg fun r hr => div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast (facts hn hr).1.one_le))
  exact (mul_le_of_le_one_right ha (strip_mass hn (by norm_num) (by norm_num) (by norm_num))).trans
    (strip_mass hn (by norm_num) (by norm_num) (by norm_num))

private theorem kernel (hn : threshold ≤ N) (hx : x ∈ active N) :
    14.36 * (0.289898 - size N (d x)) ≤ Kernel53.factor false N 0.105 (rad N (d x)) := by
  obtain ⟨h,hu⟩ := mem_filter.mp hx
  have hl := (region hn h).2.2.2.2.1
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,Article169.A88N13.log_level hn hu]
  by_cases h : size N (d x) ≤ 0.289899
  · have hc := Article169.C86N03.secant (l:=2) (r:=V₀ 0.27175) (v:=V₀ (size N (d x)))
      (k:=14.36 * 0.289898) (m:=14.36) (by norm_num) (by norm_num [Article169.C86N03.V])
      (by norm_num [Article169.C86N03.V])
      (by unfold Article169.C86N03.V; linarith only [h])
      (by unfold Article169.C86N03.V; linarith only [hl])
      (by norm_num) (by norm_num) (by norm_num [Article169.C86N03.diff])
      (by norm_num [Article169.C86N03.V,Article169.C86N03.diff])
    rw [show 0.499899-0.105*V₀ (size N (d x)) = size N (d x) by unfold Article169.C86N03.V; ring] at hc
    rw [show (0.499899-size N (d x))/0.105 = V₀ (size N (d x)) by unfold Article169.C86N03.V; ring]
    linarith only [hc,Positive54.eps_small]
  rw [buchstabf_le_two _ (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.105)]; linarith only [h] : (0.499899-size N (d x))/0.105 ≤ 2)]
  linarith only [h,Positive54.eps_small]

def total (N : ℕ) (x : ℕ × ℕ) :=
  obs N (d x) + if size N (d x) ≤ 0.297 then err N (d x) else 0

private theorem total_nn (N : ℕ) (x : ℕ × ℕ) : 0 ≤ total N x := by
  unfold total
  rw [Article169.A88N13.seen]
  exact add_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by split; exact abs_nonneg _; exact le_rfl)

private theorem pointwise (hn : threshold ≤ N) (he : Even N) (hx : x ∈ active N) :
    X₀ N * ((14.36*0.289898-14.36*(size N x.1 + size N x.2)) *
      (Z13.a x.1 * Z13.a x.2)) ≤ total N x := by
  obtain ⟨_,_,_,hs,_,_,ht⟩ := region hn (mem_filter.mp hx).1
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  rw [← ht]
  have hf := kernel hn hx
  rw [hs,mul_sub] at hf
  refine le_trans (b:=Article169.A88N13.main false N (d x)) ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      hf
      (by positivity : (0:ℝ) ≤ 1/((d x).totient:ℝ))) hX).trans_eq ?_
    unfold Article169.A81N07.X Article169.A88N13.main Ideal53.price
    ring
  have hh := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (d x) (rad N (d x))).1
  rw [total,ite_eq_left (mem_filter.mp hx).2,Article169.A88N13.err,abs_sub_comm]
  exact (sub_le_iff_le_add'.mp (le_abs_self _)).trans (add_le_add hh le_rfl)

#print axioms error_bound
#print axioms pointwise

def segment (N : ℕ) (a b : ℝ) := ∑ p ∈ strip N a b, ∑ q ∈ late N, total N (p,q)

private theorem sub_strip (hn : threshold ≤ N) {t : ℝ} (h : a ≤ b) (h' : c ≤ t) (hbc : b < c) :
    strip N b c ⊆ strip N a t := by
  rw [(Article169.A86N11.split_interval hn h (hbc.le.trans h')).1,
    (Article169.A86N11.split_interval hn hbc.le h').1]
  exact subset_union_left.trans subset_union_right

private theorem split_segment (hn : threshold ≤ N) (ha : a ≤ b) (hb : b ≤ c) :
    segment N a c = segment N a b + segment N b c := by
  unfold segment
  rw [(Article169.A86N11.split_interval hn ha hb).1,sum_union (Article169.A86N11.split_interval hn ha hb).2]

private theorem cell (hn : threshold ≤ N) (he : Even N) (a b c l r z : ℝ)
    (ha : 0.105 ≤ a) (hb : b ≤ 0.123) (hab : a < b)
    (hc : 0.16675 < c) (hc' : c ≤ 0.1834) (ht : b+c ≤ 0.297)
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (h1 : l + 2/10^12 ≤ log (b/a)) (h2 : r + 2/10^12 ≤ log (c/0.16675))
    (hx : 14.36 * wide 0.16675 c ≤ (14.36*0.289898)*r)
    (hy : 14.36 * wide a b ≤ (14.36*0.289898)*l)
    (hz : z ≤ 14.36*0.289898*(l*r) - 14.36*(wide a b * r + l * wide 0.16675 c)) :
    X₀ N * z ≤ segment N a b := by
  have hu := Article169.A86N11.bounds hn (by linarith only [ha]) hab (by linarith only [hb]) hl h1
  have hv := Article169.A86N11.bounds hn (by norm_num) hc (by linarith only [hc']) hr h2
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hw := Article169.A86N11.plane hu hv (by norm_num : (0:ℝ) ≤ 14.36*0.289898)
    (by norm_num : (0:ℝ) ≤ 14.36) hx hy
  refine le_trans (mul_le_mul_of_nonneg_left (hz.trans hw) hX) ?_
  have sep (f g : ℕ → ℝ) :
      (∑ p ∈ strip N a b, f p) * (∑ q ∈ strip N 0.16675 c, g q) =
        ∑ p ∈ strip N a b, ∑ q ∈ strip N 0.16675 c, f p * g q := by simp only [← mul_sum,← sum_mul]
  simp only [Article169.A86N11.mass,Article169.A86N11.first,segment,sep]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  have hsub : strip N 0.16675 c ⊆ late N := sub_strip hn le_rfl hc' hc
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => total_nn N (p,q)))
  refine sum_le_sum fun q hq => ?_
  have hh : (p,q) ∈ box N := mem_product.mpr ⟨sub_strip hn ha hb hab hp,hsub hq⟩
  have hx' : (p,q) ∈ active N := by
    refine mem_filter.mpr ⟨hh,?_⟩
    rw [(region hn hh).2.2.2.1]
    exact (add_le_add (facts hn hp).2.2.2.le (facts hn hq).2.2.2.le).trans ht
  refine le_trans (le_of_eq ?_) (pointwise hn he hx')
  dsimp
  ring

/- The six second-factor endpoints approximate x+y=0.289899.
The discrepancy is charged only after all six segments have been summed. -/
set_option maxHeartbeats 18000000 in
theorem lower_main (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.000758515 ≤ ∑ x ∈ box N, total N x := by
  have h0 := cell hn he 0.105 0.108 0.1834 0.0281708768 0.0951738749 0.0003257987
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [Article169.A86N11.width]) (by norm_num [Article169.A86N11.width])
    (by norm_num [Article169.A86N11.width])
  have h1 := cell hn he 0.108 0.111 0.1804 0.0273989740 0.0786809227 0.0002142016
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [Article169.A86N11.width]) (by norm_num [Article169.A86N11.width])
    (by norm_num [Article169.A86N11.width])
  have h2 := cell hn he 0.111 0.114 0.1774 0.0266682469 0.0619113849 0.0001276655
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [Article169.A86N11.width]) (by norm_num [Article169.A86N11.width])
    (by norm_num [Article169.A86N11.width])
  have h3 := cell hn he 0.114 0.117 0.1744 0.0259754863 0.0448558265 0.0000645519
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [Article169.A86N11.width]) (by norm_num [Article169.A86N11.width])
    (by norm_num [Article169.A86N11.width])
  have h4 := cell hn he 0.117 0.120 0.1714 0.0253178078 0.0275043212 0.0000233988
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [Article169.A86N11.width]) (by norm_num [Article169.A86N11.width])
    (by norm_num [Article169.A86N11.width])
  have h5 := cell hn he 0.120 0.123 0.1684 0.0246926124 0.0098464169 0.0000028996
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num [Article169.A86N11.width]) (by norm_num [Article169.A86N11.width])
    (by norm_num [Article169.A86N11.width])
  rw [box,sum_product]
  change _ ≤ segment N 0.105 0.123
  rw [split_segment hn (by norm_num : (0.105:ℝ) ≤ 0.108) (by norm_num),
      split_segment hn (by norm_num : (0.108:ℝ) ≤ 0.111) (by norm_num),
      split_segment hn (by norm_num : (0.111:ℝ) ≤ 0.114) (by norm_num),
      split_segment hn (by norm_num : (0.114:ℝ) ≤ 0.117) (by norm_num),
      split_segment hn (by norm_num : (0.117:ℝ) ≤ 0.120) (by norm_num)]
  linarith only [h0,h1,h2,h3,h4,h5,Article169.A81N07.base_lower hn he,P13.hpos (above hn)]

theorem sieve_floor (hn : threshold ≤ N) (he : Even N) :
    0.0079249 * H N ≤ incidence N := by
  have h := lower_main hn he
  rw [show (∑ x ∈ box N, total N x) = incidence N + ∑ x ∈ active N, err N (d x) by
    rw [incidence,active,sum_filter,← sum_add_distrib]; rfl] at h
  linarith only [h,error_bound hn he,Article169.A81N07.base_lower hn he,P13.hpos (above hn)]
#print axioms sieve_floor

def earlySet (N p : ℕ) := (side N).filter fun r => r ∣ N-p
def lateSet (N p : ℕ) := (late N).filter fun q => q ∣ N-p
def hits (N p : ℕ) := ((earlySet N p).card:ℝ) * (lateSet N p).card
def cleanHits (N : ℕ) := ∑ p ∈ Unified77.free N, hits N p

theorem transpose (hn : threshold ≤ N) :
    incidence N = ∑ p ∈ stage N, hits N p := by
  unfold incidence
  simp only [Article169.A88N13.seen]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have eq : ((box N).filter fun x => d x ∣ N-p) = earlySet N p ×ˢ lateSet N p := by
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
  rw [sum_boole,eq,card_product,Nat.cast_mul,hits]

private theorem subsets (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    Disjoint (earlySet N p) (lateSet N p) ∧
    earlySet N p ∪ lateSet N p ⊆ (N-p).primeFactors := by
  constructor
  · refine disjoint_left.mpr fun r h h' => ?_
    linarith only [(facts hn (mem_filter.mp h).1).2.2.2,(facts hn (mem_filter.mp h').1).2.2.1]
  intro r hr
  have ht := (zero_lt_one.trans (mem_filter.mp hp).2.1).ne'
  rcases mem_union.mp hr with h|h <;>
    exact Nat.mem_primeFactors.mpr ⟨(facts hn (mem_filter.mp h).1).1,(mem_filter.mp h).2,ht⟩

private theorem mass_le (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    0.105 * (earlySet N p).card + 0.16675 * (lateSet N p).card ≤ (1:ℝ) := by
  let S := earlySet N p ∪ lateSet N p
  obtain ⟨hd,hs⟩ := subsets hn hp
  have h (r : ℕ) (hr : r ∈ S) : r.Prime := Nat.prime_of_mem_primeFactors (hs hr)
  have h1 : (∏ r ∈ S, r) ∣ N-p :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd (N-p))
  have h2 : (0:ℝ) < ∏ r ∈ S, (r:ℝ) :=
    prod_pos (fun r hr => Nat.cast_pos.mpr (h r hr).pos)
  have h3 : ∑ r ∈ S, log r ≤ log N := by
    rw [← log_prod (fun r hr => (Nat.cast_pos (α:=ℝ) |>.mpr (h r hr).pos).ne')]
    apply log_le_log h2
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr ((Nat.le_of_dvd (zero_lt_one.trans (mem_filter.mp hp).2.1) h1).trans
      (Nat.sub_le N p))
  have hsum : ∑ r ∈ S, size N r ≤ 1 := by
    unfold size
    rw [← sum_div,div_le_iff₀ (by linarith only [Grid80.tall hn] : 0 < log N),one_mul]
    exact h3
  unfold S at hsum
  rw [sum_union hd] at hsum
  have h4 := sum_le_sum (s:=earlySet N p) fun r hr => (facts hn (mem_filter.mp hr).1).2.2.1
  have h5 := sum_le_sum (s:=lateSet N p) fun r hr => (facts hn (mem_filter.mp hr).1).2.2.1
  rw [sum_const,nsmul_eq_mul] at h4 h5
  linarith only [hsum,h4,h5]

private theorem caps (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    hits N p ≤ 7 * ((lateSet N p).card:ℝ) ∧ hits N p ≤ 35 := by
  have hm := mass_le hn hp
  have hl := Nat.cast_nonneg (α:=ℝ) (lateSet N p).card
  have he := Nat.cast_nonneg (α:=ℝ) (earlySet N p).card
  by_cases hz : (lateSet N p).card = 0
  · simp [hits,hz]
  have hz' : (1:ℝ) ≤ (lateSet N p).card := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  have hle : ((earlySet N p).card:ℝ) < 8 := by linarith only [hm,hz']
  have hll : ((lateSet N p).card:ℝ) < 6 := by linarith only [hm,he]
  have h1 : (earlySet N p).card < 8 := by exact_mod_cast hle
  have h2 : (lateSet N p).card < 6 := by exact_mod_cast hll
  have h3 := mul_le_mul_of_nonneg_right
    (show ((earlySet N p).card:ℝ) ≤ 7 by exact_mod_cast (show (earlySet N p).card ≤ 7 by omega)) hl
  exact ⟨h3,h3.trans (by
    have : ((lateSet N p).card:ℝ) ≤ 5 := by exact_mod_cast (show (lateSet N p).card ≤ 5 by omega)
    linarith only [this])⟩

private theorem tiny (hn : threshold ≤ N) (hp : p ∈ missed N)
    (hh : 0 < hits N p) : N-p ≤ Side75A09.cutoff N := by
  obtain ⟨ha,hc⟩ := mem_inter.mp (mem_sdiff.mp hp).1
  have hlen : (N-p).primeFactorsList.length ≤ 2 := by
    rcases (A81N07.two_only hp).1 with h|⟨a,b,pa,pb,_,e⟩
    · simp [Nat.primeFactorsList_prime h]
    rw [e,(Nat.perm_primeFactorsList_mul pa.ne_zero pb.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime pa,Nat.primeFactorsList_prime pb]
  obtain ⟨hk,hsize⟩ := BG19.clean_sizes hc
  have h1 : 0 < (earlySet N p).card := by
    by_contra! h
    simp [hits,Nat.eq_zero_of_le_zero h] at hh
  have h2 : 0 < (lateSet N p).card := by
    by_contra! h
    simp [hits,Nat.eq_zero_of_le_zero h] at hh
  obtain ⟨hd,hs⟩ := subsets hn (mem_filter.mp ha).1
  have hw := card_union_of_disjoint hd
  have eq := eq_of_subset_of_card_le hs (by omega)
  rw [← eq,sum_union hd] at hsize
  have hc' := congrArg Finset.card eq
  have hz := sum_le_sum (s:=earlySet N p) fun r hr => (facts hn (mem_filter.mp hr).1).2.2.2.le
  have hz' := sum_le_sum (s:=lateSet N p) fun r hr => (facts hn (mem_filter.mp hr).1).2.2.2.le
  rw [sum_const,show (earlySet N p).card = 1 by omega,one_smul] at hz
  rw [sum_const,show (lateSet N p).card = 1 by omega,one_smul] at hz'
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hu : log (N-p : ℕ) < 0.3065 * log N :=
    (div_lt_iff₀ hL).mp (show size N (N-p) < 0.3065 by linarith only [hz,hz',hsize])
  by_contra! hn'
  have h := log_le_log (by positivity : (0:ℝ) < Side75A09.cutoff N + 1)
    (show (Side75A09.cutoff N:ℝ) + 1 ≤ (N-p:ℕ) by exact_mod_cast Nat.succ_le_of_lt hn')
  have he := Side75A09.improved_edge hn
  unfold Side75A09.edge b170 at he
  linarith only [hL,hu,h,he]

theorem clean_floor (hn : threshold ≤ N) (he : Even N) :
    0.007924899 * H N ≤ cleanHits N := by
  let S := (missed N).filter fun p => 0 < hits N p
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
  have hs : selected N ⊆ stage N := inter_subset_left
  have hex : stage N \ selected N ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hc => h' (mem_inter.mpr ⟨h,hc⟩)⟩
  have hb : (∑ p ∈ stage N \ selected N, hits N p) ≤ 35 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg hex (fun _ _ _ => by unfold hits; positivity)).trans ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hp => (caps hn (mem_sdiff.mp hp).1).2
  have hm : (∑ p ∈ missed N, hits N p) ≤ 35 * S.card := by
    rw [show (S.card:ℝ) = ∑ _p ∈ S, (1:ℝ) by simp]
    unfold S
    rw [sum_filter,mul_sum]
    refine sum_le_sum fun p hp => ?_
    split
    · rw [mul_one]
      exact (caps hn (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hp).1).1).1).2
    rename_i h
    rw [mul_zero]
    exact le_of_not_gt h
  have h1 := sum_sdiff (f:=hits N) hs
  have h2 := sum_sdiff (f:=hits N) (Article169.A81N07.free_sub hn)
  unfold cleanHits
  unfold missed at hm
  have heq := transpose hn
  linarith only [h1,h2,hb,hm,heq,sieve_floor hn he,BN09.exceptional_card hn,ht,P13.hpos (above hn)]

#print axioms transpose
#print axioms clean_floor

open private Article169.A79N07.off_pay from A79N07
open private Article169.C86N02.rate_nn from C86N02

private theorem late_sub (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    lateSet N p ⊆ A79N07.others N p \ C86N02.marks N p := by
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  intro r hr
  obtain ⟨h,hd⟩ := mem_filter.mp hr
  obtain ⟨pr,_,hl,_⟩ := facts hn h
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨pr,hd,(zero_lt_one.trans (mem_filter.mp hv).2.1).ne'⟩,?_⟩,?_⟩
  · intro hx
    have h' := (mem_filter.mp hx).1
    rw [Article169.BQ01.other_eq] at h'
    rcases mem_union.mp h' with h1|h2
    · have ht := Article169.Next75A18.limits hn (by decide : 1 < 16) h1
      norm_num [Range52.edge,Tables.edges,List.getD] at ht
      linarith only [ht,hl]
    have ht := Article169.Next75A18.limits hn (by decide : 2 < 16) h2
    norm_num [Range52.edge,Tables.edges,List.getD] at ht
    linarith only [ht,hl]
  intro hx
  exact (facts hn (mem_filter.mp hx).1).2.2.2.not_ge hl

def high (N p : ℕ) := ∑ r ∈ (N-p).primeFactors, max 0 (size N r - 0.2945)
def defect (N p : ℕ) :=
  0.2945 * (((N-p).primeFactorsList.length:ℝ)-4) + (1-size N (N-p)) + high N p
def blank (N p : ℕ) : Prop := Base60.b N p = 0 ∧ u N p = 0

/-- The unmarked negative mass keeps the whole logarithmic deficit
and all overshoots above 0.2945. -/
theorem blank_formula (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) (hb : blank N p) :
    -A85N11.adjusted N p = defect N p := by
  have hc := Support77.clean hn hf
  have hv := (mem_inter.mp hc).1
  have he := card_eq_zero.mp ((BQ01.card hv).symm.trans hb.1)
  have hy : countAt N p 2 = 0 := by
    have := Article169.BQ16.side_eq hv
    unfold blank at hb
    omega
  obtain ⟨hk,hs⟩ := BG19.clean_sizes hc
  have hr (r : ℕ) : pay N r = 0.2945 - size N r + max 0 (size N r - 0.2945) := by
    unfold pay y
    rw [max_def,max_def]
    split_ifs <;> linarith
  rw [A85N11.adjusted_eq hf hn,Exact78.raw,Article169.A79N07.off_pay,he,sum_empty]
  simp only [score,cost,defect,high,hr,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hk,hs]
  norm_num [A81N07.hits,hb.1,hy,Nat.choose]
  ring

private theorem size_lt (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) : size N (N-p) < 1 := by
  have hm := mem_filter.mp (mem_inter.mp (Support77.clean hn hf)).1
  have hpr := (mem_filter.mp (mem_filter.mp hm.1).1).2
  have hlt := mem_range.mp (mem_filter.mp (mem_filter.mp hm.1).1).1
  have hN := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  rw [size,div_lt_one (log_pos (by exact_mod_cast hm.2.1.trans hN))]
  exact log_lt_log (by exact_mod_cast zero_lt_one.trans hm.2.1) (by exact_mod_cast hN)

theorem high_rank (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) (hb : blank N p)
    (hk : 4 ≤ (N-p).primeFactorsList.length) :
    keep N p = defect N p ∧
    0.2945 * (((N-p).primeFactorsList.length:ℝ)-4) + high N p < keep N p := by
  have h : (4:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast hk
  have hh : 0 ≤ high N p := sum_nonneg fun _ _ => le_max_left _ _
  have hd : 0 < defect N p := by
    unfold defect
    linarith only [h,hh,size_lt hn hf]
  rw [keep,ite_eq_left (show Base60.b N p = 0 ∧ u N p = 0 from hb),blank_formula hn hf hb,max_eq_left hd.le]
  refine ⟨rfl,?_⟩
  unfold defect
  linarith only [size_lt hn hf]

private theorem nonearly (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) (hb : blank N p) :
    hits N p = 0 := by
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have h := (Article169.A81N07.side_cnt hn hv).trans hb.1
  have hs : side N ⊆ A81N07.left N :=
    sub_strip hn le_rfl (by norm_num) (by norm_num)
  have hw : (earlySet N p).card ≤ 0 := le_trans
    (card_le_card (filter_subset_filter (fun r => r ∣ N-p) hs)) h.le
  rw [hits,Nat.eq_zero_of_le_zero hw,Nat.cast_zero,zero_mul]

/-- The subtractions below pay only the proved pair incidence.
Every part of the unused late prime weight is retained. -/
def unmarked (N : ℕ) := (Unified77.free N).filter (blank N)
def negative (N : ℕ) := ∑ p ∈ unmarked N, max (defect N p) 0
def other (N p : ℕ) := ∑ q ∈ (A79N07.others N p \ C86N02.marks N p) \ lateSet N p, pay N q
def unspent (N p : ℕ) := other N p + (∑ q ∈ lateSet N p, (0.1834 - size N q)) +
  (0.1111 / 7) * (7 * ((lateSet N p).card:ℝ) - hits N p)
def remainder (N : ℕ) := ∑ p ∈ Unified77.free N with ¬ blank N p, unspent N p

theorem unspent_nn (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0 ≤ unspent N p := by
  have h := (caps hn (mem_inter.mp (Support77.clean hn hf)).1).1
  exact add_nonneg (add_nonneg (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)
    (sum_nonneg fun _ hq => sub_nonneg.mpr (facts hn (mem_filter.mp hq).1).2.2.2.le))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr h))

theorem late_formula (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    latePay N p = 0.1111 / 7 * hits N p + unspent N p := by
  have hq : ∑ q ∈ lateSet N p, pay N q =
      ∑ q ∈ lateSet N p, (0.2945 - size N q) := by
    refine sum_congr rfl fun q h => ?_
    exact max_eq_right (by unfold y; linarith only [(facts hn (mem_filter.mp h).1).2.2.2])
  rw [unspent,other,sum_sdiff_eq_sub (late_sub hn hf),hq,latePay]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem exact_payment (hn : threshold ≤ N) :
    (∑ p ∈ Unified77.free N, keep N p) =
      negative N + remainder N + (0.1111 / 7) * cleanHits N := by
  rw [negative,unmarked,remainder,cleanHits,sum_filter,sum_filter,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hf => ?_
  by_cases hb : blank N p
  · rw [keep,ite_eq_left (show Base60.b N p = 0 ∧ u N p = 0 from hb),ite_eq_left hb,ite_eq_right (not_not.mpr hb),nonearly hn hf hb,
      blank_formula hn hf hb]
    ring
  rw [keep,ite_eq_right (show ¬ (Base60.b N p = 0 ∧ u N p = 0) from hb),ite_eq_right hb,ite_eq_left hb,late_formula hn hf]
  ring

theorem keep_floor (hn : threshold ≤ N) (he : Even N) :
    0.00012577946 * H N + negative N + remainder N ≤
      ∑ p ∈ Unified77.free N, keep N p := by
  linarith only [exact_payment hn,clean_floor hn he,P13.hpos (above hn)]

def reserve (N : ℕ) := negative N + remainder N + 0.0115 * Fine66.cube N 2 +
  0.356 * A78N17.plus00 N + A88N14.reserve N + 0.178 * A79N13.anchorErr N +
  (∑ p ∈ stage N \ Unified77.free N, C86N02.debit N p) + Cut87.bill N (A88N11.removed N)

theorem reserve_ge (hn : threshold ≤ N) (he : Even N) : negative N ≤ reserve N - remainder N := by
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hd : 0 ≤ ∑ p ∈ stage N \ Unified77.free N, C86N02.debit N p :=
    sum_nonneg fun _ _ => sum_nonneg fun _ h => Article169.C86N02.rate_nn hn (mem_filter.mp h).1
  unfold reserve
  linarith only [hc,hd,A78N17.plus_nonneg N,A88N14.reserve_nn hn he,
    A79N13.anchorErr_nonneg N,A88N11.removed_nn N]

theorem reserve_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ reserve N := by
  have hn0 : 0 ≤ negative N := sum_nonneg fun _ _ => le_max_right _ _
  have hr : 0 ≤ remainder N := sum_nonneg fun p hp => unspent_nn hn (mem_filter.mp hp).1
  linarith only [reserve_ge hn he,hr,hn0]

theorem saved_with_reserve (hn : threshold ≤ N) (he : Even N) :
    0.00026476368389 * H N + reserve N ≤ Bill88.saved N := by
  unfold reserve Bill88.saved A88N11.signedSaving
  linarith only [keep_floor hn he,A88N14.credit hn]

theorem saved_floor (hn : threshold ≤ N) (he : Even N) :
    0.00026476368389 * H N ≤ Bill88.saved N := by
  linarith only [saved_with_reserve hn he,reserve_nn hn he]

theorem net_bound (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + reserve N ≤ 0.80711443631611 * H N := by
  linarith only [Bill88.absolute hn he,saved_with_reserve hn he]

#print axioms high_rank
#print axioms exact_payment
#print axioms saved_with_reserve
#print axioms saved_floor
#print axioms net_bound

/- The side and middle primes share a single logarithmic budget.
   Reprice the mixed moment while keeping the late refund intact. -/
namespace Sharp
open A88N11 (cap fee signedSaving)
open Cut87 (bill)
open A85N11 (adjusted)
open private Article169.A88N11.cap_nn from A88N11

theorem log_mass (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    10500 * Base60.b N p + 13450 * u N p + 16675 * (lateSet N p).card ≤ 100000 := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  let L := (A81N07.left N).filter fun r => r ∣ N-p
  let R := (A81N07.right N).filter fun r => r ∣ N-p
  have hd : Disjoint L R := by
    refine disjoint_left.mpr fun r h h' => ?_
    exact (facts hn (mem_filter.mp h).1).2.2.2.not_ge (facts hn (mem_filter.mp h').1).2.2.1
  have hd' : Disjoint (L ∪ R) (lateSet N p) := by
    refine disjoint_left.mpr fun r h h' => ?_
    have hu := (facts hn (mem_filter.mp h').1).2.2.1
    rcases mem_union.mp h with h|h
    · linarith only [hu,(facts hn (mem_filter.mp h).1).2.2.2]
    exact (facts hn (mem_filter.mp h).1).2.2.2.not_ge hu
  have hsub : L ∪ R ∪ lateSet N p ⊆ (N-p).primeFactors := by
    intro r hr
    have ht := (zero_lt_one.trans (mem_filter.mp hs).2.1).ne'
    simp only [mem_union] at hr
    rcases hr with (h|h)|h <;>
      exact Nat.mem_primeFactors.mpr ⟨(facts hn (mem_filter.mp h).1).1,(mem_filter.mp h).2,ht⟩
  have hsum : ∑ r ∈ L ∪ R ∪ lateSet N p, size N r ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (f:=size N) (fun r _ _ => div_nonneg (log_natCast_nonneg r) (log_natCast_nonneg N))).trans ?_
    rw [(BG19.clean_sizes (Support77.clean hn hf)).2]
    exact (size_lt hn hf).le
  rw [sum_union hd',sum_union hd] at hsum
  have ht := sum_le_sum (s:=lateSet N p) fun r hr => (facts hn (mem_filter.mp hr).1).2.2.1
  rw [sum_const,nsmul_eq_mul] at ht
  have hl := sum_le_sum (s:=L) fun r hr => (facts hn (mem_filter.mp hr).1).2.2.1
  have hu := sum_le_sum (s:=R) fun r hr => (facts hn (mem_filter.mp hr).1).2.2.1
  rw [sum_const,nsmul_eq_mul,show L.card = Base60.b N p from Article169.A81N07.side_cnt hn hs] at hl
  rw [sum_const,nsmul_eq_mul,show R.card = u N p from Article169.A81N07.mid_cnt hn p] at hu
  exact_mod_cast (show 10500 * (Base60.b N p:ℝ) + 13450 * (u N p:ℝ) + 16675 * ((lateSet N p).card:ℝ) ≤ 100000 by linarith only [hsum,hl,hu,ht])

def boost (N p : ℕ) := max 0 (0.037033 * hits N p - 0.1111 * (lateSet N p).card)
def extra (N : ℕ) := ∑ p ∈ Unified77.free N, boost N p

private theorem table : ∀ b ∈ range 10, ∀ t ∈ range 8, ∀ l ∈ range 6,
    10500*b+13450*t+16675*l ≤ 100000 → 1 ≤ b →
    178000 + 55625*(b*t) + 178000*b.choose 2 + 37033*(b*l) ≤
      178000*b + 178000*b.choose 3 + 178000*t + 111100*l := by
  decide +kernel

theorem signed_row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    C86N02.row N p + A88N11.fee N p + keep N p + 0.055625 * A81N07.hits N p + boost N p ≤
      (if p ∈ C86N01.blank N then adjusted N p else 0) + cap N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hsub : Article169.B89N11.side N ⊆ A81N07.left N :=
    sub_strip hn le_rfl (by norm_num) (by norm_num)
  have he : (earlySet N p).card ≤ Base60.b N p := le_trans
    (card_le_card (filter_subset_filter (fun r => r ∣ N-p) hsub)) (Article169.A81N07.side_cnt hn hs).le
  have hl : hits N p ≤ (Base60.b N p : ℝ) * (lateSet N p).card :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg _)
  unfold boost
  rcases le_total (0.037033 * hits N p - 0.1111 * (lateSet N p).card) 0 with hz|hz
  · rw [max_eq_left hz,add_zero]
    have hp := A88N11.signed_row hn hf
    by_cases hb : Base60.b N p = 0
    · simpa only [A81N07.hits,hb,Nat.cast_zero,zero_mul,mul_zero] using hp
    have hm := log_mass hn hf
    have ht := Nat.cast_le (α:=ℝ) |>.mpr
      (table (Base60.b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
        0 (by decide) (by omega) (by omega))
    push_cast at ht
    have hnb : p ∉ C86N01.blank N := fun h => hb (mem_filter.mp h).2.1
    rw [ite_eq_right hnb]
    simp [C86N02.row,A88N11.fee,keep,cap,A81N07.hits,hb]
    linarith only [ht]
  rw [max_eq_right hz]
  by_cases hb : Base60.b N p = 0
  · have hh : hits N p = 0 := by rw [hits,show (earlySet N p).card = 0 by omega,Nat.cast_zero,zero_mul]
    have hp := A88N11.signed_row hn hf
    simp only [A81N07.hits,hb,hh,Nat.cast_zero,zero_mul,mul_zero] at hp ⊢
    linarith only [hp,Nat.cast_nonneg (α:=ℝ) (lateSet N p).card]
  have hm := log_mass hn hf
  have ht := Nat.cast_le (α:=ℝ) |>.mpr
    (table (Base60.b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
      (lateSet N p).card (mem_range.mpr (by omega)) hm (by omega))
  push_cast at ht
  have hnb : p ∉ C86N01.blank N := fun h => hb (mem_filter.mp h).2.1
  rw [ite_eq_right hnb]
  simp [C86N02.row,A88N11.fee,keep,cap,A81N07.hits,hb]
  linarith only [ht,hl]

private theorem paid (hn : threshold ≤ N) :
    Close87.left N + signedSaving N + extra N + 0.178 * A86N11.countPairs N +
      0.055625 * (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤
      Cut87.bill N (C86N01.blank N) + ∑ p ∈ stage N, cap N p := by
  have hs : Unified77.free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have ht : Unified77.free N ⊆ V20.survivors N :=
    fun _ hf => (mem_inter.mp (Support77.clean hn hf)).1
  have hc := sum_le_sum_of_subset_of_nonneg hs (f:=cap N)
    (fun p hp _ => Article169.A88N11.cap_nn (mem_filter.mp hp).1)
  have hb : (Unified77.free N).filter (fun p => p ∈ C86N01.blank N) = C86N01.blank N := by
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
  unfold Close87.left Panel87.credit signedSaving Cut87.bill extra
  linarith only [h,hc,hx,heq]

theorem side (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + signedSaving N + extra N ≤ Cut87.bill N (C86N01.blank N) + 0.40914922 * H N := by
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
    Cut87.bill N (Cut87.plain N \ C86N01.blank N) - Panel87.credit N + signedSaving N + extra N ≤
      0.40914922 * H N := by
  have hs : C86N01.blank N ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
    have := (mem_filter.mp h).2.2
    omega
  unfold Cut87.bill
  rw [sum_sdiff_eq_sub hs]
  have h := side hn he
  change Cut87.bill N (Cut87.plain N) - Panel87.credit N + signedSaving N + extra N ≤
    Cut87.bill N (C86N01.blank N) + 0.40914922 * H N at h
  unfold Cut87.bill at h
  linarith only [h]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Bill88.saved N + extra N ≤ 0.80665042 * H N := by
  have h : A88N11.inner N ⊆ A88N10.target N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨hr,(mem_filter.mp hb).2.1⟩
  have ht : bill N (A88N11.inner N) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg h fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  unfold Bill88.saved
  linarith only [A88N10.zero_bill hn he,marked hn he,A88N11.panel_split N,ht]

theorem net (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + reserve N ≤ 0.80638565631611 * H N := by
  have h : 0 ≤ extra N := sum_nonneg fun _ _ => le_max_left _ _
  linarith only [absolute hn he,saved_with_reserve hn he,h]

theorem boosted (hn : threshold ≤ N) (he : Even N) :
    0.000432467008557 * H N + (reserve N - remainder N) ≤ Bill88.saved N + extra N := by
  have hh : 0.037033 * cleanHits N ≤ (∑ p ∈ Unified77.free N, keep N p) + extra N - negative N := by
    rw [le_sub_iff_add_le,cleanHits,negative,unmarked,sum_filter,mul_sum,extra,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    by_cases h : blank N p
    · rw [ite_eq_left h,nonearly hn hp h,keep,ite_eq_left (show Base60.b N p = 0 ∧ u N p = 0 from h),
        blank_formula hn hp h]
      linarith only [show 0 ≤ boost N p from le_max_left _ _]
    rw [ite_eq_right h,keep,ite_eq_right (show ¬ (Base60.b N p = 0 ∧ u N p = 0) from h),late_formula hn hp]
    have ho : 0 ≤ other N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    have hs : 0 ≤ ∑ q ∈ lateSet N p, (0.1834 - size N q) :=
      sum_nonneg fun _ hq => sub_nonneg.mpr (facts hn (mem_filter.mp hq).1).2.2.2.le
    unfold unspent boost
    linarith only [ho,hs,le_max_right (0:ℝ) (0.037033 * hits N p - 0.1111 * (lateSet N p).card)]
  unfold reserve Bill88.saved A88N11.signedSaving
  linarith only [hh,clean_floor hn he,A88N14.credit hn]

theorem final_net (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + (reserve N - remainder N) ≤ 0.806217952991443 * H N := by
  linarith only [absolute hn he,boosted hn he]

def excess (N : ℕ) := ∑ p ∈ unmarked N,
    max (((N-p).primeFactorsList.length:ℝ) - 4) 0

theorem rank_credit (hn : threshold ≤ N) :
    0.2945 * excess N ≤ negative N := by
  rw [excess,negative,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hi : 0 ≤ high N p := sum_nonneg fun _ _ => le_max_left _ _
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.2945),mul_zero]
  refine max_le_max ?_ le_rfl
  unfold defect
  linarith only [hi,size_lt hn (mem_filter.mp hp).1]

theorem ranked (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + 0.2945 * excess N ≤ 0.806217952991443 * H N := by
  linarith only [final_net hn he,reserve_ge hn he,rank_credit hn]

theorem bound (hn : threshold ≤ N) (he : Even N) :
    Close87.net N ≤ 0.806217952991443 * H N := by
  have h : 0 ≤ excess N := sum_nonneg fun _ _ => le_max_right _ _
  linarith only [h,ranked hn he]

theorem budget (hn : threshold ≤ N) (he : Even N) :
    reserve N - remainder N + A88N14.unusedError N <
      0.573386341220637659 * H N + 0.178 * Close86.gap N := by
  linarith only [Bill88.panel hn he,final_net hn he]

#print axioms ranked
#print axioms bound
#print axioms budget
#print axioms boosted
#print axioms final_net
#print axioms log_mass
#print axioms signed_row
#print axioms absolute
#print axioms net
end Sharp
end Article169.B89N11
