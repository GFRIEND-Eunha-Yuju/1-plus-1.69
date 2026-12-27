import Close88
import A88N02
import A88N19
import C86N19
import C86N03
/-! A lower sieve for two simultaneous medium marks. We charge their
multiplicity against the negative part of the signed row only once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.B89N13
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (stage u left)
open A85N11 (live adjusted returned)

open private Article169.A81N07.region Article169.A81N07.facts Article169.A81N07.X Article169.A81N07.base_lower
 Article169.A81N07.rad Article169.A81N07.free_sub Article169.A81N07.moment Article169.A81N07.stage_eq
 Article169.A81N07.side_cnt Article169.A81N07.mid_cnt Article169.A81N07.cnt
 Article169.A81N07.small_price Article169.A81N07.rank_price from A81N07
open private Article169.A85N11.Shift.corrected from A85N11
open private Article169.A78N02.scale Article169.A78N02.pair_info Article169.A78N02.side_facts
 Article169.A78N02.bounds from A78N02
open private Article169.B86N11.left_upper Article169.B86N11.wt from B86N11
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.BN05.start from Route58.N05
variable {N p q : ℕ} {t : Finset ℕ}
local notation "rad" => Article169.A81N07.rad
local notation "X₀" => Article169.A81N07.X
attribute [local irreducible] Mertens52.eps
open private Article169.A85N11.Shift.injective_sum from A85N11
open private Article169.BQ05.collect Article169.BQ05.mass_lower Article169.BQ05.erased
 Article169.BQ05.split_sum from Route60.Q05
open private Article169.A86N11.split_interval from A86N11
open private Article169.Next75A19.strip from Next75A19

private def obs (N d : ℕ) := V04.restricted N 0.105 (fun _ => 1) d
private def main (up : Bool) (N d : ℕ) := Ideal53.price up N d 0.105 (rad N d) (T09.X N)
private def err (up : Bool) (N d : ℕ) :=
  |Kernel53.test up N d 0.105 (rad N d) (Kernel53.realAP N) - main up N d|

private theorem discrepancy (hn : threshold ≤ N) (he : Even N) (up : Bool) (S : Finset ℕ)
    (hf : ∀ m ∈ S, 0 < m ∧ m.Coprime N ∧ Ideal53.separated N m 0.105)
    (hu : ∀ m ∈ S, size N m ≤ 0.3108)
    (ht : (∑ m ∈ S, (1:ℝ)/m.totient) ≤ 1) :
    (∑ m ∈ S, err up N m) ≤ 0.000187 * H N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hb := a.cost
  have hp := P13.hpos (above hn)
  have hs : ∀ m ∈ S, (m:ℝ) * Kernel53.level N 0.105 (rad N m) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro m hm
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    have hq : (N:ℝ)^size N m = m := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast (hf m hm).1)]
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899 - size N m by linarith only [hu m hm]))]
    calc
      _ = (N:ℝ)^size N m * (N:ℝ)^(0.499899 - size N m) := by rw [hq]
      _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]
  unfold err main
  rcases a.spec with h|⟨hm,_⟩
  · have ht0 : totalErr N ≤ 0.000186 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    obtain ⟨hi,hsub⟩ := Article169.A85N11.Shift.injective_sum hn 0.105 (by norm_num)
      1 0 up S (rad N) hf hs
    have hj : (∑ m ∈ S, |Ux17.E N m|) ≤ totalErr N :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    have hk : (∑ m ∈ S, |Kernel53.test up N m 0.105 (rad N m) (Kernel53.realAP N) -
        Ux17.center up N m 0.105 (rad N m)|) ≤ totalErr N := by
      simp only [Bias79.error,Bias79.rest,Bias79.bias,ite_self,sub_zero,
        zero_div] at hi
      refine le_trans ?_ hi
      exact sum_le_sum fun m hm => by rw [Ux17.test_eq (hf m hm).2.2]
    refine le_trans ?_ ((add_le_add hk (mul_le_mul_of_nonneg_left hj
      (by norm_num : (0:ℝ) ≤ 0.000001))).trans (by linarith only [ht0,hp]))
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun m hm => ?_
    refine (abs_sub_le _ (Ux17.center up N m 0.105 (rad N m)) _).trans (add_le_add le_rfl ?_)
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_right (A81N07.small_beta hn he (by norm_num) (by norm_num) up _)
      (abs_nonneg _)
  refine (Article169.A85N11.Shift.corrected hn he hm up S (rad N) hf hs).trans ?_
  have hk : 0 ≤ 1/10^8 * (T09.X N * Q11.density (small N 0.105)) :=
    mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le)
  linarith only [hb,hp,mul_le_of_le_one_right hk ht,Article169.A78N02.scale hn he]


open private Article169.A85N11.Shift.one_strip from A85N11
open private Article169.A77N01.log_down from A77N01
open private Article169.C86N03.secant Article169.C86N03.V Article169.C86N03.diff from C86N03
local notation "V₀" => Article169.C86N03.V
local notation "strip" => Article169.Next75A19.strip

def band (N : ℕ) := strip N 0.1345 0.1554
def hits (N p : ℕ) := (band N).filter fun q => q ∣ N-p
def pairs (N : ℕ) := (band N).powersetCard 2
def weight (N : ℕ) (t : Finset ℕ) := 1 - 8.6 * ((∑ q ∈ t, size N q) - 0.269)
def load (N p : ℕ) := ∑ t ∈ (hits N p).powersetCard 2, weight N t
def two (N : ℕ) := ∑ p ∈ stage N, load N p

private theorem side_facts (hn : threshold ≤ N) (hp : p ∈ band N) :
    p.Prime ∧ p.Coprime N ∧ 0.105 ≤ size N p ∧ size N p < 0.1554 := by
  obtain ⟨pr,h,l,u⟩ := Article169.A81N07.facts hn hp
  exact ⟨pr,h,by linarith only [l],u⟩

private theorem pair_info (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    0 < modulus t ∧ (modulus t).Coprime N ∧ Ideal53.separated N (modulus t) 0.105 ∧
    size N (modulus t) = ∑ q ∈ t, size N q := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨q,r,hqr,rfl⟩ := card_eq_two.mp hc
  obtain ⟨pq,hq,lq,_⟩ := side_facts hn (hs (mem_insert_self _ _))
  obtain ⟨pr,hr,lr,_⟩ := side_facts hn (hs (mem_insert_of_mem (mem_singleton_self _)))
  rw [modulus,prod_pair hqr,sum_pair hqr]
  refine ⟨Nat.mul_pos pq.pos pr.pos,hq.mul_left hr,fun d hd =>
    (V04.coprime_small pq lq d hd).mul_left (V04.coprime_small pr lr d hd),?_⟩
  unfold size
  rw [Nat.cast_mul,log_mul (by exact_mod_cast pq.ne_zero) (by exact_mod_cast pr.ne_zero),add_div]

theorem incident_pairs (hn : threshold ≤ N) (p : ℕ) :
    ((pairs N).filter fun t => modulus t ∣ N-p) = (hits N p).powersetCard 2 := by
    ext t
    rw [mem_filter,pairs,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,hc⟩,hd⟩
      have he := (Q10.forall_dvd_iff_prod_dvd t _ (fun q hq => (side_facts hn (hs hq)).1)).mpr hd
      exact ⟨fun q hq => mem_filter.mpr ⟨hs hq,he q hq⟩,hc⟩
    · rintro ⟨hs,hc⟩
      have hi : t ⊆ band N := hs.trans (filter_subset _ _)
      exact ⟨⟨hi,hc⟩,(Q10.forall_dvd_iff_prod_dvd t _ (fun q hq => (side_facts hn (hi hq)).1)).mp
        fun q hq => (mem_filter.mp (hs hq)).2⟩

private theorem seen (m : ℕ) : obs N m =
    ∑ p ∈ stage N, if m ∣ N-p then (1:ℝ) else 0 := by
  rw [obs,← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold indicator V04.mark
  split_ifs <;> ring

theorem switch_two (hn : threshold ≤ N) :
    two N = ∑ t ∈ pairs N, weight N t * obs N (modulus t) := by
  simp only [seen,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm,two]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter,incident_pairs hn]; rfl

private theorem log_level (hn : threshold ≤ N) {m : ℕ} (hu : size N m ≤ 0.3108) :
    log (Kernel53.level N 0.105 (rad N m)) / log (Core53.z N 0.105) =
      (0.499899-size N m)/0.105 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
    (show 0.105 ≤ 0.499899-size N m by linarith only [hu])),
    log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
  field_simp [(log_pos hN).ne']


private theorem size_pair (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    0.269 ≤ size N (modulus t) ∧ size N (modulus t) ≤ 0.3108 := by
  rw [(pair_info hn ht).2.2.2]
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  rw [sum_pair hpq]
  obtain ⟨_,_,hl,hu⟩ := Article169.A81N07.facts hn (hs (mem_insert_self _ _))
  obtain ⟨_,_,hl',hu'⟩ := Article169.A81N07.facts hn (hs (mem_insert_of_mem (mem_singleton_self _)))
  constructor <;> linarith

private theorem pos (hn : threshold ≤ N) (hp : p ∈ band N) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (side_facts hn hp).1.one_le))

private theorem axis (hn : threshold ≤ N) : (∑ q ∈ band N, Z13.a q) ≤ 1 ∧
    (∑ q ∈ band N, size N q * Z13.a q) ≤ 0.0209 + 1/10^12 := by
  refine ⟨Article169.A85N11.Shift.one_strip hn (by norm_num) (by norm_num) (by norm_num),?_⟩
  have hx : (∑ q ∈ band N, size N q * Z13.a q) ≤ 0.1554-0.1345 + 1/10^12 := by
    simpa only [band,size,Z13.a,mul_one_div] using
      Article169.A81N07.moment hn (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.1554)
  linarith only [hx]

private theorem tot2 {r : ℕ} (hn : threshold ≤ N) (hp : p ∈ band N) (hr : r ∈ band N) (hnr : p ≠ r) :
    1 / ((modulus {p,r}).totient:ℝ) = Z13.a p * Z13.a r := by
  have hh : ∀ q ∈ ({p,r} : Finset ℕ), q.Prime := by
    simp [(side_facts hn hp).1,(side_facts hn hr).1]
  rw [← Z13.rho_eq hh,Y05.rho,prod_pair hnr]

private theorem mass2 (hn : threshold ≤ N) :
    (∑ t ∈ pairs N, (1:ℝ)/(modulus t).totient) ≤ 1 := by
  have h := Article169.BQ05.collect (band N) (fun p q => -(Z13.a p * Z13.a q))
    (fun t => -(1 / ((modulus t).totient:ℝ))) (by
      intro p hp q hq hne
      rw [tot2 hn hp hq hne]
      exact add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg (pos hn hq) (pos hn hp))))
  have ht : (∑ p ∈ band N, ∑ q ∈ (band N).erase p, Z13.a p * Z13.a q) ≤ 1 := by
    refine le_trans ?_ ((axis hn).1.trans (by norm_num))
    refine sum_le_sum fun p hp => ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (pos hn hp) ((sum_le_sum_of_subset_of_nonneg
      (erase_subset p (band N)) (fun q hq _ => pos hn hq)).trans ((axis hn).1.trans (by norm_num)))
  simp only [sum_neg_distrib,neg_le_neg_iff] at h
  exact h.trans ht

private theorem pair_err (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ pairs N, err false N (modulus t)) ≤ 0.000187 * H N := by
  have inj : Set.InjOn modulus ↑(pairs N) :=
    V11.modulus_injOn fun t ht q hq => (side_facts hn ((mem_powersetCard.mp ht).1 hq)).1
  rw [← sum_image inj]
  refine discrepancy hn he false _ ?_ ?_ ?_
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨h1,h2,h3,_⟩ := pair_info hn ht
    exact ⟨h1,h2,h3⟩
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    exact (size_pair hn ht).2
  rw [sum_image inj]
  exact mass2 hn


private def mass (N : ℕ) (a b : ℝ) := ∑ p ∈ strip N a b, Z13.a p
private def first (N : ℕ) (a b : ℝ) := ∑ p ∈ strip N a b, size N p * Z13.a p
private def width (a b : ℝ) := b - a + 1/10^12

private structure Bounds (N : ℕ) (a b l : ℝ) : Prop where
  lower : l ≤ mass N a b
  avg : first N a b ≤ width a b
  nz : 0 ≤ l
  lt : a < b

private theorem bounds (hn : threshold ≤ N) {a b l : ℝ}
    (ha : 0.01 ≤ a) (hab : a < b) (hb : b ≤ 1) (hl : 0 ≤ l)
    (hx : l + 2/10^12 ≤ log (b/a)) : Bounds N a b l := by
  refine ⟨?_,?_,hl,hab⟩
  · exact le_trans (by linarith only [hx]) (BD11.interval_lower hn ha hab.le hb)
  simpa only [first,width,size,Z13.a,mul_one_div] using Article169.A81N07.moment hn ha hab.le

private theorem plane {a b c d k m l r : ℝ}
    (h1 : Bounds N a b l) (h2 : Bounds N c d r)
    (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hx : m * width c d ≤ k*r) (hy : m * width a b ≤ k*l) :
    k*(l*r) - m * (width a b * r + l * width c d) ≤
    k*(mass N a b * mass N c d) -
      m * (first N a b * mass N c d + mass N a b * first N c d) := by
  have hx0 := sub_nonneg.mpr h1.lower
  have hy0 := sub_nonneg.mpr h2.lower
  have hq := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right h1.avg (h2.nz.trans h2.lower))
    (mul_le_mul_of_nonneg_left h2.avg (h1.nz.trans h1.lower))) hm
  linarith only [hq,mul_nonneg (mul_nonneg hk hx0) hy0,
    mul_le_mul_of_nonneg_right hx hx0,mul_le_mul_of_nonneg_right hy hy0]

open private Article169.A86N11.quadratic from A86N11

private theorem wt_range (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    0 ≤ weight N t ∧ weight N t ≤ 1 := by
  obtain ⟨hl,hu⟩ := size_pair hn ht
  unfold weight
  rw [← (pair_info hn ht).2.2.2]
  constructor <;> linarith

private theorem kernel (hn : threshold ≤ N) (ht : t ∈ pairs N)
    (hs : size N (modulus t) ≤ 0.289898) :
    13.9 * (0.289898 - size N (modulus t)) ≤
      weight N t * Kernel53.factor false N 0.105 (rad N (modulus t)) := by
  obtain ⟨hl,hu⟩ := size_pair hn ht
  obtain ⟨hw,hw'⟩ := wt_range hn ht
  let v := (0.499899-size N (modulus t))/0.105
  have h₁ : 2 ≤ v := by unfold v; rw [le_div_iff₀ (by norm_num : (0:ℝ)<0.105)]; linarith only [hs]
  have h₂ : v ≤ 2.2 := by unfold v; rw [div_le_iff₀ (by norm_num : (0:ℝ)<0.105)]; linarith only [hl]
  have he : size N (modulus t) = 0.499899 - 0.105*v := by unfold v; ring
  have hc : 13.9 * 0.105 * v^2 ≤ weight N t * 7.12428 := by
    unfold weight
    rw [← (pair_info hn ht).2.2.2,he]
    nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hq := Article169.A86N11.quadratic (by linarith only [h₂] : v ≤ 2.48)
  have hh : 13.9 * 0.105 * (v-2) ≤ weight N t * buchstabf cBuchstab v := by
    apply le_of_mul_le_mul_right _ (pow_pos (by linarith only [h₁] : 0 < v) 2)
    linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h₁),mul_le_mul_of_nonneg_left hq hw]
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,log_level hn hu]
  change 13.9 * (0.289898 - size N (modulus t)) ≤ weight N t * (buchstabf cBuchstab v - 25000 * Mertens52.eps)
  linarith only [hh,he,mul_le_mul_of_nonneg_left Positive54.eps_small hw,hw']

private def value (N p q : ℕ) :=
  max 0 (13.9 * (0.289898 - (size N p + size N q))) * (Z13.a p * Z13.a q)
private def rect (N : ℕ) (a b : ℝ) :=
  ∑ p ∈ strip N a b, ∑ q ∈ band N, value N p q

private theorem cell (hn : threshold ≤ N) {a b d l r z : ℝ}
    (h1 : Bounds N a b l) (h2 : Bounds N 0.1345 d r)
    (hd : d ≤ 0.1554)
    (hx : 13.9 * width 0.1345 d ≤ (13.9*0.289898)*r)
    (hy : 13.9 * width a b ≤ (13.9*0.289898)*l)
    (hz : z ≤ (13.9*0.289898)*(l*r) - 13.9 * (width a b * r + l * width 0.1345 d)) :
    z ≤ rect N a b := by
  refine (hz.trans (plane h1 h2 (by norm_num) (by norm_num) hx hy)).trans ?_
  have sep (f g : ℕ → ℝ) :
      (∑ p ∈ strip N a b, f p) * (∑ q ∈ strip N 0.1345 d, g q) =
        ∑ p ∈ strip N a b, ∑ q ∈ strip N 0.1345 d, f p * g q := by simp only [← mul_sum,← sum_mul]
  have sub : strip N 0.1345 d ⊆ band N := by
    rw [band,(Article169.A86N11.split_interval hn h2.lt.le hd).1]
    exact subset_union_left
  simp only [mass,first,rect,sep]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  have pp : 0 ≤ Z13.a p := div_nonneg zero_le_one (sub_nonneg.mpr
    (by exact_mod_cast (Article169.A81N07.facts hn hp).1.one_le))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=value N p) sub (fun q hq _ =>
    mul_nonneg (le_max_left _ _) (mul_nonneg pp (pos hn hq))))
  refine sum_le_sum fun q hq => ?_
  unfold value
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (mul_nonneg pp (pos hn (sub hq))))
  ring

private theorem splitL (hn : threshold ≤ N) {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) :
    rect N a c = rect N a b + rect N b c := by
  unfold rect
  rw [(Article169.A86N11.split_interval hn ha hb).1,sum_union (Article169.A86N11.split_interval hn ha hb).2]


private theorem log_aux {a b z : ℝ} (ha : 0 < a) (hab : a < b)
    (h : z ≤ 2 * ∑ i ∈ range 4, ((b-a)/(b+a))^(2*i+1) / (2*(i:ℝ)+1)) :
    z ≤ log (b/a) := by
  have hb := ha.trans hab
  have h1 := div_nonneg (sub_nonneg.mpr hab.le) (add_pos hb ha).le
  have h2 := (div_lt_one (add_pos hb ha)).mpr (by linarith : b-a < b+a)
  have hl := sum_range_le_log_div h1 h2 4
  rw [show (1+(b-a)/(b+a))/(1-(b-a)/(b+a)) = b/a by
    rw [div_eq_iff (by linarith only [h2] : 1-(b-a)/(b+a) ≠ 0)]
    field_simp; ring] at hl
  refine h.trans ?_
  norm_num [sum_range_succ] at hl ⊢
  linarith only [hl]

private theorem tile0 (hn : threshold ≤ N) : 0.00029971701 ≤ rect N 0.1345 0.13659 := by
  have hx : Bounds N 0.1345 0.13659 0.01541953886 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  have hy : Bounds N 0.1345 0.154353 0.13767798795 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  apply cell hn hx hy <;> norm_num [width]

private theorem tile1 (hn : threshold ≤ N) : 0.00023742034 ≤ rect N 0.13659 0.13868 := by
  have hx : Bounds N 0.13659 0.13868 0.01518538269 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  have hy : Bounds N 0.1345 0.152263 0.12404508967 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  apply cell hn hx hy <;> norm_num [width]

private theorem tile2 (hn : threshold ≤ N) : 0.00018295251 ≤ rect N 0.13868 0.14077 := by
  have hx : Bounds N 0.13868 0.14077 0.01495823191 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  have hy : Bounds N 0.1345 0.150173 0.11022376369 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  apply cell hn hx hy <;> norm_num [width]

private theorem tile3 (hn : threshold ≤ N) : 0.00013604916 ≤ rect N 0.14077 0.14286 := by
  have hx : Bounds N 0.14077 0.14286 0.01473777677 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  have hy : Bounds N 0.1345 0.148083 0.09620872822 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  apply cell hn hx hy <;> norm_num [width]

private theorem tile4 (hn : threshold ≤ N) : 0.00009646357 ≤ rect N 0.14286 0.14495 := by
  have hx : Bounds N 0.14286 0.14495 0.01452372553 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  have hy : Bounds N 0.1345 0.145993 0.0819944762 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  apply cell hn hx hy <;> norm_num [width]

private theorem tile5 (hn : threshold ≤ N) : 0.00006396549 ≤ rect N 0.14495 0.14704 := by
  have hx : Bounds N 0.14495 0.14704 0.01431580312 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  have hy : Bounds N 0.1345 0.143903 0.06757526233 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  apply cell hn hx hy <;> norm_num [width]

private theorem tile6 (hn : threshold ≤ N) : 0.00003834006 ≤ rect N 0.14704 0.14913 := by
  have hx : Bounds N 0.14704 0.14913 0.01411375005 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  have hy : Bounds N 0.1345 0.141813 0.05294508916 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  apply cell hn hx hy <;> norm_num [width]

private theorem tile7 (hn : threshold ≤ N) : 0.00001938687 ≤ rect N 0.14913 0.15122 := by
  have hx : Bounds N 0.14913 0.15122 0.01391732124 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  have hy : Bounds N 0.1345 0.139723 0.03809769207 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  apply cell hn hx hy <;> norm_num [width]

private theorem tile8 (hn : threshold ≤ N) : 0.00000691908 ≤ rect N 0.15122 0.15331 := by
  have hx : Bounds N 0.15122 0.15331 0.01372628508 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  have hy : Bounds N 0.1345 0.137633 0.02302652317 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  apply cell hn hx hy <;> norm_num [width]

private theorem tile9 (hn : threshold ≤ N) : 0.00000076259 ≤ rect N 0.15331 0.1554 := by
  have hx : Bounds N 0.15331 0.1554 0.0135404225 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  have hy : Bounds N 0.1345 0.135543 0.00772473399 := by
    apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply log_aux (by norm_num) (by norm_num)
    norm_num [sum_range_succ]
  apply cell hn hx hy <;> norm_num [width]


theorem triangular (hn : threshold ≤ N) : 0.001081976 ≤ rect N 0.1345 0.1554 := by
  rw [splitL hn (a:=0.1345) (b:=0.13659) (c:=0.1554) (by norm_num) (by norm_num)]
  rw [splitL hn (a:=0.13659) (b:=0.13868) (c:=0.1554) (by norm_num) (by norm_num)]
  rw [splitL hn (a:=0.13868) (b:=0.14077) (c:=0.1554) (by norm_num) (by norm_num)]
  rw [splitL hn (a:=0.14077) (b:=0.14286) (c:=0.1554) (by norm_num) (by norm_num)]
  rw [splitL hn (a:=0.14286) (b:=0.14495) (c:=0.1554) (by norm_num) (by norm_num)]
  rw [splitL hn (a:=0.14495) (b:=0.14704) (c:=0.1554) (by norm_num) (by norm_num)]
  rw [splitL hn (a:=0.14704) (b:=0.14913) (c:=0.1554) (by norm_num) (by norm_num)]
  rw [splitL hn (a:=0.14913) (b:=0.15122) (c:=0.1554) (by norm_num) (by norm_num)]
  rw [splitL hn (a:=0.15122) (b:=0.15331) (c:=0.1554) (by norm_num) (by norm_num)]
  linarith only [tile0 hn, tile1 hn, tile2 hn, tile3 hn, tile4 hn, tile5 hn, tile6 hn, tile7 hn, tile8 hn, tile9 hn]

#print axioms triangular
#print axioms kernel

private theorem offdiag (hn : threshold ≤ N) :
    0.001081975 ≤ ∑ p ∈ band N, ∑ q ∈ (band N).erase p, value N p q := by
  have h₂ : (∑ p ∈ band N, value N p p) ≤ 1 / 10^10 := by
    refine le_trans ?_ (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 1/10^10) (axis hn).1)
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨pr,_,hl,_⟩ := Article169.A81N07.facts hn hp
    have hlog := (le_div_iff₀ (by linarith only [K15.huge hn] : 0 < log N)).mp hl
    have hu : Z13.a p ≤ 1/10^10 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      linarith only [K15.huge hn,hlog,log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast pr.pos)]
    unfold value
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hu) (pos hn hp)
    exact mul_le_of_le_one_left (pos hn hp) (max_le zero_le_one (by linarith only [hl]))
  have h₃ : (∑ p ∈ band N, ∑ q ∈ (band N).erase p, value N p q) +
      (∑ p ∈ band N, value N p p) = rect N 0.1345 0.1554 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p hp => sum_erase_add _ _ hp
  linarith only [h₂,h₃,triangular hn]

private theorem point (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ band N) (hq : q ∈ band N) (hne : p ≠ q) :
    value N p q * X₀ N ≤ weight N {p,q} * obs N (modulus {p,q}) +
      err false N (modulus {p,q}) := by
  have ht : ({p,q} : Finset ℕ) ∈ pairs N :=
    mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq),card_eq_two.mpr ⟨_,_,hne,rfl⟩⟩
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  obtain ⟨hw,hw'⟩ := wt_range hn ht
  have herr : 0 ≤ err false N (modulus {p,q}) := abs_nonneg _
  by_cases hs : size N (modulus {p,q}) ≤ 0.289898
  · have hk := kernel hn ht hs
    rw [(pair_info hn ht).2.2.2,sum_pair hne] at hk hs
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk
      (mul_nonneg (pos hn hp) (pos hn hq))) hX
    have hmain : value N p q * X₀ N ≤ weight N {p,q} * main false N (modulus {p,q}) := by
      rw [value,max_eq_right (mul_nonneg (by norm_num) (sub_nonneg.mpr hs)),
        main,Ideal53.price,div_eq_mul_one_div (T09.X N),tot2 hn hp hq hne]
      unfold Article169.A81N07.X at *
      linarith only [h]
    have hh : main false N (modulus {p,q}) ≤ obs N (modulus {p,q}) + err false N (modulus {p,q}) := by
      have h0 := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (modulus {p,q}) (rad N (modulus {p,q}))).1
      rw [err,abs_sub_comm]
      exact (sub_le_iff_le_add'.mp (le_abs_self _)).trans (add_le_add h0 le_rfl)
    linarith only [hmain,mul_le_mul_of_nonneg_left hh hw,mul_le_of_le_one_left herr hw']
  rw [(pair_info hn ht).2.2.2,sum_pair hne] at hs
  rw [value,max_eq_left (by linarith only [hs]),zero_mul,zero_mul]
  refine add_nonneg (mul_nonneg hw ?_) herr
  rw [seen]
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem two_lower (hn : threshold ≤ N) (he : Even N) : 0.00559857 * H N ≤ two N := by
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have h : 0.001081975 * X₀ N ≤ 2 * (two N + ∑ t ∈ pairs N, err false N (modulus t)) := by
    refine (mul_le_mul_of_nonneg_right (offdiag hn) hX).trans ?_
    rw [switch_two hn,← sum_add_distrib,mul_sum]
    simp only [sum_mul,pairs]
    refine Article169.BQ05.collect _ _ _ fun p hp q hq hne => ?_
    rw [show value N q p = value N p q by unfold value; rw [add_comm (size N q),mul_comm (Z13.a q)]]
    linarith only [point hn he hp hq hne]
  linarith only [h,pair_err hn he,P13.hpos (above hn),Article169.A81N07.base_lower hn he]

#print axioms two_lower
open A81N07 (selected missed)
open C86N02 (row debit latePay)
open B86N11 (thin)
private theorem nle (hn : threshold ≤ N) (p : ℕ) : (hits N p).card ≤ u N p := by
  rw [← Article169.A81N07.mid_cnt hn p,Article169.A81N07.cnt,
    (Article169.A86N11.split_interval hn (by norm_num : (0.1345:ℝ) ≤ 0.1554)
      (by norm_num : (0.1554:ℝ) ≤ 0.16675)).1]
  exact card_le_card (filter_subset_filter _ subset_union_left)

private theorem sub_primes (hn : threshold ≤ N) (hp : p ∈ stage N) :
    hits N p ⊆ (N-p).primeFactors := by
  intro q hq
  obtain ⟨h,dv⟩ := mem_filter.mp hq
  exact Nat.mem_primeFactors.mpr ⟨(side_facts hn h).1,dv,
    (zero_lt_one.trans (mem_filter.mp (mem_filter.mp hp).1).2.1).ne'⟩

private theorem tiny (hn : threshold ≤ N) (hp : p ∈ missed N)
    (hh : 2 ≤ (hits N p).card) : N-p ≤ Side75A09.cutoff N := by
  obtain ⟨ha,hc⟩ := mem_inter.mp (mem_sdiff.mp hp).1
  have hlen : (N-p).primeFactorsList.length ≤ 2 := by
    rcases (A81N07.two_only hp).1 with h|⟨a,b,pa,pb,_,e⟩
    · simp [Nat.primeFactorsList_prime h]
    rw [e,(Nat.perm_primeFactorsList_mul pa.ne_zero pb.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime pa,Nat.primeFactorsList_prime pb]
  obtain ⟨hk,hsize⟩ := BG19.clean_sizes hc
  have eq := eq_of_subset_of_card_le (sub_primes hn ha) (by omega)
  rw [← eq] at hsize
  have hs : (∑ q ∈ hits N p, size N q) ≤ ∑ _q ∈ hits N p, (0.1554:ℝ) :=
    sum_le_sum fun q hq => (side_facts hn (mem_filter.mp hq).1).2.2.2.le
  have hh2 : (hits N p).card = 2 := by have heq := congrArg Finset.card eq; omega
  rw [sum_const,hh2,nsmul_eq_mul] at hs
  norm_num at hs
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hu : log (N-p : ℕ) < 0.32 * log N :=
    (div_lt_iff₀ hL).mp (show size N (N-p) < 0.32 by linarith only [hs,hsize])
  by_contra! hn'
  have h := log_le_log (by positivity : (0:ℝ) < Side75A09.cutoff N + 1)
    (show (Side75A09.cutoff N:ℝ) + 1 ≤ (N-p:ℕ) by exact_mod_cast Nat.succ_le_of_lt hn')
  have he := Side75A09.improved_edge hn
  unfold Side75A09.edge b170 at he
  linarith only [hL,hu,h,he]

private theorem load_bounds (hn : threshold ≤ N) (p : ℕ) :
    0 ≤ load N p ∧ load N p ≤ ((hits N p).card.choose 2:ℝ) := by
  have h (t : Finset ℕ) (ht : t ∈ (hits N p).powersetCard 2) : 0 ≤ weight N t ∧ weight N t ≤ 1 :=
    wt_range hn (mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans
      (filter_subset _ _),(mem_powersetCard.mp ht).2⟩)
  refine ⟨sum_nonneg fun t ht => (h t ht).1,?_⟩
  simpa only [load,sum_const,nsmul_eq_mul,mul_one,card_powersetCard] using
    (sum_le_sum (s:=(hits N p).powersetCard 2) fun t ht => (h t ht).2)

def kept (N : ℕ) := (Unified77.free N).filter fun p => Side75A09.cutoff N < N-p
def collected (N : ℕ) := ∑ p ∈ kept N, load N p

theorem collected_lower (hn : threshold ≤ N) (he : Even N) :
    0.00559856 * H N ≤ collected N := by
  let S := (stage N).filter fun p => N-p ≤ Side75A09.cutoff N
  have hc : S.card ≤ (Icc 1 (Side75A09.cutoff N)).card := by
    have psmall (p : ℕ) (hp : p ∈ S) : 1 < N-p :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.1
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      exact mem_Icc.mpr ⟨(psmall p hp).le,(mem_filter.mp hp).2⟩
    intro p hp q hq eq
    have := psmall p hp
    have := psmall q hq
    dsimp only at eq
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ht : (S.card:ℝ) ≤ H N / 10^150 :=
    (Nat.cast_le.mpr hc).trans ((Nat.floor_le (show 0 ≤ Sector.tiny N by
      unfold Sector.tiny; positivity)).trans (Sector.tiny_bound hn))
  have cap (p : ℕ) (hp : p ∈ stage N) : load N p ≤ 55 := by
    have h := Clip76.cap (mem_filter.mp hp).1
    have hi := nle hn p
    unfold u at hi
    have hz := Nat.choose_le_choose 2 (show (hits N p).card ≤ 11 by omega)
    rw [show Nat.choose 11 2 = 55 by decide] at hz
    exact (load_bounds hn p).2.trans (by exact_mod_cast hz)
  have hs : selected N ⊆ stage N := inter_subset_left
  have hex : stage N \ selected N ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hc => h' (mem_inter.mpr ⟨h,hc⟩)⟩
  have hb : (∑ p ∈ stage N \ selected N, load N p) ≤ 55 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    refine le_trans (sum_le_sum (s:=stage N \ selected N) fun p hp => cap p (mem_sdiff.mp hp).1) ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hex)) (by norm_num)
  have hm : (∑ p ∈ selected N \ kept N, load N p) ≤ 55 * (S.card:ℝ) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f:=fun p =>
      if N-p ≤ Side75A09.cutoff N then (55:ℝ) else 0) (fun _ _ _ => by split <;> norm_num) |>.trans_eq
      (show _ = ∑ _p ∈ S, (55:ℝ) from (sum_filter _ _).symm))
    rw [← sum_filter]
    have hsub : (selected N).filter (fun p => N-p ≤ Side75A09.cutoff N) ⊆ selected N \ kept N := by
      intro p hp
      exact mem_sdiff.mpr ⟨(mem_filter.mp hp).1,fun h =>
        (not_lt.mpr (mem_filter.mp hp).2) (mem_filter.mp h).2⟩
    rw [← sum_sdiff hsub (f:=load N)]
    refine add_le_of_nonpos_of_le (sum_nonpos fun p hp => ?_) (sum_le_sum fun p hp => cap p (hs (mem_filter.mp hp).1))
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hp
    obtain ⟨hsel,hnk⟩ := mem_sdiff.mp hx
    have hh : Side75A09.cutoff N < N-p := lt_of_not_ge fun h => hy (mem_filter.mpr ⟨hsel,h⟩)
    have hmiss : p ∈ missed N := mem_sdiff.mpr ⟨hsel,fun h => hnk (mem_filter.mpr ⟨h,hh⟩)⟩
    have hlt : (hits N p).card < 2 := lt_of_not_ge fun h => hh.not_ge (tiny hn hmiss h)
    simpa [Nat.choose_eq_zero_of_lt hlt] using (load_bounds hn p).2
  have h1 := sum_sdiff (f:=load N) hs
  have h2 := sum_sdiff (f:=load N) ((filter_subset _ _ : kept N ⊆ Unified77.free N).trans
    (Article169.A81N07.free_sub hn))
  change (∑ p ∈ selected N \ kept N, load N p) + collected N = _ at h2
  change _ + _ = two N at h1
  linarith only [h1,h2,hb,hm,two_lower hn he,BN09.exceptional_card hn,ht,P13.hpos (above hn)]

#print axioms collected_lower

/-- Seven medium marks exhaust the factorization, so on the retained
part of the support their size sum is essentially one. -/
theorem seven_mass (hn : threshold ≤ N) (hp : p ∈ kept N)
    (hh : (hits N p).card = 7) : 0.99999 ≤ ∑ q ∈ hits N p, size N q := by
  obtain ⟨hf,hcut⟩ := mem_filter.mp hp
  have ha := (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have hc := Support77.clean hn hf
  have hm := (mem_filter.mp (mem_filter.mp ha).1).2.1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs := (BG19.clean_sizes hc).2
  have h1 : size N (N-p) ≤ 1 := by
    rw [size,div_le_iff₀ (log_pos hN),one_mul]
    exact log_le_log (by exact_mod_cast zero_lt_one.trans hm) (by exact_mod_cast Nat.sub_le N p)
  have hl : (∑ _q ∈ hits N p, (0.1345:ℝ)) ≤ ∑ q ∈ hits N p, size N q :=
    sum_le_sum fun q hq => (Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.1
  rw [sum_const,hh,nsmul_eq_mul] at hl
  norm_num at hl
  have eq : hits N p = (N-p).primeFactors := by
    apply Subset.antisymm (sub_primes hn ha)
    intro q hq
    by_contra h
    have hu : (∑ r ∈ insert q (hits N p), size N r) ≤ ∑ r ∈ (N-p).primeFactors, size N r :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hq (sub_primes hn ha)) fun r _ _ =>
        div_nonneg (log_natCast_nonneg r) (log_natCast_nonneg N)
    rw [sum_insert h] at hu
    have hr := (mem_filter.mp (A88N19.free_broad hn hf)).2 q hq
    linarith only [hl,hu,h1,hs,hr]
  rw [eq,hs,size,le_div_iff₀ (log_pos hN)]
  have h := log_le_log (by positivity : (0:ℝ) < Side75A09.cutoff N + 1)
    (show (Side75A09.cutoff N:ℝ) + 1 ≤ (N-p:ℕ) by exact_mod_cast Nat.succ_le_of_lt hcut)
  have he := Side75A09.improved_edge hn
  unfold Side75A09.edge b170 at he
  linarith only [h,he,log_pos hN]

theorem seven_load (hn : threshold ≤ N) (hp : p ∈ kept N)
    (hh : (hits N p).card = 7) : load N p ≤ 18 := by
  let g := fun q => 0.5 - 8.6 * (size N q - 0.1345)
  have h := Article169.BQ05.collect (hits N p) (fun q _ => -g q)
    (fun t => -weight N t) (by
      intro q hq r hr hne
      rw [weight,sum_pair hne]
      unfold g
      exact le_of_eq (by ring))
  simp only [sum_neg_distrib,neg_le_neg_iff] at h
  refine h.trans ?_
  have he : (∑ q ∈ hits N p, ∑ _r ∈ (hits N p).erase q, g q) =
      ∑ q ∈ hits N p, 6 * g q := by
    refine sum_congr rfl fun q hq => ?_
    rw [sum_const,card_erase_of_mem hq,hh,nsmul_eq_mul]
    norm_num
  rw [he,← mul_sum]
  simp only [g,sum_sub_distrib,← mul_sum,sum_const,hh,nsmul_eq_mul]
  push_cast
  linarith only [seven_mass hn hp hh]

theorem paid (hn : threshold ≤ N) (hp : p ∈ kept N) :
    load N p ≤ 3 * max ((u N p:ℝ)-1) 0 := by
  have hu := nle hn p
  have hv := A88N02.med_cap hn (mem_filter.mp hp).1
  have hr := (Nat.cast_le (α:=ℝ)).mpr hu
  have hm := le_max_left ((u N p:ℝ)-1) 0
  have hnz := le_max_right ((u N p:ℝ)-1) 0
  by_cases hh : (hits N p).card = 7
  · rw [hh] at hr
    push_cast at hr
    linarith only [hr,hm,seven_load hn hp hh]
  refine (load_bounds hn p).2.trans ?_
  have h6 : (hits N p).card ≤ 6 := by omega
  interval_cases (hits N p).card <;> push_cast at hr <;> norm_num [Nat.choose] <;> linarith only [hr,hm,hnz]

#print axioms paid

/-- Even after the new charge, every row with at least two medium
factors and at most five factors in the integration band has two
units of normalized credit left. -/
def light (N : ℕ) := (Unified77.free N).filter fun p => 2 ≤ u N p ∧ (hits N p).card ≤ 5

theorem light_row (hn : threshold ≤ N) (hp : p ∈ light N) :
    load N p + 2 ≤ 3 * max ((u N p:ℝ)-1) 0 := by
  obtain ⟨_,hum,h5⟩ := mem_filter.mp hp
  have hr := (Nat.cast_le (α:=ℝ)).mpr (nle hn p)
  have h2 : (2:ℝ) ≤ u N p := by exact_mod_cast hum
  have hm := le_max_left ((u N p:ℝ)-1) 0
  refine le_trans (add_le_add (load_bounds hn p).2 (le_refl (2:ℝ))) ?_
  interval_cases (hits N p).card <;> push_cast at hr <;>
    norm_num [Nat.choose] <;> linarith only [hr,hm,h2]

theorem earned_lower (hn : threshold ≤ N) (he : Even N) :
    0.00033218122 * H N + (0.356/3) * (light N).card ≤ A88N13.earned N := by
  have h : 0.178 * (collected N + 2 * (light N).card) ≤ 3 * A88N13.earned N := by
    have h1 : collected N + 2 * (light N).card ≤
        ∑ p ∈ Unified77.free N, 3 * max ((u N p:ℝ)-1) 0 := by
      rw [collected,kept,sum_filter,show 2 * ((light N).card:ℝ) = ∑ _ ∈ light N, (2:ℝ) by
        rw [sum_const,nsmul_eq_mul,mul_comm],light,sum_filter,← sum_add_distrib]
      refine sum_le_sum fun p hp => ?_
      by_cases h2 : 2 ≤ u N p ∧ (hits N p).card ≤ 5
      · rw [ite_eq_left h2]
        have hl := light_row hn (mem_filter.mpr ⟨hp,h2⟩ : p ∈ light N)
        split
        · exact hl
        linarith only [hl,(load_bounds hn p).1]
      rw [ite_eq_right h2,add_zero]
      split
      · rename_i hcut
        exact paid hn (mem_filter.mpr ⟨hp,hcut⟩)
      exact mul_nonneg (by norm_num) (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 0.178)).trans_eq ?_
    simp only [A88N13.earned,A88N13.rebate,← mul_sum]
    ring
  linarith only [h,collected_lower hn he,P13.hpos (above hn)]

open A88N02 (markedLate mixedPairs negative)
def remainder (N : ℕ) :=
  (∑ p ∈ Unified77.free N, if 1 ≤ u N p then
    0.0115 * ((countAt N p 2).choose 3:ℝ) else max 0 (-row N p))

theorem split_credit (hn : threshold ≤ N) :
    C86N02.credit N = C86N02.outside N + A88N13.earned N + markedLate N +
      0.178 * mixedPairs N + remainder N := by
  rw [A88N02.credit_identity hn]
  have h : negative N = A88N13.earned N + markedLate N + 0.178 * mixedPairs N + remainder N := by
    rw [negative,A88N13.earned,markedLate,mixedPairs,remainder,sum_filter,sum_filter,
      mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hL : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    unfold A88N13.rebate
    by_cases hu : 1 ≤ u N p
    · have h1 : (1:ℝ) ≤ u N p := by exact_mod_cast hu
      have h2 := Nat.cast_nonneg (α:=ℝ) ((Base60.b N p).choose 2)
      have h3 := Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)
      rw [ite_eq_left hu,ite_eq_left hu,ite_eq_left hu,max_eq_left (sub_nonneg.mpr h1),
        max_eq_right (show 0 ≤ -row N p by unfold row; linarith only [h1,h2,h3,hL])]
      unfold row
      ring
    rw [ite_eq_right hu,ite_eq_right hu,ite_eq_right hu,show u N p = 0 by omega]
    norm_num
  linarith only [h]

#print axioms earned_lower
#print axioms split_credit

/-- All the terms here survive simultaneously with the constant.
The unmarked negative part and the marked cubic part are in remainder. -/
def extra (N : ℕ) := 0.00006244271969 * (H N / log N) +
    (∑ p ∈ stage N \ Unified77.free N, debit N p) +
    (0.356/3) * (light N).card + markedLate N + 0.178 * mixedPairs N + remainder N

theorem extra_nn (hn : threshold ≤ N) : 0 ≤ extra N := by
  have hd : 0 ≤ (∑ p ∈ stage N \ Unified77.free N, debit N p) := by
    refine sum_nonneg fun _ _ => sum_nonneg fun q hq => ?_
    have h := (Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.1
    unfold C86N02.rate
    linarith only [h]
  have hr : 0 ≤ remainder N := by
    refine sum_nonneg fun p _ => ?_
    split
    · positivity
    exact le_max_left _ _
  have hm : 0 ≤ markedLate N := sum_nonneg fun _ _ => sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have hp : 0 ≤ mixedPairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hl := div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)
  unfold extra
  positivity

theorem credit_full (hn : threshold ≤ N) (he : Even N) :
    0.00038270634786 * H N + 0.356 * A78N17.plus00 N + extra N < C86N02.credit N := by
  have h := A88N19.outside_floor hn he
  unfold A88N19.exterior at h
  unfold extra
  linarith only [h,split_credit hn,earned_lower hn he]

theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    0.00038270634786 * H N + 0.356 * A78N17.plus00 N ≤ C86N02.credit N := by
  linarith only [credit_full hn he,extra_nn hn]

theorem reserve (hn : threshold ≤ N) (he : Even N) :
    0.00038270634786 * H N + 0.356 * A78N17.plus00 N + extra N +
      Balance87.credit N + A88N14.unusedError N < Bill88.reserve N := by
  unfold Bill88.reserve Panel87.credit
  linarith only [credit_full hn he]

theorem floor (hn : threshold ≤ N) (he : Even N) :
    0.00038270634786 * H N + 0.356 * A78N17.plus00 N + Balance87.credit N ≤
      Bill88.reserve N := by
  linarith only [reserve hn he,extra_nn hn,A88N14.unused_nn N]

open Reduce88 (survivor)
open A88N04 (three)
open Close86 (gap)

theorem residual (hn : threshold ≤ N) (he : Even N) :
    0.091673954333963125 * H N + 0.356 * A78N17.plus00 N + extra N +
      Balance87.credit N + A88N14.unusedError N <
      Cut87.bill N (survivor N) + 0.178 * gap N := by
  have h := Bill88.residual hn he
  unfold Bill88.net at h
  linarith only [h,reserve hn he]

#print axioms credit_floor
#print axioms reserve
#print axioms residual

/-- On the unmarked rows only the first side pair can be absorbed by
the positive constant. Subtraction takes place in the naturals. -/
def sideExcess (N : ℕ) :=
  ∑ p ∈ Unified77.free N with u N p = 0, (((Base60.b N p).choose 2 - 1 : ℕ) : ℝ)

theorem side_rebate (N : ℕ) : 0.178 * sideExcess N ≤ remainder N := by
  rw [sideExcess,sum_filter,mul_sum,remainder]
  refine sum_le_sum fun p hp => ?_
  by_cases hu : u N p = 0
  · rw [ite_eq_left hu,ite_eq_right (show ¬1 ≤ u N p by omega)]
    by_cases hb : 1 ≤ (Base60.b N p).choose 2
    · rw [Nat.cast_sub hb,Nat.cast_one]
      refine le_trans ?_ (le_max_right _ _)
      rw [row,hu,Nat.cast_zero]
      have hL : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
      linarith only [hL,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
    rw [Nat.sub_eq_zero_of_le (by omega : (Base60.b N p).choose 2 ≤ 1),Nat.cast_zero,mul_zero]
    exact le_max_left _ _
  rw [ite_eq_right hu,mul_zero,ite_eq_left (show 1 ≤ u N p by omega)]
  positivity

/-- Units of the row cap 0.178. The two side terms use disjoint mark
classes. The light term spends only the multiplicity part, so it
remains available even where it overlaps the marked side term. -/
def units (N : ℕ) :=
  (2/3:ℝ) * (light N).card + mixedPairs N + sideExcess N + 2 * A78N17.plus00 N

theorem units_lower (hn : threshold ≤ N) :
    0.178 * units N + markedLate N ≤ 0.356 * A78N17.plus00 N + extra N := by
  have hd : 0 ≤ (∑ p ∈ stage N \ Unified77.free N, debit N p) := by
    refine sum_nonneg fun _ _ => sum_nonneg fun q hq => ?_
    have h := (Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.1
    unfold C86N02.rate
    linarith only [h]
  unfold extra units
  linarith only [hd,side_rebate N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.949229343363288432 * H N + units N < ((three N).card:ℝ) + gap N ∧
    0.515022215359343398 * H N + units N < ((survivor N).card:ℝ) + gap N := by
  have hs : three N ⊆ Panel87.remaining N := Finset.filter_subset _ _
  have ht : survivor N ⊆ Panel87.remaining N := Finset.Subset.trans Finset.sdiff_subset hs
  have hm : 0 ≤ markedLate N := sum_nonneg fun _ _ => sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have hr : 0.00038270634786 * H N + 0.178 * units N < Bill88.reserve N := by
    linarith only [hm,units_lower hn,reserve hn he,Balance87.credit_nn hn he,A88N14.unused_nn N]
  have h := Bill88.triples hn he
  have h' := Bill88.residual hn he
  unfold Bill88.net at h h'
  exact ⟨by linarith only [hr,h,Reduce88.subset_price hn hs,P13.hpos (above hn)],
    by linarith only [hr,h',Reduce88.subset_price hn ht,P13.hpos (above hn)]⟩

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.515022215359343398 * H N + units N < ((survivor N).card:ℝ) ∧
    0.949229343363288432 * H N + units N < ((three N).card:ℝ) := by
  have h : gap N ≤ 0 := sub_nonpos.mpr hd
  have hi := density hn he
  exact ⟨hi.2.trans_le (add_le_of_nonpos_right h),hi.1.trans_le (add_le_of_nonpos_right h)⟩

#print axioms side_rebate
#print axioms density
#print axioms obstruction
end Article169.B89N13
