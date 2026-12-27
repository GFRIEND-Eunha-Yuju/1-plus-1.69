import Close87
import C86N19
import C86N03
/-! A lower sieve for two simultaneous medium marks. We charge their
multiplicity against the negative part of the signed row only once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A88N13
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
    (hu : ∀ m ∈ S, size N m ≤ 0.297)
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

def band (N : ℕ) := strip N 0.1345 0.1485
def hits (N p : ℕ) := (band N).filter fun q => q ∣ N-p
def pairs (N : ℕ) := (band N).powersetCard 2
def two (N : ℕ) := ∑ p ∈ stage N, ((hits N p).card.choose 2:ℝ)

private theorem side_facts (hn : threshold ≤ N) (hp : p ∈ band N) :
    p.Prime ∧ p.Coprime N ∧ 0.105 ≤ size N p ∧ size N p < 0.1485 := by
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
    two N = ∑ t ∈ pairs N, obs N (modulus t) := by
  simp only [seen]
  rw [sum_comm,two]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_boole,incident_pairs hn,card_powersetCard]

private theorem log_level (hn : threshold ≤ N) {m : ℕ} (hu : size N m ≤ 0.297) :
    log (Kernel53.level N 0.105 (rad N m)) / log (Core53.z N 0.105) =
      (0.499899-size N m)/0.105 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
    (show 0.105 ≤ 0.499899-size N m by linarith only [hu])),
    log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
  field_simp [(log_pos hN).ne']


private theorem size_pair (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    0.269 ≤ size N (modulus t) ∧ size N (modulus t) ≤ 0.297 := by
  rw [(pair_info hn ht).2.2.2]
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  rw [sum_pair hpq]
  obtain ⟨_,_,hl,hu⟩ := Article169.A81N07.facts hn (hs (mem_insert_self _ _))
  obtain ⟨_,_,hl',hu'⟩ := Article169.A81N07.facts hn (hs (mem_insert_of_mem (mem_singleton_self _)))
  constructor <;> linarith

private theorem pair_kernel (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    4.064382 - 14.02 * size N (modulus t) ≤ Kernel53.factor false N 0.105 (rad N (modulus t)) := by
  obtain ⟨hl,hu⟩ := size_pair hn ht
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,log_level hn hu]
  by_cases h : size N (modulus t) ≤ 0.289899
  · have hc := Article169.C86N03.secant (l:=2) (r:=V₀ 0.269) (v:=V₀ (size N (modulus t)))
      (k:=4.064382) (m:=14.02) (by norm_num) (by norm_num [Article169.C86N03.V])
      (by norm_num [Article169.C86N03.V])
      (by unfold Article169.C86N03.V; linarith only [h])
      (by unfold Article169.C86N03.V; linarith only [hl])
      (by norm_num) (by norm_num) (by norm_num [Article169.C86N03.diff])
      (by norm_num [Article169.C86N03.V,Article169.C86N03.diff])
    rw [show 0.499899-0.105*V₀ (size N (modulus t)) = size N (modulus t) by unfold Article169.C86N03.V; ring] at hc
    rw [show (0.499899-size N (modulus t))/0.105 = V₀ (size N (modulus t)) by unfold Article169.C86N03.V; ring]
    linarith only [hc,Positive54.eps_small]
  rw [buchstabf_le_two _ (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.105)]; linarith only [h] : (0.499899-size N (modulus t))/0.105 ≤ 2)]
  linarith only [h,Positive54.eps_small]

private theorem pos (hn : threshold ≤ N) (hp : p ∈ band N) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (side_facts hn hp).1.one_le))

private theorem axis (hn : threshold ≤ N) : (∑ q ∈ band N, Z13.a q) ≤ 1 ∧
    (∑ q ∈ band N, size N q * Z13.a q) ≤ 0.014 + 1/10^12 := by
  refine ⟨Article169.A85N11.Shift.one_strip hn (by norm_num) (by norm_num) (by norm_num),?_⟩
  have hx : (∑ q ∈ band N, size N q * Z13.a q) ≤ 0.1485-0.1345 + 1/10^12 := by
    simpa only [band,size,Z13.a,mul_one_div] using
      Article169.A81N07.moment hn (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.1485)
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


private def vertex (N p : ℕ) := (2.032191 - 14.02 * size N p) * Z13.a p

private theorem vertex_lower (hn : threshold ≤ N) :
    0.00049005 ≤ ∑ p ∈ band N, ∑ q ∈ (band N).erase p, vertex N p * Z13.a q := by
  have h : 0.099020759 ≤ ∑ p ∈ band N, Z13.a p := by
    have h : 0.0990207592 ≤ log (0.1485/0.1345) := by
      apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
    exact le_trans (by linarith only [h]) (BD11.interval_lower hn
      (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.1485) (by norm_num))
  have h₁ : 0.00494909 ≤ ∑ p ∈ band N, vertex N p := by
    simp only [vertex,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    linarith only [h,(axis hn).2]
  have h₂ : (∑ p ∈ band N, vertex N p * Z13.a p) ≤ 1 / 10^10 := by
    refine le_trans ?_ (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 1/10^10) (axis hn).1)
    rw [mul_sum]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (pos hn hp)
    obtain ⟨pr,_,hl,_⟩ := side_facts hn hp
    have hlog := (le_div_iff₀ (by linarith only [K15.huge hn] : 0 < log N)).mp hl
    have hu : Z13.a p ≤ 1/10^10 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      linarith only [K15.huge hn,hlog,log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast pr.pos)]
    exact (mul_le_of_le_one_left (pos hn hp) (by linarith only [hl] : 2.032191-14.02*size N p ≤ 1)).trans hu
  have h₃ : (∑ p ∈ band N, ∑ q ∈ (band N).erase p, vertex N p * Z13.a q) +
      (∑ p ∈ band N, vertex N p * Z13.a p) =
      (∑ p ∈ band N, vertex N p) * (∑ q ∈ band N, Z13.a q) := by
    rw [← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum]
    exact sum_erase_add _ _ hp
  linarith only [h₂,h₃,mul_le_mul h₁ h (by norm_num) (le_trans (by norm_num) h₁)]

theorem two_lower (hn : threshold ≤ N) (he : Even N) : 0.005053 * H N ≤ two N := by
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hm : 0.00049005 * X₀ N ≤ ∑ t ∈ pairs N, main false N (modulus t) := by
    refine (mul_le_mul_of_nonneg_right (vertex_lower hn) hX).trans ?_
    simp only [sum_mul,pairs]
    refine Article169.BQ05.collect _ _ _ fun p hp q hq hne => ?_
    have ht : ({p,q} : Finset ℕ) ∈ pairs N :=
      mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq),card_eq_two.mpr ⟨_,_,hne,rfl⟩⟩
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pair_kernel hn ht)
      (mul_nonneg (pos hn hp) (pos hn hq))) hX
    rw [(pair_info hn ht).2.2.2,sum_pair hne] at h
    rw [main,Ideal53.price,div_eq_mul_one_div (T09.X N),tot2 hn hp hq hne]
    unfold vertex Article169.A81N07.X at *
    linarith only [h]
  have h : (∑ t ∈ pairs N, main false N (modulus t)) ≤ two N + ∑ t ∈ pairs N, err false N (modulus t) := by
    rw [switch_two hn,← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have hh := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (modulus t) (rad N (modulus t))).1
    rw [err,abs_sub_comm]
    exact (sub_le_iff_le_add'.mp (le_abs_self _)).trans (add_le_add hh le_rfl)
  linarith only [h,hm,pair_err hn he,P13.hpos (above hn),Article169.A81N07.base_lower hn he]

#print axioms two_lower

open A81N07 (selected missed)
open C86N02 (row debit latePay)
open B86N11 (thin)
private theorem nle (hn : threshold ≤ N) (p : ℕ) : (hits N p).card ≤ u N p := by
  rw [← Article169.A81N07.mid_cnt hn p,Article169.A81N07.cnt,
    (Article169.A86N11.split_interval hn (by norm_num : (0.1345:ℝ) ≤ 0.1485)
      (by norm_num : (0.1485:ℝ) ≤ 0.16675)).1]
  exact card_le_card (filter_subset_filter _ subset_union_left)

private theorem sub_primes (hn : threshold ≤ N) (hp : p ∈ stage N) :
    hits N p ⊆ (N-p).primeFactors := by
  intro q hq
  obtain ⟨h,dv⟩ := mem_filter.mp hq
  exact Nat.mem_primeFactors.mpr ⟨(side_facts hn h).1,dv,
    (zero_lt_one.trans (mem_filter.mp (mem_filter.mp hp).1).2.1).ne'⟩

private theorem seven (hn : threshold ≤ N) (hp : p ∈ selected N) :
    (hits N p).card ≤ 7 := by
  obtain ⟨ha,hc⟩ := mem_inter.mp hp
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hm := (mem_filter.mp (mem_filter.mp ha).1).2.1
  have h1 : size N (N-p) ≤ 1 := by
    rw [size,div_le_iff₀ (log_pos hN),one_mul]
    exact log_le_log (by exact_mod_cast zero_lt_one.trans hm) (by exact_mod_cast Nat.sub_le N p)
  have h2 : (∑ q ∈ hits N p, size N q) ≤ 1 := by
    rw [← (BG19.clean_sizes hc).2] at h1
    refine le_trans (sum_le_sum_of_subset_of_nonneg (sub_primes hn ha) ?_) h1
    exact fun q _ _ => div_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg N)
  have h3 : (∑ _q ∈ hits N p, (0.1345:ℝ)) ≤ 1 :=
    le_trans (sum_le_sum fun q hq => (Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.1) h2
  rw [sum_const,nsmul_eq_mul] at h3
  by_contra! h
  have : (8:ℝ) ≤ (hits N p).card := by exact_mod_cast (show 8 ≤ (hits N p).card by omega)
  linarith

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
  have hs : (∑ q ∈ hits N p, size N q) ≤ ∑ _q ∈ hits N p, (0.1485:ℝ) :=
    sum_le_sum fun q hq => (side_facts hn (mem_filter.mp hq).1).2.2.2.le
  have hh2 : (hits N p).card = 2 := by have heq := congrArg Finset.card eq; omega
  rw [sum_const,hh2,nsmul_eq_mul] at hs
  norm_num at hs
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hu : log (N-p : ℕ) < 0.30125 * log N :=
    (div_lt_iff₀ hL).mp (show size N (N-p) < 0.30125 by linarith only [hs,hsize])
  by_contra! hn'
  have h := log_le_log (by positivity : (0:ℝ) < Side75A09.cutoff N + 1)
    (show (Side75A09.cutoff N:ℝ) + 1 ≤ (N-p:ℕ) by exact_mod_cast Nat.succ_le_of_lt hn')
  have he := Side75A09.improved_edge hn
  unfold Side75A09.edge b170 at he
  linarith only [hL,hu,h,he]

def collected (N : ℕ) :=
  ∑ p ∈ Unified77.free N, ((hits N p).card.choose 2:ℝ)

theorem collected_lower (hn : threshold ≤ N) (he : Even N) :
    0.005052999 * H N ≤ collected N := by
  let S := (missed N).filter fun p => 2 ≤ (hits N p).card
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
  let f := fun p => ((hits N p).card.choose 2:ℝ)
  have hs : selected N ⊆ stage N := inter_subset_left
  have hex : stage N \ selected N ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hc => h' (mem_inter.mpr ⟨h,hc⟩)⟩
  have hb : (∑ p ∈ stage N \ selected N, f p) ≤ 55 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg hex (fun _ _ _ => by unfold f; positivity)).trans ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hs := (mem_sdiff.mp hp).1
    have h := Clip76.cap hs
    have hc := nle hn p
    unfold u at hc
    unfold f
    have hz := Nat.choose_le_choose 2 (show (hits N p).card ≤ 11 by omega)
    rw [show Nat.choose 11 2 = 55 by decide] at hz
    exact_mod_cast hz
  have hm : (∑ p ∈ missed N, f p) ≤ S.card := by
    rw [show (S.card:ℝ) = ∑ _p ∈ S, (1:ℝ) by simp]
    unfold S
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    have h := (A81N07.two_only hp).2
    have hi := nle hn p
    unfold f
    split
    · rw [show (hits N p).card = 2 by omega]; norm_num [Nat.choose]
    rw [Nat.choose_eq_zero_of_lt (by omega)];simp
  have h1 := sum_sdiff (f:=f) hs
  have h2 := sum_sdiff (f:=f) (Article169.A81N07.free_sub hn)
  change (∑ p ∈ missed N, f p) + collected N = _ at h2
  change _ + _ = two N at h1
  linarith only [h1,h2,hb,hm,two_lower hn he,BN09.exceptional_card hn,ht,P13.hpos (above hn)]

#print axioms collected_lower

/-- Clip only the linear multiple-mark loss. All other signed losses stay. -/
def rebate (N p : ℕ) := 0.178 * max ((u N p:ℝ) - 1) 0
def earned (N : ℕ) := ∑ p ∈ Unified77.free N, rebate N p

theorem earned_lower (hn : threshold ≤ N) (he : Even N) :
    0.00025698 * H N ≤ earned N := by
  have h : 0.050857 * collected N ≤ earned N := by
    rw [collected,earned,mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hu := (Nat.cast_le (α:=ℝ)).mpr (nle hn p)
    have hx := seven hn (Article169.A81N07.free_sub hn hp)
    unfold rebate
    have h₁ := le_max_left ((u N p:ℝ)-1) 0
    have h₂ := le_max_right ((u N p:ℝ)-1) 0
    interval_cases (hits N p).card <;>
      push_cast at hu <;> norm_num [Nat.choose] <;> linarith only [hu,h₁,h₂]
  linarith only [h,collected_lower hn he,P13.hpos (above hn)]

theorem outside_lower (hn : threshold ≤ N) (he : Even N) :
    0.00005052 * H N + 0.356 * A78N17.plus00 N ≤ C86N02.outside N := by
  have hp : 0.178 * C86N19.pairs N ≤ (∑ p ∈ V20.survivors N \ Unified77.free N,
      (Balance78.fee N p + A85N11.pair N p + 0.0221 * (Base60.b N p).choose 2)) := by
    rw [C86N19.pairs,C86N19.outside,mul_sum]
    refine sum_le_sum fun p hp => ?_
    linarith only [A85N11.paid_pair (mem_sdiff.mp hp).1,
      Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
  have hu : 0 ≤ (∑ p ∈ stage N \ Unified77.free N, debit N p) := by
    refine sum_nonneg fun _ _ => sum_nonneg fun q hq => ?_
    have h := (Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.1
    unfold C86N02.rate
    linarith only [h]
  unfold C86N02.outside
  have hH := P13.hpos (above hn)
  linarith only [hp,hu,hH,C86N19.positive hn he,div_nonneg hH.le (Real.log_natCast_nonneg N)]

theorem rest_cover (hn : threshold ≤ N) :
    (∑ p ∈ Unified77.free N, row N p) + earned N ≤ C86N02.rest N := by
  let T := thin N \ C86N02.single N
  have ht : T ⊆ Unified77.free N :=
    fun _ hp => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1
  have hz : C86N02.rest N = ∑ p ∈ Unified77.free N, if p ∈ T then adjusted N p else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
    rfl
  rw [hz,earned,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hl : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have hc := Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)
  have hb := Nat.cast_nonneg (α:=ℝ) ((Base60.b N p).choose 2)
  by_cases hu : u N p = 0
  · simp only [rebate,hu,Nat.cast_zero,zero_sub,neg_nonpos.mpr zero_le_one,
      max_eq_right, mul_zero,add_zero]
    have h0 : debit N p = 0 := by
      have h : (C86N02.marks N p).card = 0 := (Article169.A81N07.mid_cnt hn p).trans hu
      rw [debit,card_eq_zero.mp h,sum_empty]
    have h1 := A85N11.adjusted_eq hp hn
    simp only [A81N07.hits,hu,Nat.cast_zero,mul_zero,add_zero] at h1
    have h2 := C86N02.raw_split hn hp
    rw [h0] at h2
    have hr : row N p ≤ adjusted N p := by unfold row; linarith only [h1,h2,hb]
    split
    · exact hr
    rename_i ho
    by_contra! hr'
    have ha := (C86N02.row_pos_iff hn hp).mp hr'
    have ht' : p ∈ thin N := mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hr'.trans_le hr⟩,by
      have := ha.2.1; omega⟩
    exact ho (mem_sdiff.mpr ⟨ht',fun h => by have := (mem_filter.mp h).2.2; omega⟩)
  have ht' : (1:ℝ) ≤ u N p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu
  have hr : row N p + rebate N p ≤ 0 := by
    rw [rebate,max_eq_left (sub_nonneg.mpr ht'),row]
    linarith only [hl,hc,hb]
  refine hr.trans ?_
  split
  · rename_i h
    exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp h).1).1).2.le
  exact le_rfl

theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    0.00030750 * H N + 0.356 * A78N17.plus00 N ≤ C86N02.credit N := by
  linarith only [C86N02.net_identity hn,rest_cover hn,earned_lower hn he,outside_lower hn he]

#print axioms earned_lower
#print axioms credit_floor

section Stage
open private Article169.BN05.point Article169.BN05.area Article169.BN05.integral_cap from Route58.N05
open private Article169.C86N02.jointErr Article169.C86N02.joint_error
  Article169.C86N02.stageAct Article169.C86N02.coeff_eq from C86N02
open A81N07 (right)
open C86N02 (rate)
local notation "facts" => Article169.A81N07.facts

private theorem vertexF (i : ℕ) (h : i ≤ 94) {s a : ℚ}
    (hs : Article169.BN05.point i = s-1) (ha : Article169.BN05.area i = a)
    (hl : (3:ℝ) ≤ s) (hr : (s:ℝ) ≤ 5) (hn : (0:ℝ) ≤ a)
    {y : ℝ} (hh : 3.5621452 * (1 + (a:ℝ)) ≤ y * (s:ℝ)) :
    buchstabF cBuchstab s ≤ y := by
  have hJ := Article169.BN05.integral_cap i h
  rw [hs,ha,Rat.cast_sub,Rat.cast_one] at hJ
  rw [buchstabF_eq_on_3_5 _ hl hr,div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ)<s)]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ) cBuchstab_pos.le).trans
    ((mul_le_mul_of_nonneg_right BP15.constant_upper (by linarith : (0:ℝ) ≤ 1 + a)).trans hh)

private theorem line (hn : threshold ≤ N) {a b v m : ℝ} (hm : 0 ≤ m)
    (hb : b ≤ 0.16675) (hl : a ≤ size N q) (hu : size N q ≤ b)
    (h₁ : buchstabF cBuchstab ((0.499899-a)/0.105) ≤ v)
    (h₂ : buchstabF cBuchstab ((0.499899-b)/0.105) ≤ v + m * (b-a)) :
    Kernel53.factor true N 0.105 (rad N q) ≤ (v+1/10^12) + m * (size N q-a) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.105 (rad N q)) / log (Core53.z N 0.105) =
      (0.499899-size N q)/0.105 := by
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899-size N q by linarith only [hu,hb])),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  have hc (x : ℝ) : v+m*(0.499899-a)-0.105*m*((0.499899-x)/0.105) = v + m*(x-a) := by
    field_simp
    ring
  have hx := BE15.secant (u:=0.105*m) (v:=v+m*(0.499899-a))
    (a:=(0.499899-b)/0.105) (b:=(0.499899-a)/0.105) (s:=(0.499899-size N q)/0.105)
    (by positivity) (by rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.105)]; linarith only [hb])
    (div_le_div_of_nonneg_right (sub_le_sub_left hu _) (by norm_num))
    (div_le_div_of_nonneg_right (sub_le_sub_left hl _) (by norm_num))
    (by rw [hc]; exact h₂) (by rw [hc]; simpa using h₁)
  rw [hc] at hx
  simp only [Kernel53.factor,ite_true,hs]
  linarith only [hx,he]

private def charge (N q : ℕ) :=
  rate N q * Kernel53.factor true N 0.105 (rad N q) * Z13.a q

private theorem panel (hn : threshold ≤ N) {a b v m k c z : ℝ}
    (ha : 0.1345 ≤ a) (hab : a < b) (hb : b ≤ 0.16675)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (h₁ : buchstabF cBuchstab ((0.499899-a)/0.105) ≤ v)
    (h₂ : buchstabF cBuchstab ((0.499899-b)/0.105) ≤ v + m * (b-a))
    (hl : (a-0.1165)*(v+1/10^12) ≤ k*a-c)
    (hr : (b-0.1165)*(v+1/10^12+m*(b-a)) ≤ k*b-c)
    (hlog : z ≤ log (b/a)) :
    (∑ q ∈ strip N a b, charge N q) ≤ k*(b-a+1/10^12) - c*(z-2/10^12) := by
  have ha' : 0.01 ≤ a := by linarith only [ha]
  have hy : (∑ q ∈ strip N a b, size N q * Z13.a q) ≤ b-a + 1/10^12 := by
    simpa only [size,Z13.a,mul_one_div] using Article169.A81N07.moment hn ha' hab.le
  have hx : z-2/10^12 ≤ ∑ q ∈ strip N a b, Z13.a q :=
    (sub_le_sub hlog le_rfl).trans (BD11.interval_lower hn ha' hab.le (by linarith only [hb]))
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hy hk)
      (mul_le_mul_of_nonneg_left hx hc))
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,_,lo,hi⟩ := facts hn hq
  have hq' : 0 ≤ Z13.a q :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  rw [← mul_assoc,← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ hq'
  refine (mul_le_mul_of_nonneg_left (line hn hm hb lo hi.le h₁ h₂)
    (show 0 ≤ rate N q by unfold rate; linarith only [ha,lo])).trans ?_
  unfold rate
  refine (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp ?_
  have h3 := mul_nonneg (mul_nonneg hm (sub_pos.mpr hab).le)
    (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi.le))
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hi.le),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr lo),h3]


private theorem f0 :
    buchstabF cBuchstab ((0.499899-0.1345)/0.105) ≤ 1.0680395610 := by
  have ha := vertexF 65 (by decide) (s:=3.479939510) (a:=0.043398944) (y:=1.0680468812)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := vertexF 66 (by decide) (s:=3.489939510) (a:=0.044990026) (y:=1.0666105229)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at ha hb
  exact le_trans (BE15.secant (u:=0.1436358336) (v:=1.5678908938) (a:=3.479939510) (b:=3.489939510)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])) (by norm_num)

private theorem f1 :
    buchstabF cBuchstab ((0.499899-0.13853125)/0.105) ≤ 1.0738363024 := by
  have ha := vertexF 59 (by decide) (s:=3.432489510) (a:=0.036139904) (y:=1.0752780964)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := vertexF 60 (by decide) (s:=3.442489510) (a:=0.037628724) (y:=1.0736951175)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at ha hb
  exact le_trans (BE15.secant (u:=0.1582978811) (v:=1.6186339129) (a:=3.432489510) (b:=3.442489510)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])) (by norm_num)

private theorem f2 :
    buchstabF cBuchstab ((0.499899-0.14256250)/0.105) ≤ 1.0801089225 := by
  have ha := vertexF 54 (by decide) (s:=3.399879510) (a:=0.031444105) (y:=1.0806717289)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := vertexF 55 (by decide) (s:=3.409879510) (a:=0.032857696) (y:=1.0789792055)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at ha hb
  exact le_trans (BE15.secant (u:=0.1692523410) (v:=1.6561092952) (a:=3.399879510) (b:=3.409879510)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])) (by norm_num)

private theorem f3 :
    buchstabF cBuchstab ((0.499899-0.14659375)/0.105) ≤ 1.0868905929 := by
  have ha := vertexF 50 (by decide) (s:=3.363919510) (a:=0.026561552) (y:=1.0870537463)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := vertexF 51 (by decide) (s:=3.370784510) (a:=0.027468851) (y:=1.0857986399)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at ha hb
  exact le_trans (BE15.secant (u:=0.1828268601) (v:=1.7020685881) (a:=3.363919510) (b:=3.370784510)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])) (by norm_num)

private theorem f4 :
    buchstabF cBuchstab ((0.499899-0.15062500)/0.105) ≤ 1.0942350336 := by
  have ha := vertexF 44 (by decide) (s:=3.323334510) (a:=0.021447747) (y:=1.0948477135)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := vertexF 45 (by decide) (s:=3.330939510) (a:=0.022372660) (y:=1.0933371360)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at ha hb
  exact le_trans (BE15.secant (u:=0.1986295273) (v:=1.7549600765) (a:=3.323334510) (b:=3.330939510)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])) (by norm_num)

private theorem f5 :
    buchstabF cBuchstab ((0.499899-0.15465625)/0.105) ≤ 1.1021852832 := by
  have ha := vertexF 39 (by decide) (s:=3.284979510) (a:=0.017028391) (y:=1.1028387820)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := vertexF 40 (by decide) (s:=3.294979510) (a:=0.018140307) (y:=1.1006938274)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at ha hb
  exact le_trans (BE15.secant (u:=0.2144954638) (v:=1.8074519858) (a:=3.284979510) (b:=3.294979510)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])) (by norm_num)

private theorem f6 :
    buchstabF cBuchstab ((0.499899-0.15868750)/0.105) ≤ 1.1107931950 := by
  have ha := vertexF 33 (by decide) (s:=3.244764510) (a:=0.012857646) (y:=1.1119284593)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := vertexF 34 (by decide) (s:=3.254764510) (a:=0.013848662) (y:=1.1095967571)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at ha hb
  exact le_trans (BE15.secant (u:=0.2331702243) (v:=1.8685109281) (a:=3.244764510) (b:=3.254764510)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])) (by norm_num)

private theorem f7 :
    buchstabF cBuchstab ((0.499899-0.16271875)/0.105) ≤ 1.1201129137 := by
  have ha := vertexF 28 (by decide) (s:=3.208434510) (a:=0.009526206) (y:=1.1208204245)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := vertexF 29 (by decide) (s:=3.216039510) (a:=0.010187851) (y:=1.1189028598)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at ha hb
  exact le_trans (BE15.secant (u:=0.2521452569) (v:=1.9298119684) (a:=3.208434510) (b:=3.216039510)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])) (by norm_num)

private theorem f8 :
    buchstabF cBuchstab ((0.499899-0.16675)/0.105) ≤ 1.1302141254 := by
  have ha := vertexF 21 (by decide) (s:=3.164334510) (a:=0.006081087) (y:=1.1325625986)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := vertexF 22 (by decide) (s:=3.174334510) (a:=0.006802206) (y:=1.1298039430)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at ha hb
  exact le_trans (BE15.secant (u:=0.2758655516) (v:=2.0054934838) (a:=3.164334510) (b:=3.174334510)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [ha]) (by linarith only [hb])) (by norm_num)

private theorem surface (hn : threshold ≤ N) :
    (∑ q ∈ right N, charge N q) ≤ 0.00793072 := by
  unfold right
  have s0 := Article169.A86N11.split_interval hn
    (by norm_num : (0.1345:ℝ) ≤ 0.13853125) (by norm_num : (0.13853125:ℝ) ≤ 0.16675)
  rw [s0.1,sum_union s0.2]
  have h0 := panel hn (a:=0.1345) (b:=0.13853125) (v:=1.0680395610) (m:=1.4379513552)
    (k:=1.0997194269) (c:=0.1286875507) (z:=0.0295317328) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) f0 (f1.trans (by norm_num)) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s1 := Article169.A86N11.split_interval hn
    (by norm_num : (0.13853125:ℝ) ≤ 0.14256250) (by norm_num : (0.14256250:ℝ) ≤ 0.16675)
  rw [s1.1,sum_union s1.2]
  have h1 := panel hn (a:=0.13853125) (b:=0.14256250) (v:=1.0738363024) (m:=1.5559987846)
    (k:=1.1143895209) (c:=0.1307198171) (z:=0.0286845679) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) f1 (f2.trans (by norm_num)) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s2 := Article169.A86N11.split_interval hn
    (by norm_num : (0.14256250:ℝ) ≤ 0.14659375) (by norm_num : (0.14659375:ℝ) ≤ 0.16675)
  rw [s2.1,sum_union s2.2]
  have h2 := panel hn (a:=0.14256250) (b:=0.14659375) (v:=1.0801089225) (m:=1.6822748281)
    (k:=1.1307348808) (c:=0.1330500525) (z:=0.0278846553) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) f2 (f3.trans (by norm_num)) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s3 := Article169.A86N11.split_interval hn
    (by norm_num : (0.14659375:ℝ) ≤ 0.15062500) (by norm_num : (0.15062500:ℝ) ≤ 0.16675)
  rw [s3.1,sum_union s3.2]
  have h3 := panel hn (a:=0.14659375) (b:=0.15062500) (v:=1.0868905929) (m:=1.8218767629)
    (k:=1.1490621376) (c:=0.1357367138) (z:=0.0271281486) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) f3 (f4.trans (by norm_num)) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s4 := Article169.A86N11.split_interval hn
    (by norm_num : (0.15062500:ℝ) ≤ 0.15465625) (by norm_num : (0.15465625:ℝ) ≤ 0.16675)
  rw [s4.1,sum_union s4.2]
  have h4 := panel hn (a:=0.15062500) (b:=0.15465625) (v:=1.0942350336) (m:=1.9721549397)
    (k:=1.1694850707) (c:=0.1388129181) (z:=0.0264116078) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) f4 (f5.trans (by norm_num)) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s5 := Article169.A86N11.split_interval hn
    (by norm_num : (0.15465625:ℝ) ≤ 0.15868750) (by norm_num : (0.15868750:ℝ) ≤ 0.16675)
  rw [s5.1,sum_union s5.2]
  have h5 := panel hn (a:=0.15465625) (b:=0.15868750) (v:=1.1021852832) (m:=2.1352959505)
    (k:=1.1922680813) (c:=0.1423364531) (z:=0.0257319472) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) f5 (f6.trans (by norm_num)) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s6 := Article169.A86N11.split_interval hn
    (by norm_num : (0.15868750:ℝ) ≤ 0.16271875) (by norm_num : (0.16271875:ℝ) ≤ 0.16675)
  rw [s6.1,sum_union s6.2]
  have h6 := panel hn (a:=0.15868750) (b:=0.16271875) (v:=1.1107931950) (m:=2.3118682048)
    (k:=1.2176448537) (c:=0.1463634297) (z:=0.0250863907) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) f6 (f7.trans (by norm_num)) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have h7 := panel hn (a:=0.16271875) (b:=0.16675) (v:=1.1201129137) (m:=2.5057269335)
    (k:=1.2460256923) (c:=0.1509815242) (z:=0.0244724343) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) f7 (f8.trans (by norm_num)) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem joint_point (hn : threshold ≤ N) (he : Even N) (hq : q ∈ right N) :
    rate N q * Article169.C86N02.stageAct N q ≤ X₀ N * charge N q + 0.05025 * Article169.C86N02.jointErr N q := by
  obtain ⟨pq,_,hl,hu⟩ := facts hn hq
  have ht := Article169.C86N02.coeff_eq pq
  have hX : 0 ≤ X₀ N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have hw : 0 ≤ rate N q := by unfold rate; linarith only [hl]
  have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) q (rad N q)).2
  have hi' := sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N q 0.105 (rad N q) (Kernel53.realAP N) -
      Ideal53.price true N q 0.105 (rad N q) (T09.X N)))
  refine (mul_le_mul_of_nonneg_left (hi.trans hi') hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by unfold rate; linarith only [hu]) (abs_nonneg _))
  unfold charge Article169.A81N07.X Ideal53.price
  rw [← ht]
  exact le_of_eq (by ring)

theorem stage_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ stage N, debit N p) ≤ 0.08482423 * H N := by
  have h : (∑ p ∈ stage N, debit N p) = ∑ q ∈ right N, rate N q * Article169.C86N02.stageAct N q := by
    simp only [debit,C86N02.marks,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [Article169.C86N02.stageAct,← V04.sift_mark,expand _ _ _ (is_prime _ _),mul_sum,Article169.A81N07.stage_eq,
      A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  have ht := sum_le_sum fun q hq => joint_point hn he (q:=q) hq
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hX : 0 ≤ X₀ N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have hm := mul_le_mul_of_nonneg_left (surface hn) hX
  unfold Article169.A81N07.X at ht hm
  rw [h]
  linarith only [ht,hm,Article169.A78N02.scale hn he,Article169.C86N02.joint_error hn he,P13.hpos (above hn)]

#print axioms stage_upper
end Stage

/-- Same signed rows and same outside term as C86N02.signed_bound. -/
theorem signed_bound (hn : threshold ≤ N) (he : Even N) :
    0.178 * A79N08.higher N + C86N02.outside N ≤
      (∑ p ∈ Unified77.free N, row N p) + 0.135554010899 * H N := by
  linarith only [C86N02.signed_identity hn,stage_upper hn he,C86N13.pair_price hn he,
    C86N13.pair_count hn he,P13.hpos (above hn)]

/-- After cashing the multiple-mark loss the remaining clipped row can
still be negative. The anchor-pair estimate uses only nonfree rows. -/
theorem clipped_bound (hn : threshold ≤ N) (he : Even N) :
    0.178 * A79N08.higher N + 0.356 * A78N17.plus00 N ≤
      (∑ p ∈ Unified77.free N, (row N p + rebate N p)) + 0.135246510899 * H N := by
  rw [sum_add_distrib,← earned]
  linarith only [signed_bound hn he,earned_lower hn he,outside_lower hn he]

#print axioms signed_bound
#print axioms clipped_bound

open Close86 (gap)
open Cut87 (bill tailRows plain)
open Panel87 (middle remaining)

theorem left_bound (hn : threshold ≤ N) (he : Even N) :
    0.309490429159724178 * H N < Close87.left N + 0.178 * gap N := by
  have hs := signed_bound hn he
  unfold A79N08.higher at hs
  unfold Close87.left Panel87.credit
  linarith only [Balance87.direct hn he,hs,C86N02.net_identity hn]

private theorem trimmed (hn : threshold ≤ N) (he : Even N) :
    0.287007607273324178 * H N + Panel87.credit N <
      bill N (tailRows N 39000) + 0.178 * gap N := by
  have hleft := left_bound hn he
  unfold Close87.left at hleft
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h1 : C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N 0.45 := by
    have ht := Cut87.cut N (plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have hs : C86N04.peak N ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have hc : bill N (C86N04.peak N) ≤ 0.00994 * H N := C86N04.peak_bound hn he
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by
    norm_num; exact h
  unfold tailRows
  linarith only [hleft,h1,h2,Cut87.cut N (Cut87.strip N 39000) _ hs,hc]

theorem panel_bound (hn : threshold ≤ N) (he : Even N) :
    0.221041993273324178 * H N + Panel87.credit N <
      bill N (remaining N) + 0.178 * gap N := by
  have hs : C86N01.first N 0.16675 0.16935 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h1 : bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  have h2 : bill N (C86N10.core N 0.2945) ≤ 0.055723 * H N :=
    C86N10.closed_slice hn he
  have hx : bill N (tailRows N 39000) ≤ bill N (middle N) + bill N (C86N01.first N 0.16675 0.16935) :=
    Cut87.cut N _ _ hs
  unfold remaining
  linarith only [trimmed hn he,h1,h2,hx,Cut87.cut N (middle N) (C86N10.core N 0.2945) (filter_subset _ _)]

theorem net_bound (hn : threshold ≤ N) (he : Even N) :
    0.221041993273324178 * H N < Close87.net N + 0.178 * gap N := by
  unfold Close87.net
  linarith only [panel_bound hn he]

theorem gross_bound (hn : threshold ≤ N) (he : Even N) :
    0.221349493273324178 * H N + Balance87.credit N + 0.356 * A78N17.plus00 N <
      bill N (remaining N) + 0.178 * gap N := by
  have h := panel_bound hn he
  unfold Panel87.credit at h
  linarith only [h,credit_floor hn he]

theorem point (hn : threshold ≤ N) (he : Even N)
    (hd : Close87.net N ≤ 0.221041993273324178 * H N ∨
      Close87.left N ≤ 0.309490429159724178 * H N ∨
      bill N (remaining N) ≤ 0.221349493273324178 * H N + Balance87.credit N +
        0.356 * A78N17.plus00 N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp
  change 0 < gap N
  rcases hd with h|h|h
  · linarith only [h,net_bound hn he]
  · linarith only [h,left_bound hn he]
  linarith only [h,gross_bound hn he]

#print axioms net_bound
#print axioms gross_bound
#print axioms point

/- Preserve the refund on the old thin ledger as well.  It uses the
same medium marks, so it is an alternative to the signed estimate. -/
section Thin
open A81N07 (left right d)
open B86N11 (receipt spare mixedRows overlap)
open private Article169.B86N11.link Article169.B86N11.wt Article169.B86N11.wt_nn from B86N11

private theorem receipt_lower (hn : threshold ≤ N) (hp : p ∈ stage N) :
    0.05675 * A81N07.hits N p ≤ receipt N p := by
  have eq : ((A81N07.box N).filter fun x => d x ∣ N-p) =
      ((left N).filter fun q => q ∣ N-p) ×ˢ ((right N).filter fun q => q ∣ N-p) := by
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
      have hr' := (Article169.A81N07.facts hn hr).2.2.2
      rw [h] at hr'
      exact hr'.not_ge (Article169.A81N07.facts hn hq).2.2.1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,
      ((Nat.coprime_primes (Article169.A81N07.facts hn hr).1 (Article169.A81N07.facts hn hq).1).mpr hne).mul_dvd_of_dvd_of_dvd hd he⟩
  have h : (∑ _x ∈ (A81N07.box N).filter (fun x => d x ∣ N-p), (0.05675:ℝ)) ≤ receipt N p := by
    rw [receipt,← sum_filter]
    refine sum_le_sum fun x hx => ?_
    have ht := (Article169.A81N07.facts hn (mem_product.mp (mem_filter.mp hx).1).2).2.2.1
    unfold Article169.B86N11.wt
    linarith only [ht]
  rw [eq,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,mul_comm] at h
  rw [A81N07.hits,← Article169.A81N07.side_cnt hn (mem_filter.mp hp).1,← Article169.A81N07.mid_cnt hn]
  exact h

theorem spare_lower (hn : threshold ≤ N) : 0.05675 * C86N02.idle N ≤ spare N := by
  have sub : Unified77.free N ⊆ stage N := fun _ hp =>
    (mem_inter.mp (Article169.A81N07.free_sub hn hp)).1
  have ss : mixedRows N ⊆ Unified77.free N := fun _ hp =>
    (mem_filter.mp (mem_filter.mp hp).1).1
  have hnn (p : ℕ) (x : ℕ × ℕ) (hx : x ∈ A81N07.box N) :
      (0:ℝ) ≤ if d x ∣ N-p then Article169.B86N11.wt N x else 0 := by
    split
    · exact Article169.B86N11.wt_nn hn hx
    exact le_rfl
  rw [spare,le_sub_iff_add_le]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (f:=receipt N) (fun p _ _ => sum_nonneg (hnn p)))
  rw [← sum_sdiff ss,C86N02.idle,mul_sum]
  refine add_le_add (sum_le_sum fun p hp => receipt_lower hn (sub (mem_sdiff.mp hp).1)) ?_
  refine sum_le_sum fun p hp => ?_
  obtain ⟨x,hx,hd,hw⟩ := Article169.B86N11.link hn hp
  exact hw.trans ((ite_eq_left hd :
    (if d x ∣ N-p then Article169.B86N11.wt N x else 0) = Article169.B86N11.wt N x).symm.le.trans
      (single_le_sum (hnn p) hx))

private theorem mark_cap (hn : threshold ≤ N) (p : ℕ) :
    debit N p + 0.01825 * (hits N p).card ≤ 0.05025 * u N p := by
  have hs : hits N p ⊆ C86N02.marks N p := by
    rw [C86N02.marks,A81N07.right,
      (Article169.A86N11.split_interval hn (by norm_num : (0.1345:ℝ) ≤ 0.1485)
        (by norm_num : (0.1485:ℝ) ≤ 0.16675)).1]
    exact filter_subset_filter _ subset_union_left
  have h : (∑ q ∈ hits N p, (0.01825:ℝ)) ≤ ∑ q ∈ C86N02.marks N p, (0.05025 - C86N02.rate N q) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun q hq _ => ?_))
    · refine sum_le_sum fun q hq => ?_
      have hu := (side_facts hn (mem_filter.mp hq).1).2.2.2
      unfold C86N02.rate
      linarith only [hu]
    have hu := (Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.2
    unfold C86N02.rate
    linarith only [hu]
  have he : (C86N02.marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
  rw [sum_sub_distrib,sum_const,sum_const,he,nsmul_eq_mul,nsmul_eq_mul] at h
  unfold debit
  linarith only [h]

private theorem loss_row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0.04207 * ((hits N p).card.choose 2:ℝ) ≤ max (-adjusted N p) 0 +
      (if p ∈ mixedRows N then 0 else 0.03875 * A81N07.hits N p) := by
  have hn' := nle hn p
  have hx := seven hn (Article169.A81N07.free_sub hn hf)
  by_cases h : (hits N p).card < 2
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero]
    refine add_nonneg (le_max_right _ _) ?_
    split
    · exact le_rfl
    unfold A81N07.hits
    positivity
  have hnot : p ∉ mixedRows N := fun hp => by have := (mem_filter.mp hp).2.2; omega
  rw [ite_eq_right hnot]
  have hu := (Nat.cast_le (α:=ℝ)).mpr hn'
  have hr : Exact78.raw N p + 0.146 * (hits N p).card ≤ 0.178 := by
    have hl : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    linarith only [C86N02.raw_split hn hf,mark_cap hn p,hl,hu]
  have hk : Exact78.raw N p + 0.2945 * (hits N p).card ≤ 1.178 := by
    linarith only [hu,Article169.A81N07.rank_price hn hf,
      Nat.cast_nonneg (α:=ℝ) (countAt N p 1),Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]
  have hw : adjusted N p ≤ Exact78.raw N p + 0.03875 * A81N07.hits N p := by
    rw [A85N11.adjusted_eq hf hn]
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
  have hl := le_max_left (-adjusted N p) 0
  interval_cases (hits N p).card <;> norm_num [Nat.choose] at hr hk ⊢ <;>
    linarith only [hw,hl,hr,hk]

theorem thin_rebate (hn : threshold ≤ N) (he : Even N) :
    0.00026310 * H N + 0.356 * A78N17.plus00 N + 0.018 * C86N02.idle N ≤ B86N11.refund N := by
  have h : 0.04207 * collected N ≤ C86N19.negative N + 0.03875 * C86N02.idle N := by
    have ht := sum_le_sum (s:=Unified77.free N) fun p hp => loss_row hn hp
    rw [sum_add_distrib,← mul_sum] at ht
    have hs : Unified77.free N \ mixedRows N = (Unified77.free N).filter (fun p => p ∉ mixedRows N) := by
      ext p; simp
    rw [C86N02.idle,hs,mul_sum,sum_filter]
    simp only [ite_not] 
    exact ht
  have hh := P13.hpos (above hn)
  linarith only [h,spare_lower hn,collected_lower hn he,C86N19.positive hn he,
    C86N19.refund_pairs hn,div_nonneg hh.le (log_natCast_nonneg N),hh]

#print axioms thin_rebate
end Thin

theorem thin_gross (hn : threshold ≤ N) (he : Even N) :
    0.362895459159724178 * H N + Balance87.credit N + 0.356 * A78N17.plus00 N +
      0.018 * C86N02.idle N < B86N11.due N + 0.178 * gap N := by
  have h := Balance87.thin_bound hn he
  unfold Balance87.thinNet at h
  linarith only [h,thin_rebate hn he]

/-- The direct three-prime lower sieve on a mixed pair and a third
factor at least N^.087032 has zero lower Buchstab term at every
admissible level with cutoff at least N^.087032. -/
theorem third_barrier (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ A81N07.box N)
    {r : ℕ} (hr : 0 < r) (hs : 0.087032 ≤ size N r) {c D₀ : ℝ} (hc : 0.087032 ≤ c)
    (hlev : ((A81N07.d x * r:ℕ):ℝ) * Kernel53.level N c D₀ ≤ (N:ℝ)^(0.499899:ℝ)) :
    Kernel53.factor false N c D₀ = 0 - 25000 * Mertens52.eps := by
  obtain ⟨hd,_,_,_,hsize,_⟩ := Article169.A81N07.region hn hx
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have lN := log_pos hN
  have h0 := zero_lt_one.trans hN
  have hz : 0 < Core53.z N c := Real.rpow_pos_of_pos h0 _
  have hv : 0 < Kernel53.level N c D₀ := hz.trans_le (le_max_left _ _)
  have hm := Real.log_le_log (mul_pos (show (0:ℝ) < (A81N07.d x * r:ℕ) by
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

#print axioms thin_gross
#print axioms third_barrier
end Article169.A88N13
