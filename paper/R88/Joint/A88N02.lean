import Close87
import C86N03
import C86N08

/-! A lower sieve for unordered pairs of *medium* marks.  The pair
exponent crosses the boundary of the positive lower kernel.  We keep
the signed affine continuation and subtract the diagonal explicitly.
The test transfer follows C86N03 at a larger modulus cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.A88N02
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (stage u right)
open C86N02 (row latePay outside)
open private Article169.A81N07.facts Article169.A81N07.X Article169.A81N07.base_lower
 Article169.A81N07.rad Article169.A81N07.free_sub Article169.A81N07.moment Article169.A81N07.stage_eq
 Article169.A81N07.mid_cnt Article169.A81N07.cnt from A81N07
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

def band (N : ℕ) := Article169.Next75A19.strip N 0.1345 0.1485
def hits (N p : ℕ) := (band N).filter fun q => q ∣ N-p
def pairs (N : ℕ) := (band N).powersetCard 2
def two (N : ℕ) := ∑ p ∈ stage N, ((hits N p).card.choose 2:ℝ)

private theorem facts (hn : threshold ≤ N) (hp : p ∈ band N) :
    p.Prime ∧ p.Coprime N ∧ 0.1345 ≤ size N p ∧ size N p < 0.1485 :=
  Article169.A81N07.facts hn hp

private theorem pos (hn : threshold ≤ N) (hp : p ∈ band N) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (facts hn hp).1.one_le))

private theorem axis (hn : threshold ≤ N) : (∑ q ∈ band N, Z13.a q) ≤ 1 :=
  Article169.A85N11.Shift.one_strip hn (by norm_num) (by norm_num) (by norm_num)

private theorem axis_lower (hn : threshold ≤ N) : 0.099020759 ≤ ∑ q ∈ band N, Z13.a q := by
  have h : 0.0990207591 ≤ log (0.1485/0.1345) := by
    apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
  exact le_trans (by linarith only [h]) (BD11.interval_lower hn
    (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.1485) (by norm_num))

private theorem axis_moment (hn : threshold ≤ N) :
    (∑ q ∈ band N, size N q * Z13.a q) ≤ 0.014000000001 := by
  have h : (∑ q ∈ band N, size N q * Z13.a q) ≤ 0.1485-0.1345+1/10^12 := by
    simpa only [band,size,Z13.a,mul_one_div] using
      Article169.A81N07.moment hn (by norm_num : (0.01:ℝ) ≤ 0.1345)
        (by norm_num : (0.1345:ℝ) ≤ 0.1485)
  linarith only [h]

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

private theorem seen (m : ℕ) : obs N m =
    ∑ p ∈ stage N, if m ∣ N-p then (1:ℝ) else 0 := by
  rw [obs,← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold indicator V04.mark
  split_ifs <;> ring

theorem incident_pairs (hn : threshold ≤ N) (p : ℕ) :
    ((pairs N).filter fun t => modulus t ∣ N-p) = (hits N p).powersetCard 2 := by
    ext t
    rw [mem_filter,pairs,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,hc⟩,hd⟩
      have he := (Q10.forall_dvd_iff_prod_dvd t _ (fun q hq => (facts hn (hs hq)).1)).mpr hd
      exact ⟨fun q hq => mem_filter.mpr ⟨hs hq,he q hq⟩,hc⟩
    · rintro ⟨hs,hc⟩
      have hi : t ⊆ band N := hs.trans (filter_subset _ _)
      exact ⟨⟨hi,hc⟩,(Q10.forall_dvd_iff_prod_dvd t _ (fun q hq => (facts hn (hi hq)).1)).mp
        fun q hq => (mem_filter.mp (hs hq)).2⟩

theorem switch_two (hn : threshold ≤ N) :
    two N = ∑ t ∈ pairs N, obs N (modulus t) := by
  simp only [seen]
  rw [sum_comm,two]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_boole,incident_pairs hn,card_powersetCard]

private theorem pair_info (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    0 < modulus t ∧ (modulus t).Coprime N ∧ Ideal53.separated N (modulus t) 0.105 ∧
    size N (modulus t) = ∑ q ∈ t, size N q := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨q,r,hqr,rfl⟩ := card_eq_two.mp hc
  obtain ⟨pq,hq,lq,_⟩ := facts hn (hs (mem_insert_self _ _))
  obtain ⟨pr,hr,lr,_⟩ := facts hn (hs (mem_insert_of_mem (mem_singleton_self _)))
  rw [modulus,prod_pair hqr,sum_pair hqr]
  refine ⟨Nat.mul_pos pq.pos pr.pos,hq.mul_left hr,fun d hd =>
    (V04.coprime_small pq (show 0.105 ≤ size N q by linarith only [lq]) d hd).mul_left (V04.coprime_small pr (show 0.105 ≤ size N r by linarith only [lr]) d hd),?_⟩
  unfold size
  rw [Nat.cast_mul,log_mul (by exact_mod_cast pq.ne_zero) (by exact_mod_cast pr.ne_zero),add_div]

private theorem range_pair (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    0.269 ≤ size N (modulus t) ∧ size N (modulus t) ≤ 0.297 := by
  rw [(pair_info hn ht).2.2.2]
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨q,r,hqr,rfl⟩ := card_eq_two.mp hc
  obtain ⟨_,_,lq,uq⟩ := facts hn (hs (mem_insert_self _ _))
  obtain ⟨_,_,lr,ur⟩ := facts hn (hs (mem_insert_of_mem (mem_singleton_self _)))
  rw [sum_pair hqr]
  constructor <;> linarith

private theorem log_level (hn : threshold ≤ N) {m : ℕ} (hu : size N m ≤ 0.297) :
    log (Kernel53.level N 0.105 (rad N m)) / log (Core53.z N 0.105) =
      (0.499899-size N m)/0.105 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
    (show 0.105 ≤ 0.499899-size N m by linarith only [hu])),
    log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
  field_simp [(log_pos hN).ne']

private theorem pair_kernel (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    4.06726894 - 14.03 * size N (modulus t) ≤ Kernel53.factor false N 0.105 (rad N (modulus t)) := by
  obtain ⟨hl,hu⟩ := range_pair hn ht
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,log_level hn hu]
  by_cases hx : size N (modulus t) ≤ 0.289899
  · have hc := Article169.C86N03.secant (l:=Article169.C86N03.V 0.289899)
      (r:=Article169.C86N03.V 0.269) (v:=Article169.C86N03.V (size N (modulus t)))
      (k:=4.06726894) (m:=14.03)
      (by norm_num [Article169.C86N03.V]) (by norm_num [Article169.C86N03.V])
      (by norm_num [Article169.C86N03.V])
      (by unfold Article169.C86N03.V; linarith only [hx])
      (by unfold Article169.C86N03.V; linarith only [hl])
      (by norm_num) (by norm_num) (by norm_num [Article169.C86N03.V,Article169.C86N03.diff])
      (by norm_num [Article169.C86N03.V,Article169.C86N03.diff])
    rw [show 0.499899-0.105*Article169.C86N03.V (size N (modulus t)) =
      size N (modulus t) by unfold Article169.C86N03.V; ring] at hc
    rw [show (0.499899-size N (modulus t))/0.105 = Article169.C86N03.V (size N (modulus t)) by
      unfold Article169.C86N03.V; ring]
    linarith only [hc,Positive54.eps_small]
  push Not at hx
  rw [buchstabf_le_two _ (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.105)]; linarith only [hx])]
  linarith only [hx,Positive54.eps_small]

private theorem tot2 {r : ℕ} (hn : threshold ≤ N) (hp : p ∈ band N) (hr : r ∈ band N) (hnr : p ≠ r) :
    1 / ((modulus {p,r}).totient:ℝ) = Z13.a p * Z13.a r := by
  have hh : ∀ q ∈ ({p,r} : Finset ℕ), q.Prime := by
    simp [(facts hn hp).1,(facts hn hr).1]
  rw [← Z13.rho_eq hh,Y05.rho,prod_pair hnr]

private theorem mass2 (hn : threshold ≤ N) :
    (∑ t ∈ pairs N, (1:ℝ)/(modulus t).totient) ≤ 1 := by
  have h := Article169.BQ05.collect (band N) (fun p q => -(Z13.a p * Z13.a q))
    (fun t => -(1 / ((modulus t).totient:ℝ))) (by
      intro p hp q hq hne
      rw [tot2 hn hp hq hne]
      exact add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg (pos hn hq) (pos hn hp))))
  have ht : (∑ p ∈ band N, ∑ q ∈ (band N).erase p, Z13.a p * Z13.a q) ≤ 1 := by
    refine le_trans ?_ (axis hn)
    refine sum_le_sum fun p hp => ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (pos hn hp) ((sum_le_sum_of_subset_of_nonneg
      (erase_subset p (band N)) (fun q hq _ => pos hn hq)).trans (axis hn))
  simp only [sum_neg_distrib,neg_le_neg_iff] at h
  exact h.trans ht

private theorem pair_err (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ pairs N, err false N (modulus t)) ≤ 0.000187 * H N := by
  have inj : Set.InjOn modulus ↑(pairs N) :=
    V11.modulus_injOn fun t ht q hq => (facts hn ((mem_powersetCard.mp ht).1 hq)).1
  rw [← sum_image inj]
  refine discrepancy hn he false _ ?_ ?_ ?_
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨h1,h2,h3,_⟩ := pair_info hn ht
    exact ⟨h1,h2,h3⟩
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    exact (range_pair hn ht).2
  rw [sum_image inj]
  exact mass2 hn

private def vertex (N p : ℕ) := (2.03363447 - 14.03 * size N p) * Z13.a p

private theorem diagonal (hn : threshold ≤ N) (hp : p ∈ band N) :
    vertex N p * Z13.a p ≤ (1/10^10) * Z13.a p := by
  have hl := (facts hn hp).2.2.1
  have hL := K15.huge hn
  have hlog := log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (facts hn hp).1.pos)
  have ha : Z13.a p ≤ 1/10^11 := by
    unfold size at hl
    rw [le_div_iff₀ (by linarith only [hL] : 0 < log N)] at hl
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hlog,hl,hL])
  apply mul_le_mul_of_nonneg_right _ (pos hn hp)
  exact (mul_le_of_le_one_left (pos hn hp)
    (show 2.03363447 - 14.03 * size N p ≤ 1 by linarith only [hl])).trans
      (ha.trans (by norm_num))

private theorem vertex_lower (hn : threshold ≤ N) :
    0.000490353 ≤ ∑ p ∈ band N, ∑ q ∈ (band N).erase p, vertex N p * Z13.a q := by
  have hx : 0.0049520287 ≤ ∑ p ∈ band N, vertex N p := by
    simp only [vertex,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    linarith only [axis_lower hn,axis_moment hn]
  have hy := mul_le_mul hx (axis_lower hn) (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.0049520287).trans hx)
  have hd := sum_le_sum fun p hp => diagonal hn (p:=p) hp
  rw [← mul_sum] at hd
  have eq : (∑ p ∈ band N, vertex N p) * (∑ q ∈ band N, Z13.a q) =
      (∑ p ∈ band N, ∑ q ∈ (band N).erase p, vertex N p * Z13.a q) +
        ∑ p ∈ band N, vertex N p * Z13.a p := by
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum,sum_erase_add _ _ hp]
  linarith only [hy,hd,eq,axis hn]

theorem two_lower (hn : threshold ≤ N) (he : Even N) : 0.005057 * H N ≤ two N := by
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hm : 0.000490353 * X₀ N ≤ ∑ t ∈ pairs N, main false N (modulus t) := by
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
open private Article169.C86N03.bound_b from C86N03

theorem hits_le (hn : threshold ≤ N) (p : ℕ) : (hits N p).card ≤ u N p := by
  have hs : band N ⊆ right N := by
    rw [right,(Article169.A86N11.split_interval hn (by norm_num : (0.1345:ℝ) ≤ 0.1485)
      (by norm_num : (0.1485:ℝ) ≤ 0.16675)).1]
    exact subset_union_left
  have hc : (C86N02.marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
  rw [← hc]
  exact card_le_card (filter_subset_filter _ hs)

private theorem hits_sub (hn : threshold ≤ N) (hp : p ∈ stage N) :
    hits N p ⊆ (N-p).primeFactors := by
  intro q hq
  obtain ⟨hq,hd⟩ := mem_filter.mp hq
  have hm := (mem_filter.mp (mem_filter.mp hp).1).2.1
  exact Nat.mem_primeFactors.mpr ⟨(facts hn hq).1,hd,(zero_lt_one.trans hm).ne'⟩

private theorem tiny (hn : threshold ≤ N) (hp : p ∈ missed N)
    (hh : 2 ≤ (hits N p).card) : N-p ≤ Side75A09.cutoff N := by
  obtain ⟨ha,hc⟩ := mem_inter.mp (mem_sdiff.mp hp).1
  have hlen : (N-p).primeFactorsList.length ≤ 2 := by
    rcases (A81N07.two_only hp).1 with h|⟨a,b,pa,pb,_,e⟩
    · simp [Nat.primeFactorsList_prime h]
    rw [e,(Nat.perm_primeFactorsList_mul pa.ne_zero pb.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime pa,Nat.primeFactorsList_prime pb]
  obtain ⟨hk,hsize⟩ := BG19.clean_sizes hc
  have heq := eq_of_subset_of_card_le (hits_sub hn ha) (by rw [hk]; exact hlen.trans hh)
  have htwo : (hits N p).card = 2 := by rw [heq,hk] at hh ⊢; omega
  obtain ⟨r,s,hne,he⟩ := card_eq_two.mp htwo
  have hr : r ∈ hits N p := by rw [he]; simp
  have hs : s ∈ hits N p := by rw [he]; simp
  have ur := (facts hn (mem_filter.mp hr).1).2.2.2
  have us := (facts hn (mem_filter.mp hs).1).2.2.2
  rw [← heq,he,sum_pair hne] at hsize
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hu : log (N-p : ℕ) < 0.30125 * log N :=
    (div_lt_iff₀ hL).mp (show size N (N-p) < 0.30125 by linarith only [ur,us,hsize])
  by_contra! hn'
  have h := log_le_log (by positivity : (0:ℝ) < Side75A09.cutoff N + 1)
    (show (Side75A09.cutoff N:ℝ) + 1 ≤ (N-p:ℕ) by exact_mod_cast Nat.succ_le_of_lt hn')
  have hb := Side75A09.improved_edge hn
  unfold Side75A09.edge b170 at hb
  linarith only [hL,hu,h,hb]

def moment (N : ℕ) := ∑ p ∈ Unified77.free N, ((hits N p).card.choose 2:ℝ)

theorem free_lower (hn : threshold ≤ N) (he : Even N) :
    0.005056999 * H N ≤ moment N := by
  have hs : selected N ⊆ stage N := inter_subset_left
  have hex : stage N \ selected N ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hc => h' (mem_inter.mpr ⟨h,hc⟩)⟩
  have hb : (∑ p ∈ stage N \ selected N, ((hits N p).card.choose 2:ℝ)) ≤
      55 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg hex (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hc := Article169.C86N03.bound_b (mem_sdiff.mp hp).1
    have hz := hits_le hn p
    have h : (hits N p).card ≤ 11 := by omega
    exact_mod_cast (show (hits N p).card.choose 2 ≤ 55 by
      interval_cases (hits N p).card <;> decide)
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
  have hsum : (∑ p ∈ missed N, ((hits N p).card.choose 2:ℝ)) ≤ S.card := by
    rw [show (S.card:ℝ) = ∑ _p ∈ S, (1:ℝ) by simp]
    unfold S
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    split
    · have h := (A81N07.two_only hp).2
      have hz := hits_le hn p
      rw [show (hits N p).card = 2 by omega,Nat.choose_self,Nat.cast_one]
    · rw [Nat.choose_eq_zero_of_lt (show (hits N p).card < 2 by omega),Nat.cast_zero]
  have h := two_lower hn he
  rw [two,← sum_sdiff hs,← sum_sdiff (Article169.A81N07.free_sub hn)] at h
  unfold missed at hsum
  unfold moment
  linarith only [h,hb,hsum,ht,BN09.exceptional_card hn,P13.hpos (above hn)]

theorem med_cap (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) : u N p ≤ 7 := by
  have hc := Support77.clean hn hf
  have hs := (mem_inter.mp hc).1
  have hv := (BG19.clean_sizes hc).2
  have hm := mem_filter.mp (mem_filter.mp hs).1
  have pr := (mem_filter.mp hm.1).2
  have hlt := mem_range.mp (mem_filter.mp hm.1).1
  have hN := Nat.sub_lt (pr.pos.trans hlt) pr.pos
  have ht : size N (N-p) < 1 := by
    rw [size,div_lt_one (Real.log_pos (by exact_mod_cast hm.2.1.trans hN))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hm.2.1) (by exact_mod_cast hN)
  have hsub : C86N02.marks N p ⊆ (N-p).primeFactors := by
    intro q hq
    obtain ⟨h,hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(Article169.A81N07.facts hn h).1,hd,(zero_lt_one.trans hm.2.1).ne'⟩
  have hl : (u N p:ℝ) * 0.1345 ≤ ∑ q ∈ (N-p).primeFactors, size N q := by
    have he : (C86N02.marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
    rw [← he,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ =>
      div_nonneg (log_natCast_nonneg q) (log_natCast_nonneg N)))
    exact sum_le_sum fun q hq => (Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.1
  by_contra! h
  have h8 : (8:ℝ) ≤ u N p := by exact_mod_cast (show 8 ≤ u N p by omega)
  linarith only [hl,hv,ht,h8]

#print axioms free_lower
#print axioms med_cap

/-- Positive and negative parts of the signed row after deleting the two
side intervals and the medium marks. -/
def negative (N : ℕ) := ∑ p ∈ Unified77.free N, max 0 (-row N p)
def markedLate (N : ℕ) := ∑ p ∈ Unified77.free N with 1 ≤ u N p, latePay N p
def mixedPairs (N : ℕ) := ∑ p ∈ Unified77.free N with 1 ≤ u N p,
  ((Base60.b N p).choose 2:ℝ)

private theorem late_nn (N p : ℕ) : 0 ≤ latePay N p :=
  sum_nonneg fun _ _ => BG01.pay_nonneg _ _

theorem negative_row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0.050857 * ((hits N p).card.choose 2:ℝ) +
      (if 1 ≤ u N p then latePay N p + 0.178 * ((Base60.b N p).choose 2:ℝ) else 0) ≤
        max 0 (-row N p) := by
  have hv := hits_le hn p
  split
  · rename_i h
    have hu := med_cap hn hf
    have hm : 0.050857 * ((u N p).choose 2:ℝ) ≤ 0.178 * ((u N p:ℝ)-1) := by
      interval_cases u N p <;> norm_num [Nat.choose]
    have hh : ((hits N p).card.choose 2:ℝ) ≤ (u N p).choose 2 := by
      exact_mod_cast Nat.choose_le_choose 2 hv
    refine le_trans ?_ (le_max_right _ _)
    unfold row
    linarith only [hm,hh,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
  · rw [Nat.choose_eq_zero_of_lt (show (hits N p).card < 2 by omega)]
    simp

theorem negative_lower (hn : threshold ≤ N) (he : Even N) :
    0.00025718379 * H N + markedLate N + 0.178 * mixedPairs N ≤ negative N := by
  have hs := sum_le_sum (s:=Unified77.free N) fun p hp => negative_row hn hp
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_add_distrib,← mul_sum] at hs
  change 0.050857 * moment N + (markedLate N + 0.178 * mixedPairs N) ≤ negative N at hs
  linarith only [hs,free_lower hn he,P13.hpos (above hn)]

private theorem bare_eq (hn : threshold ≤ N) (hf : p ∈ Unified77.free N)
    (hu : u N p = 0) (hb : Base60.b N p ≤ 1) : row N p = A85N11.adjusted N p := by
  have hm : C86N02.marks N p = ∅ :=
    card_eq_zero.mp ((Article169.A81N07.mid_cnt hn p).trans hu)
  rw [A85N11.adjusted_eq hf hn,C86N02.raw_split hn hf,C86N02.debit,hm,
    sum_empty,A81N07.hits,row,hu,Nat.choose_eq_zero_of_lt (show Base60.b N p < 2 by omega)]
  push_cast
  ring

theorem positive_part (hn : threshold ≤ N) :
    C86N02.rest N = ∑ p ∈ Unified77.free N, max 0 (row N p) := by
  have hsub : B86N11.thin N \ C86N02.single N ⊆ Unified77.free N :=
    fun _ hp => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1
  have eq : (Unified77.free N).filter (fun p => 0 < row N p) =
      B86N11.thin N \ C86N02.single N := by
    ext p
    constructor
    · intro hp
      obtain ⟨hf,hr⟩ := mem_filter.mp hp
      obtain ⟨hu,hb,_⟩ := (C86N02.row_pos_iff hn hf).mp hr
      rw [bare_eq hn hf hu hb] at hr
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hf,hr⟩,by omega⟩,
        fun h => by have := (mem_filter.mp h).2.2; omega⟩
    intro hp
    obtain ⟨ht,hno⟩ := mem_sdiff.mp hp
    obtain ⟨hl,hbu⟩ := mem_filter.mp ht
    have hu : u N p = 0 := by
      by_contra! h
      exact hno (mem_filter.mpr ⟨ht,by omega,by omega⟩)
    exact mem_filter.mpr ⟨hsub hp,by rw [bare_eq hn (hsub hp) hu (by omega)]; exact (mem_filter.mp hl).2⟩
  have hsum : (∑ p ∈ Unified77.free N, max 0 (row N p)) =
      ∑ p ∈ (Unified77.free N).filter (fun p => 0 < row N p), row N p := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · exact max_eq_right (by assumption : 0 < row N p).le
    exact max_eq_left (le_of_not_gt (by assumption))
  rw [hsum,C86N02.rest,← eq]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hf,hr⟩ := mem_filter.mp hp
  obtain ⟨hu,hb,_⟩ := (C86N02.row_pos_iff hn hf).mp hr
  exact (bare_eq hn hf hu hb).symm

theorem credit_identity (hn : threshold ≤ N) :
    C86N02.credit N = outside N + negative N := by
  have h : C86N02.rest N - negative N = ∑ p ∈ Unified77.free N, row N p := by
    rw [positive_part hn,negative,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases le_total 0 (row N p) with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]
  linarith only [h,C86N02.net_identity hn]

def extra (N : ℕ) := outside N + markedLate N + 0.178 * mixedPairs N + Balance87.credit N

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N :=
  add_nonneg (add_nonneg (add_nonneg (C86N02.outside_nn hn)
    (sum_nonneg fun _ _ => late_nn _ _)) (mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => Nat.cast_nonneg _))) (Balance87.credit_nn hn he)

theorem refund_lower (hn : threshold ≤ N) (he : Even N) :
    0.00025718379 * H N + extra N ≤ Panel87.credit N := by
  unfold extra Panel87.credit
  linarith only [credit_identity hn,negative_lower hn he]

theorem left_signed (hn : threshold ≤ N) :
    Close87.left N = (∑ p ∈ Unified77.free N, row N p) - outside N - Balance87.credit N := by
  unfold Close87.left Panel87.credit
  linarith only [C86N02.net_identity hn]

theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + 0.00025718379 * H N + extra N ≤
      0.178 * (Panel87.remaining N).card := by
  unfold Close87.net
  linarith only [Panel87.cap hn,refund_lower hn he]

#print axioms negative_lower
#print axioms credit_identity
#print axioms net_upper

/-! A second bound keeps all non-side payments after removing marked
rows. It uses separate side-pair counts before and after the first cut. -/

def cubic (b : ℕ) : ℝ := 0.178 * ((b:ℝ) - (b.choose 2:ℝ) + (b.choose 3:ℝ))
def bare (N : ℕ) := (Unified77.free N).filter fun p => Base60.b N p = 0 ∧ u N p = 0
def base (N : ℕ) := ∑ p ∈ bare N, row N p
def tail (N : ℕ) := ∑ p ∈ Unified77.free N \ bare N, latePay N p
def missing (N : ℕ) := ∑ p ∈ stage N \ Unified77.free N, cubic (Base60.b N p)
def reserve (N : ℕ) := tail N + missing N + 0.0115 * Fine66.cube N 2 +
  (∑ p ∈ stage N \ Unified77.free N, C86N02.debit N p) +
  0.356 * A78N17.plus00 N + Balance87.credit N

private theorem poly_table : ∀ b ∈ range 12, ∀ t ∈ range 8, b+t ≤ 11 → 1 ≤ b →
    178000 + 178000*b.choose 2 + 50857*(b*t) ≤ 178000*b + 178000*b.choose 3 + 178000*t :=
  by decide +kernel

private theorem poly_nn (_hn : threshold ≤ N) (hp : p ∈ stage N) : 0 ≤ cubic (Base60.b N p) := by
  have h := Article169.C86N03.bound_b (mem_filter.mp hp).1
  have h' : Base60.b N p ≤ 11 := by omega
  interval_cases (Base60.b N p) <;> norm_num [cubic,Nat.choose]

theorem reserve_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ reserve N := by
  have h0 : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ht : 0 ≤ tail N := sum_nonneg fun _ _ => late_nn _ _
  have hm : 0 ≤ missing N := sum_nonneg fun _ hp => poly_nn hn (mem_sdiff.mp hp).1
  have hd : 0 ≤ ∑ p ∈ stage N \ Unified77.free N, C86N02.debit N p := by
    refine sum_nonneg fun p _ => sum_nonneg fun q hq => ?_
    have hl := (Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.1
    unfold C86N02.rate
    linarith only [hl]
  unfold reserve
  linarith only [h0,ht,hm,hd,A78N17.plus_nonneg N,Balance87.credit_nn hn he]

theorem price_row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    row N p + 0.178 * ((Base60.b N p).choose 2:ℝ) +
      0.0115 * ((countAt N p 2).choose 3:ℝ) + 0.050857 * A81N07.hits N p +
      (if p ∈ bare N then 0 else latePay N p) ≤
    cubic (Base60.b N p) + (if p ∈ bare N then row N p else 0) := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  by_cases h : p ∈ bare N
  · obtain ⟨_,hb,hu⟩ := mem_filter.mp h
    have hh := Article169.BQ16.side_eq hs
    norm_num [h,cubic,A81N07.hits,hb,hu,show countAt N p 2 = 0 by omega,Nat.choose]
  rw [ite_eq_right h,ite_eq_right h,add_zero,row,A81N07.hits,cubic]
  by_cases hb : Base60.b N p = 0
  · have hu : 1 ≤ (u N p:ℝ) := by
      have : 1 ≤ u N p := Nat.one_le_iff_ne_zero.mpr (fun he => h (mem_filter.mpr ⟨hf,hb,he⟩))
      exact_mod_cast this
    norm_num [hb,Nat.choose]
    linarith only [hu]
  have he := poly_table (Base60.b N p) (mem_range.mpr
    (by have := Article169.C86N03.bound_b hs; omega)) (u N p)
    (mem_range.mpr (by have := med_cap hn hf; omega))
    (Article169.C86N03.bound_b hs) (by omega)
  have hr := (Nat.cast_le (α:=ℝ)).mpr he
  push_cast at hr
  linarith only [hr]

theorem price_sum (hn : threshold ≤ N) :
    Close87.left N + reserve N + 0.178 * A86N11.countPairs N +
      0.050857 * (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤
        base N + ∑ p ∈ stage N, cubic (Base60.b N p) := by
  have hs : Unified77.free N ⊆ V20.survivors N :=
    fun _ hf => (mem_inter.mp (Support77.clean hn hf)).1
  have ha : Unified77.free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have hb : bare N ⊆ Unified77.free N := filter_subset _ _
  have he : (∑ p ∈ Unified77.free N, if p ∈ bare N then 0 else latePay N p) = tail N := by
    rw [tail,sum_sdiff_eq_sub hb]
    have hh : ∑ p ∈ bare N, latePay N p =
        ∑ p ∈ Unified77.free N, if p ∈ bare N then latePay N p else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hb]
    rw [hh,← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by split <;> simp
  have h0 : (∑ p ∈ Unified77.free N, if p ∈ bare N then row N p else 0) = base N := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hb]; rfl
  have h1 : (∑ p ∈ V20.survivors N \ Unified77.free N, (Balance78.fee N p + A85N11.pair N p +
        0.0221 * (Base60.b N p).choose 2)) =
      ∑ p ∈ V20.survivors N \ Unified77.free N, (0.178 * ((Base60.b N p).choose 2:ℝ) +
        0.0115 * ((countAt N p 2).choose 3:ℝ)) := by
    refine sum_congr rfl fun p hp => ?_
    linarith only [A85N11.paid_pair (mem_sdiff.mp hp).1]
  have h := sum_le_sum (s:=Unified77.free N) fun _ hp => price_row hn hp
  simp only [sum_add_distrib,← mul_sum,he,h0] at h
  rw [left_signed hn,outside,h1,reserve,A86N11.pair_count,Fine66.cube,
    ← sum_sdiff (f:=fun p => cubic (Base60.b N p)) ha]
  simp only [← sum_sdiff hs,sum_add_distrib,← mul_sum,missing]
  linarith only [h]

theorem marked_bound (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + reserve N ≤ base N + 0.409876926 * H N := by
  have ht : (∑ p ∈ stage N, ((Base60.b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg (show stage N ⊆ V20.survivors N from filter_subset _ _)
      fun _ _ _ => Nat.cast_nonneg _
  have h := price_sum hn
  simp only [cubic,sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  have h1 := C86N08.singles_upper hn he
  have h2 := C86N08.stage_lower hn he
  unfold C86N08.singles at h1
  unfold C86N08.stagePairs at h2
  linarith only [h,h1,h2,ht,A86N11.incidence hn he,C86N08.pairs_lower hn he,
    C86N03.cube_upper hn he,P13.hpos (above hn)]

#print axioms reserve_nn
#print axioms price_sum
#print axioms marked_bound

/-! For the surviving unmarked rows use the small-prime sieve first,
then switch to the product bound at the crossover 0.235. The direct
part uses a single discrepancy for all eight integration intervals. -/
namespace Plain
open private Article169.C86N02.corrected Article169.C86N02.scale
  Article169.C86N02.base Article169.C86N02.coeff_eq Article169.C86N02.main
  Article169.C86N02.kernel Article169.C86N02.panel from C86N02
open private Article169.C86N01.harmonic Article169.C86N01.enter from C86N01
open C86N02 (rate act sifted)
open A85N11 (adjusted)
local notation "strip" => Article169.Next75A19.strip
def segment (N : ℕ) := strip N 0.16675 0.235
def total (N : ℕ) := ∑ q ∈ segment N, rate N q * act N q

private theorem cost (hn : threshold ≤ N) : (∑ q ∈ segment N, (1:ℝ)/q.totient) ≤ 1 :=
  (Article169.C86N01.harmonic hn (le_refl 0.16675) (by norm_num : (0.16675:ℝ) ≤ 0.235)).trans
    (by norm_num)

private def err (N m : ℕ) := |Kernel53.test true N m 0.1345 (rad N m) (Kernel53.realAP N) -
    Ideal53.price true N m 0.1345 (rad N m) (T09.X N)|

private theorem discrepancy (hn : threshold ≤ N) (he : Even N) :
    (∑ m ∈ segment N, err N m) ≤ 0.000187 * H N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hb := a.cost
  have hp := P13.hpos (above hn)
  have hf : ∀ m ∈ segment N, 0 < m ∧ m.Coprime N ∧ Ideal53.separated N m 0.1345 := by
    intro m hm
    obtain ⟨pr,hc,hs,_⟩ := Article169.A81N07.facts hn hm
    exact ⟨pr.pos,hc,V04.coprime_small pr (show 0.1345 ≤ size N m by linarith only [hs])⟩
  have hs : ∀ m ∈ segment N, (m:ℝ) * Kernel53.level N 0.1345 (rad N m) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro m hm
  
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    obtain ⟨pr,_,_,hu⟩ := Article169.A81N07.facts hn hm
    have hp := pr.pos
    have hq : (N:ℝ)^size N m = m := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast hp)]
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.1345 ≤ 0.499899 - size N m by linarith only [hu]))]
    calc
      _ = (N:ℝ)^size N m * (N:ℝ)^(0.499899 - size N m) := by rw [hq]
      _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]
  unfold err
  rcases a.spec with h|⟨hm,_⟩
  · have ht : totalErr N ≤ 0.000186 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    refine (A76N02.Triangle.shared_error_at hn (by norm_num : (0:ℝ) < 0.1345)
      (by norm_num : (0:ℝ) ≤ 0.000001) _ (rad N) ?_ hf hs).trans ?_
    · exact fun _ _ => A81N07.small_beta hn he (by norm_num) (by norm_num) true _
    linarith only [ht,hp]
  refine (Article169.C86N02.corrected hn he hm true _ (rad N) hf hs).trans ?_
  have hk : 0 ≤ 1/10^8 * (T09.X N * Q11.density (small N 0.1345)) :=
    mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.1345).le)
  linarith only [hb,hp,mul_le_of_le_one_right hk (cost hn),
    Article169.C86N02.scale hn he]

private theorem factor {d : ℕ} (hn : threshold ≤ N) (hl : 0.16675 ≤ size N d) (hu : size N d ≤ 0.235) :
    Kernel53.factor true N 0.1345 (rad N d) ≤
      (3.56214521 * 0.1345) / (0.499899 - size N d) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.1345 (rad N d)) / log (Core53.z N 0.1345) =
      (0.499899-size N d)/0.1345 := by
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.1345 ≤ 0.499899-size N d by linarith only [hu])),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have hx : 0 < (0.499899-size N d)/0.1345 := div_pos (by linarith only [hu]) (by norm_num)
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ hx ((div_le_iff₀ (by norm_num)).mpr (by linarith only [hl])),
    div_div_eq_mul_div]
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right BP15.constant_upper (by norm_num : (0:ℝ) ≤ 0.1345))
    (by linarith only [hu] : 0 ≤ 0.499899-size N d)) he).trans ?_
  rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ (by linarith only [hu] : 0 < 0.499899-size N d)]
  linarith only [hl]

private theorem rate_nn (hn : threshold ≤ N) (hq : q ∈ segment N) : 0 ≤ rate N q := by
  unfold rate
  linarith only [(Article169.A81N07.facts hn hq).2.2.1]

private theorem point (hn : threshold ≤ N) (he : Even N) (hq : q ∈ segment N) :
    rate N q * act N q ≤ Article169.C86N02.base N * Article169.C86N02.main N q + 0.1185 * err N q := by
  obtain ⟨pq,_,hl,hu⟩ := Article169.A81N07.facts hn hq
  have ht := Article169.C86N02.coeff_eq pq
  have hX : 0 ≤ Article169.C86N02.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have hw := rate_nn hn hq
  have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.1345) q (rad N q)).2
  have hi' := sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N q 0.1345 (rad N q) (Kernel53.realAP N) -
      Ideal53.price true N q 0.1345 (rad N q) (T09.X N)))
  refine (mul_le_mul_of_nonneg_left (hi.trans hi') hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by unfold rate; linarith only [hu]) (abs_nonneg _))
  have hh : rate N q * Kernel53.factor true N 0.1345 (rad N q) ≤ Article169.C86N02.kernel (size N q) := by
    unfold Article169.C86N02.kernel
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (factor hn hl hu.le) hw
  unfold Article169.C86N02.main
  rw [← ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (by positivity : (0:ℝ) ≤ 1/q.totient)) hX)
  unfold Article169.C86N02.base Ideal53.price
  exact le_of_eq (by ring)


private theorem surface (hn : threshold ≤ N) :
    (∑ q ∈ segment N, Article169.C86N02.main N q) ≤ 0.04595668 := by
  unfold segment
  have s0 := Article169.A86N11.split_interval hn
    (by norm_num : (0.16675:ℝ) ≤ 0.17528125) (by norm_num : (0.17528125:ℝ) ≤ 0.235)
  rw [s0.1,sum_union s0.2]
  have h0 := Article169.C86N02.panel hn (a:=0.16675) (b:=0.17528125) 1.69853344316 0.21096487777 0.04989614191
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.C86N02.kernel]) (by norm_num [Article169.C86N02.kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s1 := Article169.A86N11.split_interval hn
    (by norm_num : (0.17528125:ℝ) ≤ 0.1838125) (by norm_num : (0.1838125:ℝ) ≤ 0.235)
  rw [s1.1,sum_union s1.2]
  have h1 := Article169.C86N02.panel hn (a:=0.17528125) (b:=0.1838125) 1.79022108839 0.22703600284 0.04752438960
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.C86N02.kernel]) (by norm_num [Article169.C86N02.kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s2 := Article169.A86N11.split_interval hn
    (by norm_num : (0.1838125:ℝ) ≤ 0.19234375) (by norm_num : (0.19234375:ℝ) ≤ 0.235)
  rw [s2.1,sum_union s2.2]
  have h2 := Article169.C86N02.panel hn (a:=0.1838125) (b:=0.19234375) 1.88953868196 0.24529181800 0.04536791950
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.C86N02.kernel]) (by norm_num [Article169.C86N02.kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s3 := Article169.A86N11.split_interval hn
    (by norm_num : (0.19234375:ℝ) ≤ 0.200875) (by norm_num : (0.200875:ℝ) ≤ 0.235)
  rw [s3.1,sum_union s3.2]
  have h3 := Article169.C86N02.panel hn (a:=0.19234375) (b:=0.200875) 1.99735696331 0.26602999056 0.04339868823
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.C86N02.kernel]) (by norm_num [Article169.C86N02.kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s4 := Article169.A86N11.split_interval hn
    (by norm_num : (0.200875:ℝ) ≤ 0.20940625) (by norm_num : (0.20940625:ℝ) ≤ 0.235)
  rw [s4.1,sum_union s4.2]
  have h4 := Article169.C86N02.panel hn (a:=0.200875) (b:=0.20940625) 2.11467453212 0.28959615719 0.04159332111
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.C86N02.kernel]) (by norm_num [Article169.C86N02.kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s5 := Article169.A86N11.split_interval hn
    (by norm_num : (0.20940625:ℝ) ≤ 0.2179375) (by norm_num : (0.2179375:ℝ) ≤ 0.235)
  rw [s5.1,sum_union s5.2]
  have h5 := Article169.C86N02.panel hn (a:=0.20940625) (b:=0.2179375) 2.24264106019 0.31639314796 0.03993217926
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.C86N02.kernel]) (by norm_num [Article169.C86N02.kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s6 := Article169.A86N11.split_interval hn
    (by norm_num : (0.2179375:ℝ) ≤ 0.22646875) (by norm_num : (0.22646875:ℝ) ≤ 0.235)
  rw [s6.1,sum_union s6.2]
  have h6 := Article169.C86N02.panel hn (a:=0.2179375) (b:=0.22646875) 2.38258557287 0.34689230519 0.03839864187
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.C86N02.kernel]) (by norm_num [Article169.C86N02.kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have h7 := Article169.C86N02.panel hn (a:=0.22646875) (b:=0.235) 2.53605110629 0.38164745271 0.03697854783
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Article169.C86N02.kernel]) (by norm_num [Article169.C86N02.kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

theorem early (hn : threshold ≤ N) (he : Even N) :
    total N ≤ 0.383708 * H N := by
  have ht := sum_le_sum fun q hq => point hn he (q:=q) hq
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hX : 0 ≤ Article169.C86N02.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have hm := mul_le_mul_of_nonneg_left (surface hn) hX
  unfold Article169.C86N02.base at ht hm
  unfold total
  linarith only [ht,hm,Article169.C86N02.scale hn he,discrepancy hn he,P13.hpos (above hn)]

#print axioms early

open C86N10 (core bill)
open private Article169.BP11.cut_iff from Route59.P11
open private Article169.A81N07.side_cnt from A81N07
open A81N07 (left)

def seen (N p : ℕ) := (segment N).filter fun q => q ∣ N-p
def fee (N p : ℕ) := ∑ q ∈ seen N p, rate N q
def saved (N p : ℕ) := if seen N p = ∅ then max 0 (-row N p) else
  0.178 * (((seen N p).card:ℝ)-1) + ∑ q ∈ (N-p).primeFactors \ seen N p, pay N q
def refund (N : ℕ) := (∑ p ∈ sifted N \ bare N, fee N p) + ∑ p ∈ bare N, saved N p

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N := by
  refine add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ hq =>
    rate_nn hn (mem_filter.mp hq).1) (sum_nonneg fun p _ => ?_)
  unfold saved
  split
  · exact le_max_left _ _
  next h =>
    have hc := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
      (by exact_mod_cast (show 1 ≤ (seen N p).card from hc))))
      (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)

theorem transpose (N : ℕ) : (∑ p ∈ sifted N, fee N p) = total N := by
  simp only [fee,seen,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [act,← V04.sift_mark,expand _ _ _ (is_prime _ _),mul_sum,sifted,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold indicator V04.mark
  split_ifs <;> ring

theorem included (hn : threshold ≤ N) : bare N ⊆ sifted N := by
  intro p hp
  obtain ⟨hf,hb,hu⟩ := mem_filter.mp hp
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have hs := (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  rw [Article169.A81N07.stage_eq] at hs
  refine mem_filter.mpr ⟨(mem_filter.mp hs).1,fun q hq hd => ?_⟩
  obtain ⟨h,huq,hnd⟩ := mem_filter.mp hq
  have pr := is_prime N _ q hq
  have hl : 0.105 ≤ size N q := le_of_not_gt fun hh =>
    (mem_filter.mp hs).2 q (mem_filter.mpr ⟨h,hh,hnd⟩) hd
  have hleft : q ∈ left N := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Article169.BP11.cut_iff hn pr).mpr huq),pr⟩,?_⟩,hnd⟩
    intro hx
    exact hl.not_gt ((Article169.BP11.cut_iff hn pr).mp (mem_range.mp (mem_filter.mp hx).1))
  have hz : ((left N).filter fun q => q ∣ N-p).card = 0 :=
    (Article169.A81N07.side_cnt hn hv).trans hb
  exact (card_pos.mpr ⟨q,mem_filter.mpr ⟨hleft,hd⟩⟩).ne' hz

theorem charged (hn : threshold ≤ N) (hp : p ∈ bare N) (hs : seen N p ≠ ∅) :
    row N p + saved N p = fee N p := by
  obtain ⟨hf,hb,hu⟩ := mem_filter.mp hp
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have hside := Article169.BQ16.side_eq hv
  have h2 : countAt N p 2 = 0 := by omega
  have hoff : Base60.off N p = ∅ := card_eq_zero.mp ((BQ01.card hv).symm.trans hb)
  have hmarks : C86N02.marks N p = ∅ :=
    card_eq_zero.mp ((Article169.A81N07.mid_cnt hn p).trans hu)
  have hsub : seen N p ⊆ (N-p).primeFactors := by
    intro q hq
    obtain ⟨hr,hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(Article169.A81N07.facts hn hr).1,hd,
      (zero_lt_one.trans (mem_filter.mp hv).2.1).ne'⟩
  have hsum : fee N p + (∑ q ∈ seen N p, pay N q) = ((seen N p).card:ℝ)*0.178 := by
    rw [fee,← sum_add_distrib,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun q hq => ?_
    have hU := (Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.2
    have h : pay N q = 0.2945 - size N q := max_eq_right (by unfold Base57.y; linarith only [hU])
    rw [h,rate]; ring
  rw [row,saved,ite_eq_right hs,latePay,hmarks,A79N07.others,hoff,sdiff_empty,sdiff_empty,
    sum_sdiff_eq_sub hsub,hu,hb,h2]
  norm_num [Nat.choose]
  linarith only [hsum]

theorem local_bound (hn : threshold ≤ N) (hp : p ∈ bare N) :
    row N p + saved N p ≤ fee N p + if p ∈ core N 0.235 then adjusted N p else 0 := by
  have hnn : 0 ≤ if p ∈ core N 0.235 then adjusted N p else 0 := by
    split
    · next h => exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2.le
    exact le_rfl
  by_cases hs : seen N p = ∅
  · rw [fee,hs,sum_empty,zero_add,saved,ite_eq_left hs]
    by_cases hr : 0 < row N p
    · obtain ⟨hf,hb,hu⟩ := mem_filter.mp hp
      have eq := bare_eq hn hf hu (by omega)
      have hl : p ∈ A85N11.live N := mem_filter.mpr ⟨hf,eq ▸ hr⟩
      have ht : p ∈ B86N11.thin N := mem_filter.mpr ⟨hl,by omega⟩
      have hx : p ∈ C86N01.blank N := mem_filter.mpr ⟨ht,hb,hu⟩
      have hc : p ∈ core N 0.235 := by
        refine mem_filter.mpr ⟨ht,hb,fun q hq => le_of_not_gt fun hq' => ?_⟩
        obtain ⟨pr,cr,lr⟩ := (C86N01.geometry hn hx).2 q hq
        have hseen : q ∈ seen N p := mem_filter.mpr ⟨Article169.C86N01.enter hn pr cr lr hq',
          (Nat.mem_primeFactors.mp hq).2.1⟩
        rw [hs] at hseen
        exact notMem_empty q hseen
      rw [max_eq_left (neg_nonpos.mpr hr.le),add_zero,ite_eq_left hc,eq]
    rw [max_eq_right (neg_nonneg.mpr (le_of_not_gt hr)),add_neg_cancel]
    exact hnn
  rw [charged hn hp hs]
  exact le_add_of_nonneg_right hnn

theorem account (hn : threshold ≤ N) :
    Article169.A88N02.base N + refund N ≤ total N + bill N 0.235 := by
  have h := sum_le_sum (s:=bare N) fun p hp => local_bound hn hp
  rw [sum_add_distrib,sum_add_distrib,← sum_filter] at h
  have hcap : (∑ p ∈ (bare N).filter (fun p => p ∈ core N 0.235), adjusted N p) ≤ bill N 0.235 :=
    sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
      (fun _ hp _ => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.le)
  rw [Article169.A88N02.base,refund,sum_sdiff_eq_sub (included hn),transpose]
  linarith only [h,hcap]

#print axioms refund_nn
#print axioms account

/-! Charge the inner harmonic sum at its upper endpoint.  Its first
moment accounts for the main mass; C86N10.triangle bounds the deficit. -/
open Next75A03 (interval)
open C86N10 (leftSet block harm triangle union_mass sieve good_left cover core_mono)
open private Article169.A85N10.pos_interval from A85N10
open private Article169.A76N05.moment from A76N05
variable {a b x : ℝ}

def ratio (b : ℝ) := (1+b+4/10^12)/(2*(1-b))
private theorem ratio_pos (ha : 0.166633 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    0 < ratio b := div_pos (by linarith) (by linarith)

theorem inner (hn : threshold ≤ N) (ha : 0.166633 ≤ a) (hl : a ≤ x)
    (hu : x ≤ b) (hb : b ≤ 1/3) :
    (∑ r ∈ interval N x ((1-x)/2), (r:ℝ)⁻¹) ≤
      (((1-x)/2-x+2/10^12)/a) * ratio b := by
  let y := (1-x)/2
  let d := y-x+2/10^12
  let S := interval N x y
  have hx : 0.01 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hy : x ≤ y := by unfold y; linarith
  have hy0 := hx0.trans_le hy
  have hd : 0 ≤ d := by unfold d; linarith
  have hs : ∀ r ∈ S, r.Prime ∧ x ≤ size N r ∧ size N r ≤ y := by
    intro r hr
    obtain ⟨pr,h1,h2⟩ := Article169.A85N10.pos_interval hn hr
    exact ⟨pr,h1,h2.le⟩
  have ht : (∑ r ∈ S, (r:ℝ)⁻¹ * size N r) ≤ d := by
    refine le_trans ?_ ((Article169.A76N05.moment hn hx hy).trans (by unfold d; linarith))
    refine sum_le_sum fun r hr => ?_
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by linarith only [hx,(hs r hr).2.1])
      (sub_pos.mpr (by exact_mod_cast (hs r hr).1.one_lt)) (by linarith)
  have e : (∑ r ∈ S, (r:ℝ)⁻¹) * y =
      (∑ r ∈ S, (r:ℝ)⁻¹ * size N r) + ∑ r ∈ S, (r:ℝ)⁻¹ * (y-size N r) := by
    rw [sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hc := ratio_pos ha (hl.trans hu) hb
  have hv : x+d/2 ≤ y * ratio b := by
    have h : (1-b)/2 * ratio b = (1+b+4/10^12)/4 := by
      unfold ratio
      field_simp [show 1-b ≠ 0 by linarith]
      ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (1-b)/2 ≤ y by
      unfold y; linarith only [hu]) hc.le)
    rw [h]
    unfold d y
    linarith only [hu]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hd (by linarith : 0 < a) hl) hc.le)
  apply le_of_mul_le_mul_right _ hy0
  rw [e]
  refine (add_le_add ht (triangle hn hx hy hs)).trans ?_
  calc
    _ = (d/x)*(x+d/2) := by change d + d^2/(2*x) = _; field_simp
    _ ≤ (d/x)*(y*ratio b) := mul_le_mul_of_nonneg_left hv (div_nonneg hd hx0.le)
    _ = _ := by ring

def area (a b : ℝ) :=
  (((b-a+2/10^12) * ((1-3*b)/2+2/10^12) + (3/4)*(b-a+2/10^12)^2) / a^2) * ratio b

theorem area_bound (hn : threshold ≤ N) (ha : 0.166633 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    ∑ m ∈ leftSet N a b, (m:ℝ)⁻¹ ≤ area a b := by
  have ha' : 0.01 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  let S := interval N a b
  have hs : ∀ r ∈ S, r.Prime ∧ a ≤ size N r ∧ size N r ≤ b := by
    intro r hr
    obtain ⟨pr,h1,h2⟩ := Article169.A85N10.pos_interval hn hr
    exact ⟨pr,h1,h2.le⟩
  have e : 0 ≤ (1-3*b)/2+2/10^12 := by linarith
  refine (sum_le_sum_of_subset_of_nonneg (show leftSet N a b ⊆ S.biUnion (block N)
    from filter_subset _ _) (fun _ _ _ => by positivity)).trans ((union_mass S N).trans ?_)
  refine le_trans (b:=((∑ r ∈ S, (r:ℝ)⁻¹) * (((1-3*b)/2+2/10^12)/a) +
    (∑ r ∈ S, (r:ℝ)⁻¹ * (b-size N r)) * ((3/2)/a)) * ratio b) ?_ ?_
  · rw [sum_mul,sum_mul,← sum_add_distrib,sum_mul]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨pr,hl,hu⟩ := hs r hr
    rw [block,sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left pr.pos h)]
    simp only [Nat.cast_mul,mul_inv_rev,← sum_mul]
    refine (mul_le_mul_of_nonneg_right (inner hn ha hl hu hb) (by positivity : 0 ≤ (r:ℝ)⁻¹)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right (harm hn ha' hab hs) (div_nonneg e ha0.le))
    (mul_le_mul_of_nonneg_right (triangle hn ha' hab hs) (by positivity)))
    (ratio_pos ha hab hb).le).trans_eq ?_
  unfold area
  ring

theorem band_card (hn : threshold ≤ N) (he : Even N)
    (ha : 0.166633 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    ((core N a \ core N b).card:ℝ) ≤ (24.00535 * area a b + 1/10^99) * H N := by
  have h := (card_le_card (cover hn a b)).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_range _).le card_image_le))
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  have hp := (P13.hpos (above hn)).le
  have harea := mul_le_mul_of_nonneg_left (area_bound hn ha hab hb)
    (show 0 ≤ 24.00535 * H N by positivity)
  linarith only [hp,h',Product86.cutoff_small hn,sieve hn he (good_left (b:=b) hn ha),harea]

theorem band (hn : threshold ≤ N) (he : Even N)
    (ha : 0.166633 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    bill N a - bill N b ≤
      ((24.00535 * area a b + 1/10^99) * min 0.178 (b-0.1165)) * H N := by
  have hp : 0 ≤ min (0.178:ℝ) (b-0.1165) := le_min (by norm_num) (by linarith)
  rw [bill,bill,← sum_sdiff_eq_sub (core_mono N hab)]
  refine (sum_le_sum (fun i hi => C86N10.price hn hi)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (band_card hn he ha hab hb) hp).trans_eq (by ring)
#print axioms band

private theorem step (hn : threshold ≤ N) (he : Even N)
    (a b k : ℝ) (ha : 0.166633 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3)
    (hc : (24.00535 * area a b + 1/10^99) * min 0.178 (b-0.1165) ≤ k) :
    bill N a - bill N b ≤ k * H N :=
  (band hn he ha hab hb).trans (mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le)

private theorem block0 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.235 - bill N 0.245 ≤ 0.059315622 * H N := by
  have h0 := step hn he 0.235 0.236 0.006166141 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h1 := step hn he 0.236 0.237 0.006115084 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h2 := step hn he 0.237 0.238 0.006063609 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h3 := step hn he 0.238 0.239 0.006011726 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h4 := step hn he 0.239 0.240 0.005959444 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h5 := step hn he 0.240 0.241 0.005906771 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h6 := step hn he 0.241 0.242 0.005853717 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h7 := step hn he 0.242 0.243 0.005800289 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h8 := step hn he 0.243 0.244 0.005746496 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h9 := step hn he 0.244 0.245 0.005692345 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem block1 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.245 - bill N 0.255 ≤ 0.053871631 * H N := by
  have h10 := step hn he 0.245 0.246 0.005637843 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h11 := step hn he 0.246 0.247 0.005583000 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h12 := step hn he 0.247 0.248 0.005527820 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h13 := step hn he 0.248 0.249 0.005472313 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h14 := step hn he 0.249 0.250 0.005416483 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h15 := step hn he 0.250 0.251 0.005360339 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h16 := step hn he 0.251 0.252 0.005303886 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h17 := step hn he 0.252 0.253 0.005247131 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h18 := step hn he 0.253 0.254 0.005190079 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h19 := step hn he 0.254 0.255 0.005132737 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  linarith only [h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

private theorem block2 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.255 - bill N 0.265 ≤ 0.048113611 * H N := by
  have h20 := step hn he 0.255 0.256 0.005075111 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h21 := step hn he 0.256 0.257 0.005017205 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h22 := step hn he 0.257 0.258 0.004959026 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h23 := step hn he 0.258 0.259 0.004900579 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h24 := step hn he 0.259 0.260 0.004841869 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h25 := step hn he 0.260 0.261 0.004782900 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h26 := step hn he 0.261 0.262 0.004723679 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h27 := step hn he 0.262 0.263 0.004664208 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h28 := step hn he 0.263 0.264 0.004604494 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h29 := step hn he 0.264 0.265 0.004544540 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  linarith only [h20, h21, h22, h23, h24, h25, h26, h27, h28, h29]

private theorem block3 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.265 - bill N 0.275 ≤ 0.042098183 * H N := by
  have h30 := step hn he 0.265 0.266 0.004484351 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h31 := step hn he 0.266 0.267 0.004423931 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h32 := step hn he 0.267 0.268 0.004363284 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h33 := step hn he 0.268 0.269 0.004302414 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h34 := step hn he 0.269 0.270 0.004241325 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h35 := step hn he 0.270 0.271 0.004180021 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h36 := step hn he 0.271 0.272 0.004118505 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h37 := step hn he 0.272 0.273 0.004056780 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h38 := step hn he 0.273 0.274 0.003994851 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h39 := step hn he 0.274 0.275 0.003932721 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  linarith only [h30, h31, h32, h33, h34, h35, h36, h37, h38, h39]

private theorem block4 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.275 - bill N 0.285 ≤ 0.035867915 * H N := by
  have h40 := step hn he 0.275 0.276 0.003870392 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h41 := step hn he 0.276 0.277 0.003807869 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h42 := step hn he 0.277 0.278 0.003745153 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h43 := step hn he 0.278 0.279 0.003682248 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h44 := step hn he 0.279 0.280 0.003619157 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h45 := step hn he 0.280 0.281 0.003555883 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h46 := step hn he 0.281 0.282 0.003492428 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h47 := step hn he 0.282 0.283 0.003428795 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h48 := step hn he 0.283 0.284 0.003364986 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h49 := step hn he 0.284 0.285 0.003301004 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  linarith only [h40, h41, h42, h43, h44, h45, h46, h47, h48, h49]

private theorem block5 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.285 - bill N 0.2945 ≤ 0.028131823 * H N := by
  have h50 := step hn he 0.285 0.286 0.003236851 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h51 := step hn he 0.286 0.287 0.003172530 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h52 := step hn he 0.287 0.288 0.003108043 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h53 := step hn he 0.288 0.289 0.003043392 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h54 := step hn he 0.289 0.290 0.002978578 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h55 := step hn he 0.290 0.291 0.002913605 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h56 := step hn he 0.291 0.292 0.002848474 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h57 := step hn he 0.292 0.293 0.002783187 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h58 := step hn he 0.293 0.294 0.002717745 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h59 := step hn he 0.294 0.2945 0.001329418 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  linarith only [h50, h51, h52, h53, h54, h55, h56, h57, h58, h59]

private theorem block6 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.2945 - bill N 0.304 ≤ 0.021601515 * H N := by
  have h60 := step hn he 0.2945 0.295 0.001309391 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h61 := step hn he 0.295 0.296 0.002564793 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h62 := step hn he 0.296 0.297 0.002485602 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h63 := step hn he 0.297 0.298 0.002407140 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h64 := step hn he 0.298 0.299 0.002329394 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h65 := step hn he 0.299 0.300 0.002252356 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h66 := step hn he 0.300 0.301 0.002176016 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h67 := step hn he 0.301 0.302 0.002100362 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h68 := step hn he 0.302 0.303 0.002025385 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h69 := step hn he 0.303 0.304 0.001951076 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  linarith only [h60, h61, h62, h63, h64, h65, h66, h67, h68, h69]

private theorem block7 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.304 - bill N 0.314 ≤ 0.015564102 * H N := by
  have h70 := step hn he 0.304 0.305 0.001877426 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h71 := step hn he 0.305 0.306 0.001804424 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h72 := step hn he 0.306 0.307 0.001732063 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h73 := step hn he 0.307 0.308 0.001660331 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h74 := step hn he 0.308 0.309 0.001589222 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h75 := step hn he 0.309 0.310 0.001518726 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h76 := step hn he 0.310 0.311 0.001448835 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h77 := step hn he 0.311 0.312 0.001379539 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h78 := step hn he 0.312 0.313 0.001310832 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h79 := step hn he 0.313 0.314 0.001242704 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  linarith only [h70, h71, h72, h73, h74, h75, h76, h77, h78, h79]

private theorem block8 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.314 - bill N 0.324 ≤ 0.008801945 * H N := by
  have h80 := step hn he 0.314 0.315 0.001175148 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h81 := step hn he 0.315 0.316 0.001108156 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h82 := step hn he 0.316 0.317 0.001041719 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h83 := step hn he 0.317 0.318 0.000975831 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h84 := step hn he 0.318 0.319 0.000910483 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h85 := step hn he 0.319 0.320 0.000845668 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h86 := step hn he 0.320 0.321 0.000781380 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h87 := step hn he 0.321 0.322 0.000717610 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h88 := step hn he 0.322 0.323 0.000654352 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h89 := step hn he 0.323 0.324 0.000591598 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  linarith only [h80, h81, h82, h83, h84, h85, h86, h87, h88, h89]

private theorem block9 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.324 - bill N (1/3) ≤ 0.002583619 * H N := by
  have h90 := step hn he 0.324 0.325 0.000529342 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h91 := step hn he 0.325 0.326 0.000467577 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h92 := step hn he 0.326 0.327 0.000406297 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h93 := step hn he 0.327 0.328 0.000345494 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h94 := step hn he 0.328 0.329 0.000285162 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h95 := step hn he 0.329 0.330 0.000225295 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h96 := step hn he 0.330 0.331 0.000165887 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h97 := step hn he 0.331 0.332 0.000106931 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h98 := step hn he 0.332 0.333 0.000048422 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  have h99 := step hn he 0.333 (1/3) 0.000003212 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [area,ratio,min_def])
  linarith only [h90, h91, h92, h93, h94, h95, h96, h97, h98, h99]

theorem middle (hn : threshold ≤ N) (he : Even N) :
    bill N 0.235 - bill N 0.2945 ≤ 0.267398785 * H N := by
  linarith only [block0 hn he, block1 hn he, block2 hn he, block3 hn he, block4 hn he, block5 hn he]

theorem last (hn : threshold ≤ N) (he : Even N) :
    bill N 0.2945 - bill N (1/3) ≤ 0.048551181 * H N := by
  linarith only [block6 hn he, block7 hn he, block8 hn he, block9 hn he]

theorem switched (hn : threshold ≤ N) (he : Even N) :
    bill N 0.235 ≤ 0.315949966 * H N := by
  linarith only [middle hn he,last hn he,C86N10.end_bill hn,P13.hpos (above hn)]

theorem unmarked (hn : threshold ≤ N) (he : Even N) :
    Article169.A88N02.base N + refund N ≤ 0.699657966 * H N := by
  linarith only [account hn,early hn he,switched hn he]

#print axioms inner
#print axioms switched
#print axioms unmarked
end Plain

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + reserve N + Plain.refund N ≤ 1.109534892 * H N := by
  linarith only [marked_bound hn he,Plain.unmarked hn he]

theorem signed_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ Unified77.free N, row N p) + reserve N + Plain.refund N ≤
    1.109534892 * H N + outside N + Balance87.credit N := by
  linarith only [absolute hn he,left_signed hn]

#print axioms absolute
#print axioms signed_upper

/-! Reinsert the sharpened terminal product interval in the actual
Panel87 calculation, without assuming a bound for the main count. -/
open Cut87 (bill cut tailRows)
open Panel87 (middle remaining)

theorem budget (hn : threshold ≤ N) (he : Even N) :
    0.227991578868324178 * H N < Close87.net N + 0.178 * Close86.gap N := by
  have hs : C86N01.first N 0.16675 0.16935 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h1 : bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  have h2 : bill N (C86N10.core N 0.2945) ≤ 0.048551181 * H N := by
    have hh := Plain.last hn he
    rw [C86N10.end_bill hn,sub_zero] at hh
    exact hh
  have hx : bill N (tailRows N 39000) ≤ bill N (middle N) + bill N (C86N01.first N 0.16675 0.16935) :=
    cut N _ _ hs
  unfold Close87.net remaining
  linarith only [Panel87.trimmed hn he,h1,h2,hx,
    cut N (middle N) (C86N10.core N 0.2945) (filter_subset _ _)]

theorem panel_row (hn : threshold ≤ N) (hp : p ∈ remaining N) :
    A85N11.adjusted N p + latePay N p = 0.178 := by
  obtain ⟨hl,hu,hr⟩ := Panel87.shape hn hp
  have hf := (mem_filter.mp hl).1
  have hb : Base60.b N p ≤ 1 := by rcases hr with h|h <;> omega
  have hs := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  rw [← bare_eq hn hf hu hb,row,hu,Nat.choose_eq_zero_of_lt (show Base60.b N p < 2 by omega),
    Nat.choose_eq_zero_of_lt (show countAt N p 2 < 3 by omega)]
  simp

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.228248762658324178 * H N + extra N + (∑ p ∈ remaining N, latePay N p) <
      0.178 * ((remaining N).card:ℝ) + 0.178 * Close86.gap N := by
  have hs := sum_congr (s₁:=remaining N) rfl fun p hp => panel_row hn hp
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have h := budget hn he
  unfold Close87.net bill at h
  linarith only [h,hs,refund_lower hn he]

#print axioms budget
#print axioms density
#print axioms extra_nn
#print axioms refund_lower
end Article169.A88N02
