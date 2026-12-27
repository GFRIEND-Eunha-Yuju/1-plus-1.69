import Route59.P15
import Pair77
import B76N02

/-! Pay the two-side remainder of Pair77 at the actual logarithmic size
of its unordered pair.  Keep both the unused incidences and every payment
of a third prime.  A single discrepancy budget covers all three rectangles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A78N02
open Finset Sift Real BQ16 Tables Base57 V04 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ16.side_eq from Route60.Q16
attribute [local irreducible] Mertens52.eps
variable {N p q r i j d : ℕ} {t : Finset ℕ}

def two (N : ℕ) := (Pair77.rows N).filter fun p => Base60.b N p = 2
def bill (N : ℕ) := ∑ p ∈ two N, Pair77.weight N p
def sides (N : ℕ) := J12a.band N 1 ∪ J12a.band N 2
def hits (N p : ℕ) := (sides N).filter fun q => q ∣ N-p
def pairs (N : ℕ) := (sides N).powersetCard 2
def rate (N : ℕ) (t : Finset ℕ) := (∑ q ∈ t, size N q) - 0.1165
def stage (N : ℕ) := (pool N).filter fun p => ∀ q ∈ small N 0.105, ¬ q ∣ N-p
def incidence (N p : ℕ) := ∑ t ∈ pairs N with modulus t ∣ N-p, rate N t
def extra (N p : ℕ) := ∑ q ∈ (N-p).primeFactors \ hits N p, Base57.pay N q
def unused (N : ℕ) := ∑ p ∈ stage N \ two N, incidence N p
def saved (N : ℕ) := unused N + ∑ p ∈ two N, extra N p

private theorem side_facts (hn : threshold ≤ N) (hq : q ∈ sides N) :
    q.Prime ∧ q.Coprime N ∧ 0.105 ≤ size N q ∧ size N q < 0.1345 := by
  have ht : q ∈ G19.late N ∧ (level N q = 1 ∨ level N q = 2) := by
    simpa only [sides,mem_union,J12a.band,mem_filter,← and_or_left] using hq
  obtain ⟨pr,hc,_⟩ := Prime55.facts hn ht.1
  have hl := (V18.le_level_iff (N:=N) (q:=q) (by decide : 1 ≤ 1) (by decide)).mp
    (show 1 ≤ level N q by omega)
  have hu := mt (V18.le_level_iff (N:=N) (q:=q) (by decide : 1 ≤ 3) (by decide)).mpr
    (show ¬ 3 ≤ level N q by omega)
  norm_num [edges,List.getD] at hl hu
  exact ⟨pr,hc,by unfold size; linarith only [hl],by unfold size; linarith only [hu]⟩

private theorem bounds (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    0.0935 ≤ rate N t ∧ rate N t ≤ 0.1525 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨q,r,hqr,rfl⟩ := card_eq_two.mp hc
  obtain ⟨_,_,hq,hq'⟩ := side_facts hn (hs (mem_insert_self _ _))
  obtain ⟨_,_,hr,hr'⟩ := side_facts hn (hs (mem_insert_of_mem (mem_singleton_self _)))
  rw [rate,sum_pair hqr]
  constructor <;> linarith only [hq,hq',hr,hr']

theorem hits_card (hn : threshold ≤ N) (hp : p ∈ two N) : (hits N p).card = 2 := by
  obtain ⟨ht,hb⟩ := mem_filter.mp hp
  have hs := (mem_inter.mp (Support77.clean hn (mem_filter.mp ht).1)).1
  rw [Article169.BQ16.side_eq hs] at hb
  rw [hits,sides,filter_union,card_union_of_disjoint]
  · exact hb
  · refine disjoint_left.mpr fun q h1 h2 => ?_
    have a : level N q = 1 := (mem_filter.mp (mem_filter.mp h1).1).2
    have b : level N q = 2 := (mem_filter.mp (mem_filter.mp h2).1).2
    omega

theorem side_net (hn : threshold ≤ N) (hp : p ∈ two N) :
    Unified77.side N p - Pair77.fee N p = 0.2945 := by
  obtain ⟨ht,hb⟩ := mem_filter.mp hp
  have hs := (mem_inter.mp (Support77.clean hn (mem_filter.mp ht).1)).1
  rw [Article169.BQ16.side_eq hs] at hb
  unfold Pair77.fee Unified77.side
  have hc : countAt N p 1 ≤ 2 := by omega
  interval_cases h : countAt N p 1 <;>
    rw [show countAt N p 2 = 2 - countAt N p 1 by omega,h] <;>
    norm_num [Pair77.units,Nat.choose]

private theorem included (hn : threshold ≤ N) : two N ⊆ stage N := by
  intro p hp
  have ht := (mem_filter.mp hp).1
  have hv := (mem_inter.mp (Support77.clean hn (mem_filter.mp ht).1)).1
  have hm := (mem_filter.mp hv).2.1
  refine mem_filter.mpr ⟨(mem_filter.mp hv).1,fun q hq hd => ?_⟩
  have h := Nat.mem_primeFactors.mpr ⟨is_prime _ _ _ hq,hd,(zero_lt_one.trans hm).ne'⟩
  exact (Pair77.geometry hn ht).2.2.2.2.1 q h |>.not_gt (mem_filter.mp hq).2.1

private theorem hits_sub (hn : threshold ≤ N) (hp : p ∈ two N) :
    hits N p ⊆ (N-p).primeFactors := by
  have hm := (mem_filter.mp (mem_filter.mp (included hn hp)).1).2.1
  intro q hq
  obtain ⟨hs,hd⟩ := mem_filter.mp hq
  exact Nat.mem_primeFactors.mpr ⟨(side_facts hn hs).1,hd,(zero_lt_one.trans hm).ne'⟩

theorem point (hn : threshold ≤ N) (hp : p ∈ two N) :
    Pair77.weight N p + extra N p = rate N (hits N p) := by
  have hpay : ∀ q ∈ hits N p, Base57.pay N q = 0.2945 - size N q := by
    intro q hq
    have hu := (side_facts hn (mem_filter.mp hq).1).2.2.2
    exact max_eq_right (by unfold y; linarith)
  rw [Pair77.weight,score,extra,sum_sdiff_eq_sub (hits_sub hn hp),sum_congr rfl hpay,
    sum_sub_distrib,sum_const,nsmul_eq_mul,hits_card hn hp,Nat.cast_ofNat,rate,Base57.cost]
  linarith only [side_net hn hp]

theorem incident_pairs (hn : threshold ≤ N) (p : ℕ) :
    ((pairs N).filter fun t => modulus t ∣ N-p) = (hits N p).powersetCard 2 := by
    ext t
    rw [mem_filter,pairs,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,hc⟩,hd⟩
      have he := (Q10.forall_dvd_iff_prod_dvd t _ (fun q hq => (side_facts hn (hs hq)).1)).mpr hd
      exact ⟨fun q hq => mem_filter.mpr ⟨hs hq,he q hq⟩,hc⟩
    · rintro ⟨hs,hc⟩
      have hi : t ⊆ sides N := hs.trans (filter_subset _ _)
      exact ⟨⟨hi,hc⟩,(Q10.forall_dvd_iff_prod_dvd t _ (fun q hq => (side_facts hn (hi hq)).1)).mp
        fun q hq => (mem_filter.mp (hs hq)).2⟩

theorem row_eq (hn : threshold ≤ N) (hp : p ∈ two N) :
    incidence N p = Pair77.weight N p + extra N p := by
  rw [incidence,incident_pairs hn,← hits_card hn hp,powersetCard_self,sum_singleton,point hn hp]

def mass (N : ℕ) := ∑ t ∈ pairs N, rate N t * restricted N 0.105 (fun _ => 1) (modulus t)

theorem exact_mass (hn : threshold ≤ N) : bill N + saved N = mass N := by
  have h : (∑ p ∈ stage N, incidence N p) = mass N := by
    simp only [incidence,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← sift_mark,expand _ _ _ (is_prime _ _),mul_sum,stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator mark
    split_ifs <;> ring
  have he := sum_congr (s₁ := two N) rfl fun p hp => row_eq hn hp
  rw [sum_add_distrib] at he
  rw [← h,← sum_sdiff (included hn),he,bill,saved,unused]
  ring

theorem saved_nonneg (hn : threshold ≤ N) : 0 ≤ saved N :=
  add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ ht =>
    (by norm_num : (0:ℝ) ≤ 0.0935).trans (bounds hn (mem_filter.mp ht).1).1)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_left _ _)

/- Sieve at 0.105. Both marked primes are separated from all sifted primes.
The whole range of Buchstab arguments lies below 3. -/
private def rad (N d : ℕ) := (N:ℝ) ^ (0.499899 - size N d)
private def err (N d : ℕ) := |Kernel53.test true N d 0.105 (rad N d) (Kernel53.realAP N) -
    Ideal53.price true N d 0.105 (rad N d) (T09.X N)|
private def main (N : ℕ) (t : Finset ℕ) := rate N t *
  Ideal53.price true N (modulus t) 0.105 (rad N (modulus t)) (T09.X N)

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

private theorem discrepancy (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ pairs N, err N (modulus t)) ≤ 1.000000000001 * totalErr N := by
  have inj : Set.InjOn modulus ↑(pairs N) :=
    V11.modulus_injOn fun t ht q hq => (side_facts hn ((mem_powersetCard.mp ht).1 hq)).1
  rw [← sum_image inj,show (1.000000000001:ℝ) = 1 + 0.000000000001 by norm_num]
  refine A76N02.Triangle.shared_error_at hn (by norm_num : (0:ℝ) < 0.105)
    (by norm_num) _ (rad N) ?_ ?_ ?_
  · intro d _
    refine (BL04.beta_small hn he (by norm_num [ordinary] : ordinary ≤ 0.105) _).trans ?_
    have hpow : (10:ℝ)^15 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)
  · intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    obtain ⟨hp,hc,hs,_⟩ := pair_info hn ht
    exact ⟨hp,hc,hs⟩
  · intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    obtain ⟨hp,_,_,hx⟩ := pair_info hn ht
    have hq : (N:ℝ)^size N (modulus t) = modulus t := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast hp)]
    have hu := (bounds hn ht).2
    unfold rate at hu
    rw [Kernel53.level,Core53.z,rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899 - size N (modulus t) by linarith only [hu,hx]))]
    calc
      _ = (N:ℝ)^size N (modulus t) * (N:ℝ)^(0.499899 - size N (modulus t)) := by rw [hq]
      _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]

private theorem transfer (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ (∑ t ∈ pairs N, main N t) + 0.152500000000153 * totalErr N := by
  have h := mul_le_mul_of_nonneg_left (discrepancy hn he) (by norm_num : (0:ℝ) ≤ 0.1525)
  refine le_trans ?_ (add_le_add le_rfl (h.trans (by linarith only [Band55.total_nonneg N])))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (modulus t) (rad N (modulus t))).2
  have hi' := sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N (modulus t) 0.105 (rad N (modulus t)) (Kernel53.realAP N) -
      Ideal53.price true N (modulus t) 0.105 (rad N (modulus t)) (T09.X N)))
  have hb := bounds hn ht
  refine (mul_le_mul_of_nonneg_left (hi.trans hi') ((by norm_num : (0:ℝ) ≤ 0.0935).trans hb.1)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _))

private theorem scale (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N 0.105) ≤ 10.694467 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.105) (by norm_num))
  refine (mul_le_mul (R66A03.mass_le hn) hd
    (positive_density he 0.105).le (by positivity)).trans ?_
  rw [show 1.000000000001 * (N:ℝ) / log N * (1.12291902 / 0.105 * CN N / log N) =
    (1.000000000001 * (1.12291902 / 0.105)) * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

private theorem factor (hn : threshold ≤ N) (hl : 0.21 ≤ size N d) (hu : size N d ≤ 0.269) :
    Kernel53.factor true N 0.105 (rad N d) ≤
      (3.56214521 * 0.105) / (0.499899 - size N d) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.105 (rad N d)) / log (Core53.z N 0.105) =
      (0.499899-size N d)/0.105 := by
    rw [Kernel53.level,Core53.z,rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899-size N d by linarith only [hu])),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have hx : 0 < (0.499899-size N d)/0.105 := div_pos (by linarith only [hu]) (by norm_num)
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ hx ((div_le_iff₀ (by norm_num)).mpr (by linarith only [hl])),
    div_div_eq_mul_div]
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right BP15.constant_upper (by norm_num : (0:ℝ) ≤ 0.105))
    (by linarith only [hu] : 0 ≤ 0.499899-size N d)) he).trans ?_
  rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ (by linarith only [hu] : 0 < 0.499899-size N d)]
  linarith only [hl]

private def kernel (s : ℝ) := 4.000001 * (s-0.1165) / (0.499899-s)
private def price (N p q : ℕ) := kernel (size N p + size N q) * Z13.a p * Z13.a q

private theorem nn (hn : threshold ≤ N) (hp : p ∈ sides N) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (side_facts hn hp).1.one_le))

private theorem price_nn (hn : threshold ≤ N) (hp : p ∈ sides N) (hq : q ∈ sides N) :
    0 ≤ price N p q := by
  obtain ⟨_,_,hl,hu⟩ := side_facts hn hp
  obtain ⟨_,_,hl',hu'⟩ := side_facts hn hq
  exact mul_nonneg (mul_nonneg (div_nonneg
    (mul_nonneg (by norm_num) (by linarith only [hl,hl'])) (by linarith only [hu,hu']))
    (nn hn hp)) (nn hn hq)

private theorem main_point (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ sides N) (hq : q ∈ sides N) (hne : p ≠ q) :
    main N {p,q} ≤ H N * price N p q := by
  have hs : ({p,q} : Finset ℕ) ⊆ sides N := by
    intro r h
    rcases mem_insert.mp h with rfl|h
    · exact hp
    · rwa [mem_singleton.mp h]
  have ht : ({p,q} : Finset ℕ) ∈ pairs N := mem_powersetCard.mpr
    ⟨hs,card_eq_two.mpr ⟨p,q,hne,rfl⟩⟩
  obtain ⟨_,_,_,hx⟩ := pair_info hn ht
  rw [sum_pair hne] at hx
  obtain ⟨_,_,hl,hu⟩ := side_facts hn hp
  obtain ⟨_,_,hl',hu'⟩ := side_facts hn hq
  have hf := factor (d := modulus {p,q}) hn (by linarith only [hx,hl,hl']) (by linarith only [hx,hu,hu'])
  rw [hx] at hf
  have hd : 0 < 0.499899 - (size N p + size N q) := by linarith only [hu,hu']
  have hh := (mul_le_mul_of_nonneg_left hf
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le)).trans
      (mul_le_mul_of_nonneg_right (scale hn he) (by positivity))
  have ht' : (1:ℝ) / (modulus {p,q}).totient = Z13.a p * Z13.a q := by
    have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := fun r hr => (side_facts hn (hs hr)).1
    rw [← Z13.rho_eq pr, Y05.rho, prod_pair hne]
  have hr : 0 ≤ (size N p + size N q - 0.1165) := by linarith only [hl,hl']
  have hc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (mul_nonneg (nn hn hp) (nn hn hq))) hr
  rw [main,rate,sum_pair hne,Ideal53.price, div_eq_mul_one_div (T09.X N),ht']
  refine le_trans (le_of_eq ?_) (hc.trans ?_)
  · ring
  unfold price kernel
  have hz := mul_nonneg (mul_nonneg (mul_nonneg (P13.hpos (above hn)).le
    (div_nonneg hr hd.le)) (nn hn hp)) (nn hn hq)
  simp only [div_eq_mul_inv] at hz ⊢
  linarith only [hz]

-- Sum both orientations of each pair, dropping the nonnegative diagonal last.
private theorem ordered (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ t ∈ pairs N, main N t) ≤
      H N * ∑ x ∈ sides N ×ˢ sides N, price N x.1 x.2 := by
  let S := sides N ×ˢ sides N
  let f := fun x : ℕ × ℕ => H N * price N x.1 x.2
  let g := fun x : ℕ × ℕ => ({x.1,x.2} : Finset ℕ)
  have hn0 : ∀ x ∈ S, 0 ≤ f x := fun _ h => mul_nonneg (P13.hpos (above hn)).le
    (price_nn hn (mem_product.mp h).1 (mem_product.mp h).2)
  rw [mul_sum, mul_sum]
  refine le_trans (b := ∑ t ∈ pairs N, ∑ x ∈ S with g x = t, f x) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun x => g x = {p,q}) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hx]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) sub
      (fun x h _ => hn0 x (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]),two_mul]
    refine add_le_add (main_point hn he hp hq hpq) ?_
    rw [pair_comm p q]
    exact main_point hn he hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x h _ => hn0 x h

/- Two successive secants with nonnegative increments.  Each rectangle
uses both first logarithmic moments, including their product. -/
private theorem chord {a b x u v : ℝ} (hl : a ≤ x) (hu : x ≤ b) (hab : a < b)
    (hb : b < 0.499899) (hv : 0 ≤ v)
    (ha : kernel a ≤ u + v * (a-a)) (hr : kernel b ≤ u + v * (b-a)) :
    kernel x ≤ u + v * (x-a) := by
  unfold kernel at ha hr ⊢
  rw [div_le_iff₀ (by linarith : 0 < 0.499899-a)] at ha
  rw [div_le_iff₀ (by linarith : 0 < 0.499899-b)] at hr
  rw [div_le_iff₀ (by linarith : 0 < 0.499899-x)]
  refine (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp ?_
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg hv (sub_pos.mpr hab).le)
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
  linarith only [h1,h2,h3]

private theorem surface {a b c d x y f k l m : ℝ} (hab : a < b) (hcd : c < d)
    (hd : b+d < 0.499899) (hx : a ≤ x) (hx' : x ≤ b) (hy : c ≤ y) (hy' : y ≤ d)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h0 : kernel (a+c) ≤ f)
    (h1 : kernel (b+c) ≤ f+k*(b-a))
    (h2 : kernel (a+d) ≤ f+l*(d-c))
    (h3 : kernel (b+d) ≤ f+k*(b-a)+l*(d-c)+m*(b-a)*(d-c)) :
    kernel (x+y) ≤ f+k*(x-a)+l*(y-c)+m*(x-a)*(y-c) := by
  have ha := chord (a:=a+c) (b:=a+d) (x:=a+y) (u:=f) (v:=l)
    (by linarith) (by linarith) (by linarith) (by linarith) hl
    (by linarith only [h0]) (by linarith only [h2])
  have hb := chord (a:=b+c) (b:=b+d) (x:=b+y) (u:=f+k*(b-a)) (v:=l+m*(b-a))
    (by linarith) (by linarith) (by linarith) hd
    (add_nonneg hl (mul_nonneg hm (sub_pos.mpr hab).le))
    (by linarith only [h1]) (by linarith only [h3])
  have ht := chord (a:=a+y) (b:=b+y) (x:=x+y) (u:=f+l*(y-c)) (v:=k+m*(y-c))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (add_nonneg hk (mul_nonneg hm (sub_nonneg.mpr hy)))
    (by linarith only [ha]) (by linarith only [hb])
  linarith only [ht]

private def shift (N : ℕ) (a : ℝ) (q : ℕ) := (size N q - a) * Z13.a q
private def mass0 (N i : ℕ) := ∑ q ∈ J12a.band N i, Z13.a q
private def mass1 (N i : ℕ) (a : ℝ) := ∑ q ∈ J12a.band N i, shift N a q

private structure Data (N i : ℕ) (a b w m : ℝ) : Prop where
  lt : a < b
  loc : ∀ q ∈ J12a.band N i, a ≤ size N q ∧ size N q ≤ b
  pos : ∀ q ∈ J12a.band N i, 0 ≤ Z13.a q
  mass : mass0 N i ≤ w
  moment : mass1 N i a ≤ m

private theorem getData (hn : threshold ≤ N) (hi : i ∈ Icc 1 2) {a b w m z : ℝ}
    (ea : Range52.edge i = a) (eb : Range52.edge (i+1) = b)
    (ha : 0 ≤ a) (hab : a < b) (hw : (BL09.width i:ℝ) ≤ w)
    (hz : z ≤ mass0 N i) (hm : b-a+1/10^12-a*z ≤ m) : Data N i a b w m := by
  obtain ⟨hil,hiu⟩ := mem_Icc.mp hi
  have h := (show i < 16 by omega)
  refine ⟨hab,?_,?_,(BL09.band_numeric hn h).trans hw,?_⟩
  · intro q hq
    have he : level N q = i := (mem_filter.mp hq).2
    rw [← ea,← eb]
    exact ⟨(V18.le_level_iff hil (by omega)).mp he.ge,
      le_of_not_gt fun h => (show ¬ i+1 ≤ level N q by omega)
        ((V18.le_level_iff (by omega) (by omega)).mpr h.le)⟩
  · intro q hq
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by
      exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.one_le))
  have hu := BE15.moment hn h
  rw [ea,eb] at hu
  refine le_trans ?_ ((sub_le_sub hu (mul_le_mul_of_nonneg_left hz ha)).trans hm)
  rw [mass1,mass0,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun q hq => le_of_eq (by unfold shift size Z13.a; ring)

private theorem one (hn : threshold ≤ N) :
    Data N 1 0.105 0.1195 0.129356022 0.000917617901 := by
  refine getData hn (by decide) ?_ ?_ (by norm_num) (by norm_num) ?_ (BD11.band1 hn) ?_ <;>
    norm_num [Range52.edge,edges,BL09.width,List.getD]

private theorem twoData (hn : threshold ≤ N) :
    Data N 2 0.1195 0.1345 0.118247828 0.000869384795 := by
  refine getData hn (by decide) ?_ ?_ (by norm_num) (by norm_num) ?_ (BD11.band2 hn) ?_ <;>
    norm_num [Range52.edge,edges,BL09.width,List.getD]

private def cell (N i j : ℕ) := ∑ p ∈ J12a.band N i, ∑ q ∈ J12a.band N j, price N p q

private theorem integrate {a b c d u v s t f k l m B : ℝ}
    (hi : Data N i a b u s) (hj : Data N j c d v t)
    (hd : b+d < 0.499899) (hf : 0 ≤ f) (hk : 0 ≤ k) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h0 : kernel (a+c) ≤ f)
    (h1 : kernel (b+c) ≤ f+k*(b-a))
    (h2 : kernel (a+d) ≤ f+l*(d-c))
    (h3 : kernel (b+d) ≤ f+k*(b-a)+l*(d-c)+m*(b-a)*(d-c))
    (hb : f*u*v + k*s*v + l*u*t + m*s*t ≤ B) :
    cell N i j ≤ B := by
  have h0i : 0 ≤ mass0 N i := sum_nonneg hi.pos
  have h0j : 0 ≤ mass0 N j := sum_nonneg hj.pos
  have h1i : 0 ≤ mass1 N i a :=
    sum_nonneg fun q h => mul_nonneg (sub_nonneg.mpr (hi.loc q h).1) (hi.pos q h)
  have h1j : 0 ≤ mass1 N j c :=
    sum_nonneg fun q h => mul_nonneg (sub_nonneg.mpr (hj.loc q h).1) (hj.pos q h)
  have tri {x X y Y r : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x ≤ X) (hY : y ≤ Y) :
      r*x*y ≤ r*X*Y := mul_le_mul (mul_le_mul_of_nonneg_left hX hr) hY hy
        (mul_nonneg hr (hx.trans hX))
  refine le_trans ?_ ((add_le_add (add_le_add (add_le_add
    (tri hf h0i h0j hi.mass hj.mass) (tri hk h1i h0j hi.moment hj.mass))
    (tri hl h0i h1j hi.mass hj.moment)) (tri hm h1i h1j hi.moment hj.moment)).trans hb)
  have expand (r : ℝ) (f g : ℕ → ℝ) :
      r * (∑ p ∈ J12a.band N i, f p) * (∑ q ∈ J12a.band N j, g q) =
        ∑ p ∈ J12a.band N i, ∑ q ∈ J12a.band N j, r * f p * g q := by
    conv => lhs; arg 1; rw [mul_sum]
    rw [sum_mul]
    exact sum_congr rfl fun p hp => mul_sum _ _ _
  unfold mass0 mass1 cell
  simp only [expand,← sum_add_distrib]
  refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
  have h := surface hi.lt hj.lt hd (hi.loc p hp).1 (hi.loc p hp).2
    (hj.loc q hq).1 (hj.loc q hq).2 hk hl hm h0 h1 h2 h3
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (hi.pos p hp)) (hj.pos q hq)).trans_eq ?_
  unfold shift
  ring

private theorem integral (hn : threshold ≤ N) :
    (∑ x ∈ sides N ×ˢ sides N, price N x.1 x.2) ≤ 2 * 0.05765538 := by
  have h11 : cell N 1 1 ≤ 0.0262714523 := by
    refine integrate (one hn) (one hn) (f:=1.29010481) (k:=19.20887806)
      (l:=19.20887806) (m:=147.25145021) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [kernel]
  have h12 : cell N 1 2 ≤ 0.0288534738 := by
    refine integrate (one hn) (twoData hn) (f:=1.56863354) (k:=21.34402409)
      (l:=21.38500739) (m:=173.76659308) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [kernel]
  have h22 : cell N 2 2 ≤ 0.0313323583 := by
    refine integrate (twoData hn) (twoData hn) (f:=1.87812189) (k:=23.90462299)
      (l:=23.90462299) (m:=207.05696420) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [kernel]
  have h21 : cell N 2 1 = cell N 1 2 := by
    unfold cell
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    unfold price
    rw [add_comm (size N q),mul_right_comm]
  have dis : Disjoint (J12a.band N 1) (J12a.band N 2) := by
    refine disjoint_left.mpr fun q h1 h2 => ?_
    have a : level N q = 1 := (mem_filter.mp h1).2
    have b : level N q = 2 := (mem_filter.mp h2).2
    omega
  rw [sum_product]
  simp only [sides,sum_union dis,sum_add_distrib]
  unfold cell at *
  linarith only [h11,h12,h21,h22]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    bill N + saved N ≤ 0.05765538 * H N + 0.152500000000153 * totalErr N := by
  rw [exact_mass hn]
  have h := (ordered hn he).trans (mul_le_mul_of_nonneg_left (integral hn) (P13.hpos (above hn)).le)
  linarith only [transfer hn he,h]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    bill N ≤ 0.05765538 * H N + 0.152500000000153 * totalErr N :=
  (le_add_of_nonneg_right (saved_nonneg hn)).trans (joint hn he)

/-- The other factors, after removing both side primes (even in one band). -/
def others (N p : ℕ) := (N-p).primeFactors \ hits N p

theorem rank_split (hn : threshold ≤ N) :
    bill N = (∑ p ∈ two N with (N-p).primeFactorsList.length = 3, Pair77.weight N p) +
      ∑ p ∈ two N with (N-p).primeFactorsList.length = 4, Pair77.weight N p := by
  rw [bill,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rcases (Pair77.geometry hn (mem_filter.mp hp).1).2.2.2.1 with h|h <;> simp [h]

private theorem others_card (hn : threshold ≤ N) (hp : p ∈ two N) :
    (others N p).card = (N-p).primeFactorsList.length - 2 := by
  have hc := Support77.clean hn (mem_filter.mp (mem_filter.mp hp).1).1
  rw [others,card_sdiff_of_subset (hits_sub hn hp),hits_card hn hp,(BG19.clean_sizes hc).1]

private theorem total_size (hn : threshold ≤ N) (hp : p ∈ two N) :
    0.9999999 < (∑ q ∈ others N p, size N q) + ∑ q ∈ hits N p, size N q ∧
    (∑ q ∈ others N p, size N q) + ∑ q ∈ hits N p, size N q < 1 := by
  have hf := (mem_filter.mp (mem_filter.mp hp).1).1
  have hc := Support77.clean hn hf
  have hl := (mem_filter.mp hf).1
  rw [others,sum_sdiff (hits_sub hn hp),(BG19.clean_sizes hc).2]
  obtain ⟨h0,hr,_⟩ := mem_filter.mp hl
  obtain ⟨hpr,hlt,_⟩ := Exceptions.conditions h0 hr
  have hm := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  constructor
  · unfold size
    linarith only [Z18.live_log_lower hn hl]
  · rw [size,div_lt_one (log_pos (by exact_mod_cast hr.1.trans hm))]
    exact log_lt_log (by exact_mod_cast zero_lt_one.trans hr.1) (by exact_mod_cast hm)

theorem rank_three (hn : threshold ≤ N) (hp : p ∈ two N)
    (hk : (N-p).primeFactorsList.length = 3) :
    Pair77.weight N p = rate N (hits N p) ∧
    ∀ q ∈ others N p, 0.7309999 < size N q ∧ size N q ≤ 0.79 := by
  have hc := others_card hn hp
  rw [hk] at hc
  obtain ⟨q,hq⟩ := card_eq_one.mp hc
  obtain ⟨hl,hu⟩ := total_size hn hp
  rw [hq,sum_singleton] at hl hu
  have hb := bounds hn (show hits N p ∈ pairs N from
    mem_powersetCard.mpr ⟨filter_subset _ _,hits_card hn hp⟩)
  unfold rate at hb
  have hq' : 0.7309999 < size N q := by linarith only [hl,hb.2]
  have hz : extra N p = 0 := by
    change (∑ q ∈ others N p, Base57.pay N q) = 0
    rw [hq,sum_singleton,Base57.pay,y,max_eq_left (by linarith only [hq'] : 0.2945-size N q ≤ 0)]
  refine ⟨by simpa only [hz,add_zero] using point hn hp,?_⟩
  intro r hr
  rw [hq,mem_singleton] at hr
  subst r
  exact ⟨hq',by linarith only [hu,hb.1]⟩

theorem by_type (hn : threshold ≤ N) (hp : p ∈ two N) :
    Pair77.weight N p + extra N p ≤ 0.1225 + 0.015 * countAt N p 2 := by
  let S (i : ℕ) := (J12a.band N i).filter fun q => q ∣ N-p
  have h1 : (∑ q ∈ S 1, size N q) ≤ (countAt N p 1:ℝ) * 0.1195 := by
    have h := sum_le_sum (s := S 1) fun q hq => ((one hn).loc q (mem_filter.mp hq).1).2
    rw [sum_const,nsmul_eq_mul] at h
    exact h
  have h2 : (∑ q ∈ S 2, size N q) ≤ (countAt N p 2:ℝ) * 0.1345 := by
    have h := sum_le_sum (s := S 2) fun q hq => ((twoData hn).loc q (mem_filter.mp hq).1).2
    rw [sum_const,nsmul_eq_mul] at h
    exact h
  have hd : Disjoint (S 1) (S 2) := by
    refine disjoint_left.mpr fun q hq hr => ?_
    have a : level N q = 1 := (mem_filter.mp (mem_filter.mp hq).1).2
    have b : level N q = 2 := (mem_filter.mp (mem_filter.mp hr).1).2
    omega
  have he : hits N p = S 1 ∪ S 2 := filter_union _ _ _
  have hc := hits_card hn hp
  rw [he,card_union_of_disjoint hd] at hc
  have hcr : (countAt N p 1:ℝ) + countAt N p 2 = 2 := by
    exact_mod_cast (show countAt N p 1 + countAt N p 2 = 2 from hc)
  rw [point hn hp,rate,he,sum_union hd]
  linarith only [h1,h2,hcr]

theorem floor_size (hn : threshold ≤ N) (hp : p ∈ two N) (hq : q ∈ others N p) :
    Pair77.weight N p + (0.172 - 0.015 * countAt N p 2) ≤ size N q := by
  have h : 0.2945 - size N q ≤ extra N p :=
    (le_max_right _ _).trans (single_le_sum (f:=Base57.pay N) (fun _ _ => le_max_left _ _) hq)
  linarith only [h,by_type hn hp]

/-- For two marks of band 1, a third mark in bands 3 through 5 is
impossible. For a mixed pair it cannot be in bands 3 or 4. -/
theorem exclusion (hn : threshold ≤ N) (hp : p ∈ two N) (hq : q ∈ others N p) :
    (countAt N p 2 = 0 → 6 ≤ level N q) ∧
    (countAt N p 2 = 1 → 5 ≤ level N q) ∧ 0.142 < size N q := by
  have hw : 0 < Pair77.weight N p := (mem_filter.mp (mem_filter.mp hp).1).2
  have hx := floor_size hn hp hq
  have hc := (mem_filter.mp hp).2
  rw [Article169.BQ16.side_eq
    (mem_inter.mp (Support77.clean hn (mem_filter.mp (mem_filter.mp hp).1).1)).1] at hc
  have h2 : (countAt N p 2:ℝ) ≤ 2 := by exact_mod_cast (show countAt N p 2 ≤ 2 by omega)
  refine ⟨fun h => ?_,fun h => ?_,by linarith only [hw,hx,h2]⟩
  · apply (V18.le_level_iff (by decide) (by decide)).mpr
    rw [h,Nat.cast_zero] at hx
    norm_num [edges,List.getD]
    unfold size at hx
    linarith only [hx,hw]
  · apply (V18.le_level_iff (by decide) (by decide)).mpr
    rw [h,Nat.cast_one] at hx
    norm_num [edges,List.getD]
    unfold size at hx
    linarith only [hx,hw]

theorem rank_four (hn : threshold ≤ N) (hp : p ∈ two N)
    (hk : (N-p).primeFactorsList.length = 4) :
    ∃ q r : ℕ, q ≠ r ∧ others N p = {q,r} ∧ size N q ≤ size N r ∧
      0.36549995 < size N r ∧ size N r + Pair77.weight N p < 0.589 ∧
      extra N p = Base57.pay N q ∧ Pair77.weight N p =
        rate N (hits N p) - Base57.pay N q := by
  have hc := others_card hn hp
  rw [hk] at hc
  obtain ⟨x,z,hxz,hpair⟩ := card_eq_two.mp hc
  have hs : ∃ q r : ℕ, q ≠ r ∧ others N p = {q,r} ∧ size N q ≤ size N r := by
    rcases le_total (size N x) (size N z) with h|h
    · exact ⟨x,z,hxz,hpair,h⟩
    · exact ⟨z,x,hxz.symm,hpair.trans (pair_comm _ _),h⟩
  obtain ⟨q,r,hqr,ho,hle⟩ := hs
  obtain ⟨hl,hu⟩ := total_size hn hp
  rw [ho,sum_pair hqr] at hl hu
  have hb := (bounds hn (show hits N p ∈ pairs N from
    mem_powersetCard.mpr ⟨filter_subset _ _,hits_card hn hp⟩)).2
  unfold rate at hb
  have hr : 0.36549995 < size N r := by linarith only [hb,hl,hle]
  have he : extra N p = Base57.pay N q := by
    change (∑ q ∈ others N p, Base57.pay N q) = _
    have hz : Base57.pay N r = 0 := max_eq_left (by unfold y; linarith only [hr])
    rw [ho,sum_pair hqr,hz,add_zero]
  have hh := point hn hp
  rw [he] at hh
  refine ⟨q,r,hqr,ho,hle,hr,?_,he,by linarith only [hh]⟩
  unfold rate at hh
  linarith only [hu,hh,show 0.2945 - size N q ≤ Base57.pay N q from le_max_right _ _]

/-- Keep the entire contribution of the pairs not used on the target.
An individual side prime of a k-side complement occurs k-1 times. -/
private theorem through (s : Finset ℕ) (hq : q ∈ s) :
    ((s.powersetCard 2).filter fun t => q ∈ t).card = s.card - 1 := by
  let f (r : ℕ) : Finset ℕ := {q,r}
  have eq : (s.powersetCard 2).filter (fun t => q ∈ t) = (s.erase q).image f := by
    ext t
    rw [mem_filter,mem_powersetCard,mem_image]
    constructor
    · rintro ⟨⟨hs,hc⟩,ht⟩
      have hh : (t.erase q).card = 1 := by rw [card_erase_of_mem ht,hc]
      obtain ⟨r,hr⟩ := card_eq_one.mp hh
      have hm : r ∈ t.erase q := hr.symm ▸ mem_singleton_self _
      refine ⟨r,mem_erase.mpr ⟨(mem_erase.mp hm).1,hs (mem_erase.mp hm).2⟩,?_⟩
      unfold f
      rw [← hr,insert_erase ht]
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨hn,hm⟩ := mem_erase.mp hr
      refine ⟨⟨?_,card_eq_two.mpr ⟨q,r,hn.symm,rfl⟩⟩,mem_insert_self _ _⟩
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact hq
      · rwa [mem_singleton.mp ha]
  rw [eq,card_image_of_injOn,card_erase_of_mem hq]
  intro r hr u hu h
  have he : r ∈ f u := h ▸ (show r ∈ f r from mem_insert_of_mem (mem_singleton_self _))
  exact mem_singleton.mp ((mem_insert.mp he).resolve_left (mem_erase.mp hr).1)

theorem exact_credit (hn : threshold ≤ N) (p : ℕ) :
    incidence N p = (((hits N p).card - 1 : ℕ):ℝ) *
      ∑ q ∈ hits N p, (size N q - 0.05825) := by
  let s := hits N p
  have eq : ∀ t ∈ s.powersetCard 2, rate N t =
      ∑ q ∈ s, if q ∈ t then size N q - 0.05825 else 0 := by
    intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    have hf : s.filter (fun q => q ∈ t) = t := by
      ext q
      rw [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hs h,h⟩⟩
    rw [← sum_filter,hf,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,rate]
    push_cast
    ring
  rw [incidence,incident_pairs hn,sum_congr rfl eq,sum_comm,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,through s hq]

theorem credit_floor (hn : threshold ≤ N) (p : ℕ) :
    (((hits N p).card - 1 : ℕ):ℝ) *
      (0.04675 * countAt N p 1 + 0.06125 * countAt N p 2) ≤ incidence N p := by
  rw [exact_credit hn]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  let S (i : ℕ) := (J12a.band N i).filter fun q => q ∣ N-p
  have hd : Disjoint (S 1) (S 2) := by
    refine disjoint_left.mpr fun q hq hr => ?_
    have a : level N q = 1 := (mem_filter.mp (mem_filter.mp hq).1).2
    have b : level N q = 2 := (mem_filter.mp (mem_filter.mp hr).1).2
    omega
  have he : hits N p = S 1 ∪ S 2 := filter_union _ _ _
  rw [he,sum_union hd]
  apply add_le_add
  · change 0.04675 * ((S 1).card:ℝ) ≤ _
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => by linarith only [((one hn).loc q (mem_filter.mp hq).1).1]
  · change 0.06125 * ((S 2).card:ℝ) ≤ _
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => by linarith only [((twoData hn).loc q (mem_filter.mp hq).1).1]

def other (N : ℕ) := (Pair77.rows N).filter fun p => Base60.b N p ≤ 1

theorem split (hn : threshold ≤ N) :
    Pair77.charge N = (∑ p ∈ other N, Pair77.weight N p) + bill N := by
  rw [Pair77.charge,other,bill,two,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hh := (Pair77.labels hn hp).1
  by_cases h : Base60.b N p = 2
  · simp [h]
  · simp [h,show Base60.b N p ≤ 1 by omega]

/-- Original fee rebate retained. Only zero-side and one-side rows remain. -/
def remaining (N : ℕ) := Pair77.rest N + (500/89) *
  ((∑ p ∈ other N, Pair77.weight N p) - Pair77.rebate N - saved N)

theorem cost_upper (hn : threshold ≤ N) (he : Even N) :
    Pair77.cost N ≤ remaining N + (500/89) *
      (0.05765538 * H N + 0.152500000000153 * totalErr N) := by
  rw [Pair77.cost,split hn,remaining]
  linarith only [joint hn he]

theorem count (hn : threshold ≤ N) (he : Even N) :
    4.95164139639129561 * H N + 5.963748024437799 * (H N / log N) -
      49.041741573035 * totalErr N - remaining N - (OffDiagonal.count N:ℝ) <
        (D b170 N:ℝ) := by
  linarith only [Pair77.count hn he,cost_upper hn he,P13.hpos (above hn),Band55.total_nonneg N]


/-- The surviving sliver with an extra mark of level 3 occurs only on
22, at rank four.  Its payment is already contained in saved. -/
def edgeRows (N : ℕ) := (two N).filter fun p => ∃ q ∈ others N p, level N q = 3
def edgeBill (N : ℕ) := ∑ p ∈ edgeRows N, Pair77.weight N p

theorem edge_point (hn : threshold ≤ N) (hp : p ∈ edgeRows N) :
    (N-p).primeFactorsList.length = 4 ∧ countAt N p 2 = 2 ∧
    Pair77.weight N p < 0.00075 ∧ 607 * Pair77.weight N p ≤ 3 * extra N p := by
  obtain ⟨ht,q,hq,he⟩ := mem_filter.mp hp
  have hs := (mem_inter.mp (Support77.clean hn (mem_filter.mp (mem_filter.mp ht).1).1)).1
  have hc := (mem_filter.mp ht).2
  rw [Article169.BQ16.side_eq hs] at hc
  obtain ⟨h1,h2,_⟩ := exclusion hn ht hq
  have hy : countAt N p 2 = 2 := by omega
  have hu : size N q < 0.14275 := by
    have h := mt (V18.le_level_iff (N:=N) (q:=q) (by decide : 1 ≤ 4) (by decide)).mpr
      (show ¬ 4 ≤ level N q by omega)
    norm_num [edges,List.getD] at h
    unfold size
    linarith only [h]
  have hw := floor_size hn ht hq
  rw [hy,Nat.cast_ofNat] at hw
  have hx : 0.2945 - size N q ≤ extra N p :=
    (le_max_right _ _).trans (single_le_sum (f:=Base57.pay N) (fun _ _ => le_max_left _ _) hq)
  refine ⟨?_,hy,by linarith only [hw,hu],by linarith only [hw,hu,hx]⟩
  rcases (Pair77.geometry hn (mem_filter.mp ht).1).2.2.2.1 with h|h
  · linarith only [hu,((rank_three hn ht h).2 q hq).1]
  · exact h

theorem edge_joint (hn : threshold ≤ N) (he : Even N) :
    bill N + unused N + (607/3) * edgeBill N ≤
      0.05765538 * H N + 0.152500000000153 * totalErr N := by
  have h := sum_le_sum (s := edgeRows N) fun p hp => (edge_point hn hp).2.2.2
  rw [← mul_sum,← mul_sum] at h
  have sub : edgeRows N ⊆ two N := filter_subset _ _
  have hx : (∑ p ∈ edgeRows N, extra N p) ≤ ∑ p ∈ two N, extra N p :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sum_nonneg fun _ _ => le_max_left _ _
  have hj := joint hn he
  rw [saved] at hj
  unfold edgeBill
  linarith only [h,hx,hj]

theorem edge_upper (hn : threshold ≤ N) (he : Even N) :
    edgeBill N ≤ 0.00028355105 * H N + 0.000750000000001 * totalErr N := by
  have sub : edgeRows N ⊆ two N := filter_subset _ _
  have hb : edgeBill N ≤ bill N := sum_le_sum_of_subset_of_nonneg sub fun _ hp _ =>
    (mem_filter.mp (mem_filter.mp hp).1).2.le
  have hu : 0 ≤ unused N := sum_nonneg fun _ _ => sum_nonneg fun _ ht =>
    (by norm_num : (0:ℝ) ≤ 0.0935).trans (bounds hn (mem_filter.mp ht).1).1
  linarith only [hb,hu,edge_joint hn he,P13.hpos (above hn),Band55.total_nonneg N]

#print axioms exact_mass
#print axioms joint
#print axioms upper
#print axioms rank_three
#print axioms rank_four
#print axioms exclusion
#print axioms exact_credit
#print axioms credit_floor
#print axioms count
#print axioms edge_point
#print axioms edge_joint
#print axioms edge_upper
end Article169.A78N02
