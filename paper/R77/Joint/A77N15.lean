import Fusion76
import B76N16
import Short76
import B76N15

/-! Simultaneously credit 001 and 011 on a short side strip, including
the tight five-anchor rows. Both single-pair and B76N15 credits survive. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A77N15
open Finset Sift Anchor57 Base59 Charge55 R70A15
open BQ16 (countAt)
open Base60 (b missed off)
open Side75A15 (collisions positive_at_most_one)
open private Article169.A76N15.stripSub from A76N15
open private Article169.Next75A19.strip Article169.Next75A19.mass
  Article169.Next75A19.strip_mass Article169.Next75A19.sub Article169.Next75A19.dis
  Article169.Next75A19.level_range Article169.Next75A19.marked from Next75A19
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique
  Article169.BQ14.first Article169.BQ14.side_sub Article169.BQ14.support
  Article169.BQ14.moment Article169.BQ14.transpose from Route60.Q14
open private Article169.BD11.inside from Route55.D11
open private Article169.BG17.fits from Route57.G17
open private Article169.R71A12.level_range Article169.R71A12.chord
  Article169.R71A12.family from R71A12
open private Article169.R66A01.constant_lower from R66A01
variable {N p r : ℕ}
local notation "strip" => Article169.Next75A19.strip
local notation "rows" => Article169.BQ14.rows
local notation "pack" => Article169.BQ14.pack
local notation "moment" => Article169.BQ14.moment

def left (N : ℕ) := strip N ordinary 0.098
def right (N : ℕ) := strip N 0.105 0.112
def hits (N p : ℕ) := ((right N).filter fun q ↦ q ∣ N-p).card

theorem left_sub (hn : threshold ≤ N) : left N ⊆ J12a.band N 0 :=
  Article169.A76N15.stripSub hn (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD,ordinary])
    (by norm_num [Range52.edge,Tables.edges,List.getD])
theorem right_sub (hn : threshold ≤ N) : right N ⊆ J12a.band N 1 :=
  Article169.A76N15.stripSub hn (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD])
    (by norm_num [Range52.edge,Tables.edges,List.getD])
private theorem hits_le (hn : threshold ≤ N) (p : ℕ) : hits N p ≤ countAt N p 1 :=
  card_le_card (filter_subset_filter _ (right_sub hn))

section Sieve
open Real Duo55 GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps
private theorem lm (hn : threshold ≤ N) : 0.1185 ≤ Z10.mass (left N) := by
  refine le_trans ?_ (Article169.Next75A19.strip_mass hn
    (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num))
  norm_num [Article169.Next75A19.mass,ordinary]
private theorem rm (hn : threshold ≤ N) : 0.06451 ≤ Z10.mass (right N) := by
  refine le_trans ?_ (Article169.Next75A19.strip_mass hn
    (by norm_num) (by norm_num) (by norm_num))
  norm_num [Article169.Next75A19.mass]

private theorem box (hn : threshold ≤ N) (he : Even N) {a x b y L M c : ℝ}
    (hs : strip N a x ⊆ early N) (ht : strip N b y ⊆ early N)
    (hd : Disjoint (strip N a x) (strip N b y))
    (hu : ∀ t ∈ (rows (strip N a x) (strip N b y)).image pack,
      log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary) ≤ 2.5374)
    (hl : L ≤ Z10.mass (strip N a x)) (hm : M ≤ Z10.mass (strip N b y))
    (hl0 : 0 ≤ L) (hm0 : 1/10^20 ≤ M) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hz : 2.85 * 2 ≤ (2.84969 - c) * ((0.499899 - (x+y*2)) / ordinary)) :
    12.9023388 * H N * c * (L * (M * (M - 1/10^20) / 2)) - 3 * totalErr N ≤
      moment N (strip N a x) (strip N b y) := by
  let W := (rows (strip N a x) (strip N b y)).image pack
  have sub : W ⊆ (early N).powersetCard 3 := Article169.BQ14.support hs ht hd
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hpair := BD11.pair_lower hn (ht.trans (filter_subset _ _)) hm0 hm
  have hmass : L * (M * (M - 1/10^20) / 2) ≤ ∑ t ∈ W, 1 / ((modulus t).totient:ℝ) := by
    refine (mul_le_mul hl hpair (div_nonneg (mul_nonneg (by linarith only [hm0]) (sub_nonneg.mpr hm0)) (by norm_num))
      (hl0.trans hl)).trans_eq ?_
    unfold W
    rw [sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
      Z10.mass,Z10.layer,sum_mul]
    refine sum_congr rfl fun q hq ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun u hU ↦ ?_
    have pq := BD05.early_prime N q (hs hq)
    have su := (mem_powersetCard.mp hU).1
    have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (su h)
    have co : Nat.Coprime q (modulus u) := by
      refine Nat.coprime_prod_right_iff.mpr fun d h ↦ ?_
      exact (Nat.coprime_primes pq (BD05.early_prime N d (ht (su h)))).mpr (fun e ↦ nq (e.symm ▸ h))
    change _ = 1 / ((modulus (insert q u)).totient : ℝ)
    rw [show modulus (insert q u) = q * modulus u from prod_insert nq,
      Nat.totient_mul co,Nat.totient_prime pq,Nat.cast_mul,Nat.cast_sub pq.one_le,Nat.cast_one]
    simp only [one_div,mul_inv]
  have hf (t : Finset ℕ) (ht' : t ∈ W) :
      c ≤ Kernel53.factor false N ordinary (BE07.radius N t) := by
    have hprod : (modulus t:ℝ) ≤ (N:ℝ)^(x+y*2) := by
      obtain ⟨⟨q,u⟩,hw,rfl⟩ := mem_image.mp ht'
      obtain ⟨hq,hU⟩ := mem_product.mp hw
      obtain ⟨su,cu⟩ := mem_powersetCard.mp hU
      have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (su h)
      have ql : (q:ℝ) < (N:ℝ)^x := Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp hq).1).2.2
      change (modulus (insert q u):ℝ) ≤ _
      rw [modulus,prod_insert nq,Nat.cast_mul,show (2:ℝ) = u.card by rw [cu]; norm_num,
        rpow_add h0,Nat.cast_prod,rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
      refine mul_le_mul ql.le ?_ (by positivity) (by positivity)
      exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ h ↦
        (Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp (su h)).1).2.2).le
    have hmt : 0 < (modulus t:ℝ) := by
      exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
        (BD05.early_prime N p ((mem_powersetCard.mp (sub ht')).1 h)).pos)
    have hr : (N:ℝ)^(0.499899 - (x+y*2)) ≤ Kernel53.level N ordinary (BE07.radius N t) := by
      refine le_trans ?_ (le_max_right _ _)
      rw [BE07.radius,le_div_iff₀ hmt]
      refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans ?_
      rw [← rpow_add h0,sub_add_cancel]
    let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
    have hs' : (0.499899 - (x+y*2)) / ordinary ≤ s := by
      have h := log_le_log (by positivity) hr
      rw [log_rpow h0] at h
      unfold s Core53.z
      rw [log_rpow h0]
      exact (div_le_div_iff₀ (by norm_num [ordinary] : 0 < ordinary)
        (mul_pos (by norm_num [ordinary] : 0 < ordinary) (log_pos hN))).mpr (by
          linarith only [mul_le_mul_of_nonneg_right h (by norm_num [ordinary] : 0 ≤ ordinary)])
    have hU : s ≤ 2.5374 := hu t ht'
    have hq := hz.trans (mul_le_mul_of_nonneg_left hs' (by linarith only [hc']))
    have hs2 : 2 ≤ s := by
      by_contra! h
      linarith only [hq,mul_lt_mul_of_pos_left h (by linarith only [hc'] : 0 < 2.84969-c),hc]
    have hch := Article169.R71A12.chord hs2 hU
    have hlog : 0 ≤ log (s-1) := by linarith only [hs2,hch]
    have hcst : (c + 0.000001)*s ≤ cBuchstab * log (s-1) := by
      linarith only [hq,hch,mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower hlog,hs2]
    simp only [Kernel53.factor,Bool.false_eq_true,ite_false]
    rw [buchstabf_eq_on_2_4 _ hs2 (by linarith only [hU])]
    linarith only [(le_div_iff₀ (by linarith only [hs2] : 0 < s)).mpr hcst,Positive54.eps_small]
  have herr : (∑ t ∈ W, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_
      (fun _ h ↦ BG17.support hn (sub h)) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    intro t h
    obtain ⟨l,_,hl'⟩ := Article169.BG17.fits hn (sub h)
    exact ⟨l,hl'⟩
  have hscale := BG08.base_lower hn he
  have hp := P13.hpos (above hn)
  have hpos : 0 ≤ M * (M - 1/10^20) / 2 := div_nonneg (mul_nonneg
    (by linarith only [hm0]) (sub_nonneg.mpr hm0)) (by norm_num)
  have hsum := mul_le_mul (mul_le_mul_of_nonneg_right hscale hc) hmass
    (mul_nonneg hl0 hpos) (mul_nonneg ((show 0 ≤ 12.9023388 * H N by positivity).trans hscale) hc)
  rw [Article169.BQ14.transpose hs ht hd]
  refine (sub_le_sub hsum herr).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun t h ↦ ?_
  have hcut := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  have hh := mul_le_mul_of_nonneg_left (hf t h) (mul_nonneg (div_nonneg (BL01.mass_nonneg N)
    (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le)
  have ha : T09.X N * Q11.density (small N ordinary) * c * (1/((modulus t).totient:ℝ))
      ≤ Dual69.lowerPrice N t := by
    unfold Dual69.lowerPrice Ideal53.price
    convert hh using 1 <;> ring
  refine le_trans (sub_le_sub ha le_rfl) (le_trans ?_ hcut)
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _


theorem lower001 (hn : threshold ≤ N) (he : Even N) :
    0.001542 * H N - 3 * totalErr N ≤ moment N (right N) (left N) := by
  have hs := (right_sub hn).trans (Article169.Next75A19.sub N)
  have ht := left_sub hn
  have hd := ((Article169.Next75A19.dis N).mono ht (right_sub hn)).symm
  have h := box hn he (c := 0.264) (hs.trans (Article169.BQ14.side_sub N))
    (ht.trans (Article169.BQ14.first N)) hd
    (fun t h ↦ (Article169.R71A12.level_range hn (show t ∈ Article169.R71A12.family N from
      image_mono pack (product_subset_product hs (fun u hu ↦ mem_powersetCard.mpr
        ⟨(mem_powersetCard.mp hu).1.trans ht,(mem_powersetCard.mp hu).2⟩)) h)).2)
    (rm hn) (lm hn) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ordinary])
  unfold left right
  linarith only [h,P13.hpos (above hn)]

theorem lower011 (hn : threshold ≤ N) (he : Even N) :
    0.0001908 * H N - 3 * totalErr N ≤ moment N (left N) (right N) := by
  have hs := left_sub hn
  have ht := right_sub hn
  have hd := (Article169.Next75A19.dis N).mono hs ht
  have h := box hn he (c := 0.060) (hs.trans (Article169.BQ14.first N))
    ((ht.trans (Article169.Next75A19.sub N)).trans (Article169.BQ14.side_sub N)) hd
    (fun t h ↦ (Article169.Next75A19.level_range hn (show t ∈ Article169.Next75A19.marked N from
      image_mono pack (product_subset_product hs (fun u hu ↦ mem_powersetCard.mpr
        ⟨(mem_powersetCard.mp hu).1.trans ht,(mem_powersetCard.mp hu).2⟩)) h)).2.trans (by norm_num))
    (lm hn) (rm hn) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [ordinary])
  unfold left right
  linarith only [h,P13.hpos (above hn)]
end Sieve

#print axioms lower001
#print axioms lower011

open private Article169.R70A15.budget from R70A15
open private Article169.Incidence75.paid_rows Article169.Incidence75.paid_exact
  Article169.Incidence75.margin Article169.Incidence75.price Article169.Incidence75.item
  Article169.Incidence75.core Article169.Incidence75.kept Article169.Incidence75.bound
  Article169.Incidence75.cap Article169.Incidence75.separate from Incidence75
open private Article169.A76N16.point Article169.A76N16.singleton_fee
  Article169.A76N16.pair11 Article169.A76N16.bill Article169.A76N16.kept11 from A76N16
open private Article169.Side75A15.sub Article169.Side75A15.clean Article169.Side75A15.pos from Side75A15
open private Article169.Next75A16.fee from Next75A16
open private Article169.R66A11.spent from R66A11
local notation "core" => Article169.Incidence75.core
local notation "item" => Article169.Incidence75.item
local notation "pairs" => Article169.A76N16.pair11
local notation "payrow" => Article169.A76N16.bill
open private Article169.A76N15.localCount Article169.A76N15.local_eq from A76N15
local notation "lc" => Article169.A76N15.localCount
open private Article169.A76N16.bounds Article169.A76N16.margin Article169.A76N16.js
  Article169.A76N16.choose_cap Article169.A76N16.mass Article169.A76N16.sides
  Article169.A76N16.revenue Article169.A76N16.actual Article169.A76N16.paid
  Article169.A76N16.panel from A76N16
open B76N16 (demand)

open private Article169.A76N16.hit Article169.A76N16.Y Article169.A76N16.limits
  Article169.A76N16.d12 Article169.A76N16.d34 Article169.A76N16.engel
  Article169.A76N16.dense4 from A76N16
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.B76N15.short_poly Article169.B76N15.lc_le from B76N15
open B76N15 (taper)
local notation "sides" => Article169.A76N16.sides
local notation "sumY" => Article169.A76N16.Y

def tariff (k t : ℕ) : ℝ :=
  0.0025 * ((k.choose 2:ℝ) * t) + 0.00047 * ((k:ℝ) * (t.choose 2:ℝ))

def credit (N : ℕ) := ∑ p ∈ Base57.clean N, tariff (start N p).card (hits N p)

/-- One may discard either moment when its error exceeds the lower price. -/
def stripFloor (N : ℕ) :=
  max 0 (0.0025 * max 0 (0.001542 * H N - 3 * totalErr N) +
    0.00047 * max 0 (0.0001908 * H N - 3 * totalErr N) - 4 * (H N / 10^150))

theorem stripFloor_le (hn : threshold ≤ N) (he : Even N) : stripFloor N ≤ credit N := by
  have hl : max 0 (0.001542 * H N - 3 * totalErr N) ≤ moment N (right N) (left N) :=
    max_le (sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (lower001 hn he)
  have hr : max 0 (0.0001908 * H N - 3 * totalErr N) ≤ moment N (left N) (right N) :=
    max_le (sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (lower011 hn he)
  unfold stripFloor
  refine max_le ?_ ?_
  · unfold credit
    exact sum_nonneg fun _ _ ↦ by unfold tariff; positivity
  have h0 : 0.0025 * moment N (right N) (left N) + 0.00047 * moment N (left N) (right N)
      ≤ ∑ p ∈ V20.survivors N, tariff (start N p).card (hits N p) := by
    rw [Article169.BQ14.moment,Article169.BQ14.moment,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p _ ↦ ?_
    have hl := card_le_card (filter_subset_filter (fun q ↦ q ∣ N-p) (left_sub hn))
    unfold tariff hits
    rw [mul_comm (G := ℝ) (↑((right N).filter fun q ↦ q ∣ N-p).card)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hl)) (Nat.cast_nonneg _))
        (by norm_num)) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (Nat.cast_nonneg _)) (by norm_num))
  have h1 : (∑ p ∈ V20.survivors N \ Base57.clean N, tariff (start N p).card (hits N p)) ≤
      ((V20.survivors N \ Base57.clean N).card:ℝ) * 2 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    have hv := (mem_sdiff.mp hp).1
    have hk := Article169.R70A15.budget hv
    have ht := (hits_le hn p).trans (Article169.Incidence75.cap hv 1 (by decide))
    have hz : ((start N p).card:ℝ) * ((hits N p).choose 2:ℝ) ≤ 605 := by
      exact_mod_cast (show (start N p).card * (hits N p).choose 2 ≤ 605 from
        Nat.mul_le_mul (show (start N p).card ≤ 11 by omega) (Nat.choose_le_choose 2 ht))
    unfold tariff
    linarith only [Article169.Incidence75.bound hv ht,hz]
  rw [sum_sdiff_eq_sub (show Base57.clean N ⊆ V20.survivors N from inter_subset_left)] at h1
  unfold credit
  linarith only [h0,h1,hl,hr,BN09.exceptional_card hn]

theorem credit_lower (hn : threshold ≤ N) (he : Even N) :
    0.00000394467 * H N - 0.00891 * totalErr N < credit N := by
  have h := stripFloor_le hn he
  unfold stripFloor at h
  have hl := le_max_right (0:ℝ) (0.001542 * H N - 3 * totalErr N)
  have hr := le_max_right (0:ℝ) (0.0001908 * H N - 3 * totalErr N)
  linarith only [(le_max_right _ _).trans h,hl,hr,P13.hpos (above hn)]

/-- An independent bound for the clean strip 011 term of the tariff. -/
theorem clean011 (hn : threshold ≤ N) (he : Even N) :
    0.0001908 * H N - 3 * totalErr N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, ((start N p).card:ℝ) * ((hits N p).choose 2:ℝ) := by
  have h0 : moment N (left N) (right N) ≤
      ∑ p ∈ V20.survivors N, ((start N p).card:ℝ) * ((hits N p).choose 2:ℝ) := by
    unfold Article169.BQ14.moment
    refine sum_le_sum fun p _ ↦ ?_
    have hl := card_le_card (filter_subset_filter (fun q ↦ q ∣ N-p) (left_sub hn))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (Nat.cast_nonneg _)
  have h1 : (∑ p ∈ V20.survivors N \ Base57.clean N,
      ((start N p).card:ℝ) * ((hits N p).choose 2:ℝ)) ≤
      ((V20.survivors N \ Base57.clean N).card:ℝ) * 605 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp ↦ ?_
    have hv := (mem_sdiff.mp hp).1
    have hk := Article169.R70A15.budget hv
    have ht := (hits_le hn p).trans (Article169.Incidence75.cap hv 1 (by decide))
    exact_mod_cast (show (start N p).card * (hits N p).choose 2 ≤ 605 from
      Nat.mul_le_mul (show (start N p).card ≤ 11 by omega) (Nat.choose_le_choose 2 ht))
  rw [sum_sdiff_eq_sub (show Base57.clean N ⊆ V20.survivors N from inter_subset_left)] at h1
  linarith only [h0,h1,lower011 hn he,BN09.exceptional_card hn]

#print axioms stripFloor_le
#print axioms clean011

private theorem off_margin (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (∑ q ∈ off N p, V04.size N q) + 0.015 * countAt N p 1 + 0.0075 * hits N p ≤
      0.1345 * b N p := by
  let T := (J12a.band N 1).filter fun q ↦ q ∣ N-p
  have hs : T ⊆ off N p := by
    rw [off,Article169.BQ01.other_eq,filter_union]
    exact subset_union_left
  have hh : 0.0075 * hits N p ≤ ∑ q ∈ T, (0.1195 - V04.size N q) := by
    rw [hits,mul_comm,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show ((right N).filter fun q ↦ q ∣ N-p) ⊆ T from filter_subset_filter _ (right_sub hn)) ?_)
    · refine sum_le_sum fun q hq ↦ ?_
      have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
      have hq0 : 0 < (q:ℝ) := by exact_mod_cast (BD05.early_prime N q
        (Article169.BQ14.side_sub N (Article169.Next75A19.sub N (right_sub hn (mem_filter.mp hq).1)))).pos
      have hq1 : (q:ℝ) < (N:ℝ)^(0.112:ℝ) := Nat.lt_ceil.mp
        (Article169.BD11.inside (mem_filter.mp (mem_filter.mp hq).1).1).2.2
      have h := Real.log_lt_log hq0 hq1
      rw [Real.log_rpow (zero_lt_one.trans hN)] at h
      have hq2 : V04.size N q < 0.112 := (div_lt_iff₀ (Real.log_pos hN)).mpr h
      linarith only [hq2]
    · intro q hq _
      have hu : V04.size N q < ((239/2000:ℚ):ℝ) := by
        apply lt_of_not_ge
        intro hh
        have h := (V18.le_level_iff (N := N) (q := q) (j := 2) (by decide) (by decide)).mpr hh
        have hiq := (mem_filter.mp (mem_filter.mp hq).1).2
        omega
      norm_num at hu
      linarith only [hu]
  have h := sum_le_sum_of_subset_of_nonneg (f := fun q ↦ 0.1345 - V04.size N q) hs
    (fun _ hq _ ↦ sub_nonneg.mpr (BQ03.off_size hq).le)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← BQ01.card hp] at h hh
  change _ + 0.015 * (T.card:ℝ) + _ ≤ _
  linarith only [h,hh]


private theorem margin (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    sumY N p + 0.0075 * hits N p ≤ 0.1345 * (sides N p).card - 0.015 * countAt N p 1 +
      0.00825 * countAt N p 3 + 0.01725 * countAt N p 4 := by
  have h3 : (∑ q ∈ Article169.A76N16.hit N p 3, V04.size N q) ≤ (countAt N p 3:ℝ) * 0.14275 := by
    rw [countAt,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq ↦ ?_
    have hv := (mem_filter.mp (mem_filter.mp hq).1).2
    have ha := lt_of_not_ge (fun h ↦ (show Tables.level N q < 4 by omega).not_ge
      ((V18.le_level_iff (N := N) (q := q) (j := 4) (by decide) (by decide)).mpr h))
    change V04.size N q < ((571/4000:ℚ):ℝ) at ha
    norm_num at ha
    linarith only [ha]
  have h4 : (∑ q ∈ Article169.A76N16.hit N p 4, V04.size N q) ≤ (countAt N p 4:ℝ) * 0.15175 := by
    rw [countAt,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq ↦ (Article169.A76N16.limits (mem_union_right _ (mem_union_right _ hq) :
      q ∈ sides N p)).2.le
  rw [Article169.A76N16.js hp,Article169.A76N16.Y,Article169.A76N16.sides,sum_union (Article169.A76N16.d12 N p),sum_union (Article169.A76N16.d34 N p)]
  push_cast
  linarith only [h3,h4,off_margin hn hp]


private theorem tariff_nonneg (k t : ℕ) : 0 ≤ tariff k t := by unfold tariff; positivity

private theorem tariff_bound {k t : ℕ} (hk : k ≤ 11) (ht : t ≤ 11) :
    0.283 * tariff k t ≤ (k:ℝ) * (0.0075 * t) := by
  have h1 := mul_le_mul_of_nonneg_right (Article169.A76N16.choose_cap hk) (Nat.cast_nonneg (α:=ℝ) t)
  have h2 := mul_le_mul_of_nonneg_left (Article169.A76N16.choose_cap ht) (Nat.cast_nonneg (α:=ℝ) k)
  unfold tariff
  linarith only [h1,h2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) t)]

open private Article169.B76N16.bounds Article169.B76N16.js Article169.B76N16.mass
  Article169.B76N16.sides Article169.B76N16.revenue Article169.B76N16.actual
  Article169.B76N16.paid Article169.B76N16.panel Article169.B76N16.Y
  Article169.B76N16.limits Article169.B76N16.engel Article169.B76N16.dense4
  Article169.B76N16.d5 Article169.B76N16.point from B76N16
local notation "sides5" => Article169.B76N16.sides
local notation "sumY5" => Article169.B76N16.Y

private theorem margin5 (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    sumY5 N p + 0.0075 * hits N p ≤ 0.1345 * (sides5 N p).card - 0.015 * countAt N p 1 +
      0.00825 * countAt N p 3 + 0.01725 * countAt N p 4 + 0.03225 * countAt N p 5 := by
  have h5 : (∑ q ∈ Article169.A76N16.hit N p 5, V04.size N q) ≤ (countAt N p 5:ℝ) * 0.16675 := by
    rw [countAt,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq ↦ (Article169.B76N16.limits (mem_union_right _ hq : q ∈ sides5 N p)).2.le
  have h := margin hn hp
  unfold Article169.A76N16.Y at h
  rw [Article169.B76N16.Y,Article169.B76N16.sides,sum_union (Article169.B76N16.d5 N p),
    card_union_of_disjoint (Article169.B76N16.d5 N p),Nat.cast_add]
  change _ ≤ _ * (_ + (countAt N p 5:ℝ)) - _ + _ + _ + _
  linarith only [h,h5]

private theorem short5 {k j v w u z : ℕ} (hk : 2 ≤ k) (hu : k ≤ 4)
    (hb : 100*k+120*j ≤ 1148) (hc : v+w+u+z ≤ j) :
    0.283 * (demand k j v w u z + 0.04122 * taper k * ((k:ℝ) * (v.choose 2 : ℝ))) ≤
      (k:ℝ) * (589/1500*j - (0.1345*j - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z)) := by
  have hv : (v:ℝ) + w + u + z ≤ j := by exact_mod_cast hc
  have h0 := Nat.cast_nonneg (α := ℝ) v
  have h3 := Nat.cast_nonneg (α := ℝ) w
  have h4 := Nat.cast_nonneg (α := ℝ) u
  have h5 := Nat.cast_nonneg (α := ℝ) z
  have ht := Article169.A76N16.choose_cap (show v ≤ 11 by omega)
  interval_cases k <;> norm_num [demand,taper,Nat.choose] <;>
    linarith only [hv,h0,h3,h4,h5,ht]

private theorem tight {t v w u z : ℕ} {y : ℝ} (hc : v+w+u+z ≤ 4) (ht : t ≤ v)
    (hy : y + 0.0075*t ≤ 0.1345*4 - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z)
    (hl : 0.42 ≤ y) :
    0 ≤ demand 5 4 v w u z + tariff 5 t ∧
    (demand 5 4 v w u z + tariff 5 t) * (1.89-y) ≤ 25*(589/1500*4-y) := by
  obtain ⟨h0,h1⟩ := Article169.B76N16.dense4 hc hy
  have hd : demand 5 4 v w u z ≤ 19.36 := by
    have hv : (v:ℝ) ≤ 4 := by exact_mod_cast (show v ≤ 4 by omega)
    norm_num [demand,Nat.choose]
    linarith only [hv,Article169.A76N16.choose_cap (show v ≤ 11 by omega),
      Nat.cast_nonneg (α:=ℝ) w,Nat.cast_nonneg (α:=ℝ) u,Nat.cast_nonneg (α:=ℝ) z]
  have ht4 : t ≤ 4 := by omega
  have htar : tariff 5 t ≤ 0.028525 * t := by
    interval_cases t <;> norm_num [tariff,Nat.choose]
  refine ⟨add_nonneg h0 (tariff_nonneg _ _),?_⟩
  linarith only [h1,htar,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_right hl (tariff_nonneg 5 t),Nat.cast_nonneg (α:=ℝ) t]

private theorem ordinary_row {k j t v w u z : ℕ} {y : ℝ}
    (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148) (hc : v+w+u+z ≤ j)
    (he : ¬ (k = 5 ∧ 4 ≤ j)) (ht : t ≤ v)
    (hy : y + 0.0075*t ≤ 0.1345*j - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z) :
    0.283 * (demand k j v w u z + 0.04122 * taper k * ((k:ℝ) * (v.choose 2:ℝ)) + tariff k t) ≤
      (k:ℝ) * (589/1500*j - y) := by
  have h0 : 0.283 * (demand k j v w u z + 0.04122 * taper k * ((k:ℝ) * (v.choose 2:ℝ))) ≤
      (k:ℝ) * (589/1500*j - (0.1345*j - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z)) := by
    by_cases hu : k ≤ 4
    · exact short5 hk hu hb hc
    · have hh : (5:ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
      rw [taper,max_eq_left (by linarith only [hh]),mul_zero,zero_mul,add_zero]
      exact B76N16.finite hk hb hc he
  linarith only [h0,tariff_bound (show k ≤ 11 by omega) (show t ≤ 11 by omega),
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) k)]
#print axioms credit_lower
#print axioms tight


private theorem cover (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : 2 ≤ (start N p).card) :
    demand (start N p).card (sides5 N p).card (countAt N p 1) (countAt N p 3) (countAt N p 4) (countAt N p 5) +
      0.04122 * taper (start N p).card * pairs N p + tariff (start N p).card (hits N p) ≤
      Article169.B76N16.revenue N p := by
  obtain ⟨hb,hy,hm⟩ := Article169.B76N16.bounds hn hp
  have hv := Next75A15.one_le_side hp
  have hc : countAt N p 1 + countAt N p 3 + countAt N p 4 + countAt N p 5 ≤ (sides5 N p).card := by
    rw [Article169.B76N16.js hp]; omega
  have hf := margin5 hn hp
  have ht := hits_le hn p
  by_cases he : (start N p).card = 5 ∧ 4 ≤ (sides5 N p).card
  · obtain ⟨h5,hj⟩ := he
    rw [h5,show taper 5 = 0 by norm_num [taper],mul_zero,zero_mul,add_zero]
    have hw : 0 < Article169.B76N16.mass N p := lt_of_lt_of_le (by
      have hx : (4:ℝ) ≤ (sides5 N p).card := by exact_mod_cast hj
      linarith only [hx]) hm
    rcases (show (sides5 N p).card = 4 ∨ (sides5 N p).card = 5 by omega) with h4|hj5
    · rw [h4] at hc hf ⊢
      push_cast at hf
      have hy0 : 0.42 ≤ sumY5 N p := by
        have h := sum_le_sum (s := sides5 N p) fun q hq ↦ (Article169.B76N16.limits hq).1
        rw [sum_const,nsmul_eq_mul,h4] at h
        exact le_trans (by norm_num) h
      obtain ⟨h0,h1⟩ := tight hc ht hf hy0
      refine Article169.B76N16.engel hn hp h5 h0 hw ?_
      rw [Article169.B76N16.mass,h4]
      push_cast
      exact h1
    · rw [hj5] at hc ⊢
      have hu := Article169.A76N16.choose_cap (show countAt N p 1 ≤ 11 by omega)
      have hx : (countAt N p 1:ℝ) ≤ 5 := by exact_mod_cast (show countAt N p 1 ≤ 5 by omega)
      have hh : tariff 5 (hits N p) ≤ 0.15 := by
        have h : hits N p ≤ 5 := by omega
        generalize hits N p = n at h ⊢
        interval_cases n <;> norm_num [tariff,Nat.choose]
      refine le_trans (b := (25.9:ℝ)) ?_ (Article169.B76N16.engel hn hp h5 (by norm_num) hw ?_)
      · norm_num [demand,Nat.choose]
        linarith only [hu,hx,hh,Nat.cast_nonneg (α := ℝ) (countAt N p 3),
          Nat.cast_nonneg (α := ℝ) (countAt N p 4),Nat.cast_nonneg (α := ℝ) (countAt N p 5)]
      · rw [Article169.B76N16.mass,hj5]
        push_cast
        linarith only [hy]
  · have hm0 : 0 ≤ Article169.B76N16.mass N p := le_trans (by positivity) hm
    have h := sum_le_sum (s := start N p) fun r hr ↦
      div_le_div_of_nonneg_left hm0
        (show 0 < 0.178 + V04.size N r by
          have hh := (BM19.start_size hr).1
          unfold ordinary at hh
          linarith only [hh])
        (show 0.178 + V04.size N r ≤ 0.283 by linarith only [(BM19.start_size hr).2])
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at h
    refine le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.283)).mpr ?_) h
    rw [mul_comm _ (0.283:ℝ)]
    exact ordinary_row hk hb hc he ht hf

open private Article169.B76N15.multi Article169.B76N15.small_fee from B76N15
open B76N15 (addend bonus)
open A76N15 (smallCount low low_sub)
def newRow (N p : ℕ) := addend N p + tariff (start N p).card (hits N p)


private theorem multi (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    (9773/16224) * core N p + (149150587/23862800000) * item N p 1 + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pairs N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) +
      newRow N p ≤ Recovery67.extra N p + payrow N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  unfold newRow
  by_cases hk : 2 ≤ (start N p).card
  · have hr := cover hn hv hk
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    have hz := mul_le_mul_of_nonneg_left (Article169.B76N15.lc_le hn p)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.04122) (le_max_left (0:ℝ)
        (1 - (((start N p).card:ℝ)-1)/4)))
    change addend N p ≤ 0.04122 * taper (start N p).card * pairs N p at hz
    rw [Article169.B76N16.js hv,demand,Article169.B76N16.revenue] at hr
    push_cast at hr
    simp only [← Article169.B76N16.actual,sum_add_distrib] at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦
      sub_le_sub_left (Article169.B76N16.paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    rw [Recovery67.extra,R66A11.slack]
    unfold Article169.Incidence75.core Article169.Incidence75.item
      Article169.A76N16.pair11 Article169.A76N16.bill Article169.Incidence75.price
    linarith only [hr,hi,h,Article169.B76N16.panel hv,hz]
  · have hn1 : (start N p).card ≠ 1 := fun h ↦ hs (mem_filter.mpr ⟨hc,h⟩)
    have h0 : (start N p).card = 0 := by omega
    rw [show tariff (start N p).card (hits N p) = 0 by rw [h0]; norm_num [tariff,Nat.choose],add_zero]
    rw [addend,show lc N p = 0 by
      have h := card_le_card (filter_subset_filter (fun q ↦ q ∣ N-p) (low_sub hn))
      have ht : smallCount N p ≤ (start N p).card := h
      rw [Article169.A76N15.local_eq hn,show smallCount N p = 0 by omega,zero_mul],
      Nat.cast_zero,mul_zero,add_zero]
    exact Article169.B76N16.point hn hp

private theorem small_price (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hr : r ∈ start N p) (hx : r ∈ low N) :
    (160/266.5) * (b N p:ℝ) + (15/266.5) * countAt N p 1 + 0.0264 * hits N p ≤
      ∑ q ∈ off N p, Article169.Next75A16.fee N r q := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hr0 : (0:ℝ) < r := by exact_mod_cast
    (BD05.early_prime N r (Article169.BQ14.first N (mem_filter.mp hr).1)).pos
  have hr1 : (r:ℝ) < (N:ℝ)^(0.0885:ℝ) := Nat.lt_ceil.mp
    (Article169.BD11.inside (mem_filter.mp hx).1).2.2
  have hr2 : V04.size N r ≤ 0.0885 := by
    rw [V04.size,div_le_iff₀ (Real.log_pos hN)]
    have h := Real.log_lt_log hr0 hr1
    rw [Real.log_rpow (zero_lt_one.trans hN)] at h
    exact h.le
  have hh := (BM19.start_size hr).1
  unfold ordinary at hh
  have hd : 0 < 0.178 + V04.size N r := by linarith only [hh]
  have hm := sum_le_sum (s := off N p) fun q _ ↦
    (le_max_right (0:ℝ) (Base57.y - V04.size N q))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← BQ01.card hp,Base57.y] at hm
  rw [show (∑ q ∈ off N p, Article169.Next75A16.fee N r q) =
      (∑ q ∈ off N p, Base57.pay N q) / (0.178 + V04.size N r) by rw [sum_div]; rfl]
  refine le_trans ?_ (div_le_div_of_nonneg_left (sum_nonneg fun q _ ↦ BG01.pay_nonneg N q)
    hd (show 0.178 + V04.size N r ≤ 0.2665 by linarith only [hr2]))
  change (b N p:ℝ)*0.2945 - _ ≤ ∑ q ∈ off N p, Base57.pay N q at hm
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.2665)]
  linarith only [hm,off_margin hn hp,Nat.cast_nonneg (α := ℝ) (hits N p)]

private theorem base_price (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hr : r ∈ start N p) :
    (160/283) * (b N p:ℝ) + (15/283) * countAt N p 1 + 0.0264 * hits N p ≤
      ∑ q ∈ off N p, Article169.Next75A16.fee N r q := by
  have hr2 := (BM19.start_size hr).2
  have hh := (BM19.start_size hr).1
  unfold ordinary at hh
  have hd : 0 < 0.178 + V04.size N r := by linarith only [hh]
  have hm := sum_le_sum (s := off N p) fun q _ ↦
    (le_max_right (0:ℝ) (Base57.y - V04.size N q))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← BQ01.card hp,Base57.y] at hm
  rw [show (∑ q ∈ off N p, Article169.Next75A16.fee N r q) =
      (∑ q ∈ off N p, Base57.pay N q) / (0.178 + V04.size N r) by rw [sum_div]; rfl]
  refine le_trans ?_ (div_le_div_of_nonneg_left (sum_nonneg fun q _ ↦ BG01.pay_nonneg N q)
    hd (show 0.178 + V04.size N r ≤ 0.283 by linarith only [hr2]))
  change (b N p:ℝ)*0.2945 - _ ≤ ∑ q ∈ off N p, Base57.pay N q at hm
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.283)]
  linarith only [hm,off_margin hn hp,Nat.cast_nonneg (α := ℝ) (hits N p)]

/-- Hits on actual single-anchor collisions still carry a separate residue. -/
def residue (N : ℕ) := ∑ p ∈ collisions N, (hits N p:ℝ)
theorem residue_nonneg (N : ℕ) : 0 ≤ residue N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private theorem singleton (hn : threshold ≤ N) (hp : p ∈ collisions N) :
    0.13074 + 0.106 * ((countAt N p 1).choose 2:ℝ) + newRow N p +
      0.024 * hits N p ≤ Recovery67.extra N p := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  have hv := (mem_inter.mp (mem_filter.mp ha).1).1
  have hk := (mem_filter.mp ha).2
  have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (start N p).card by omega)
  have eq : start N p = {r} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hr)
    (by rw [hk,card_singleton])).symm
  have hu := Article169.Incidence75.paid_exact hr
  rw [hk] at hu
  have htar : tariff 1 (hits N p) + 0.024 * hits N p ≤ 0.0264 * hits N p := by
    have hh := (hits_le hn p).trans (Article169.Incidence75.cap hv 1 (by decide))
    norm_num [tariff,Nat.choose]
    linarith only [Article169.A76N16.choose_cap hh,Nat.cast_nonneg (α := ℝ) (hits N p)]
  rw [Recovery67.extra,R66A11.slack,R66A11.net,hk,eq,sum_singleton,newRow,hk]
  norm_num [Nat.choose] at hu ⊢
  by_cases hx : smallCount N p = 0
  · rw [addend,Article169.A76N15.local_eq hn,hx,zero_mul,Nat.cast_zero,mul_zero]
    have ht := Article169.A76N16.singleton_fee hb (Next75A15.one_le_side hv) (BQ04.side_cap hv hk)
    linarith only [hu,hi,ht,htar,base_price hn hv hr,Nat.cast_nonneg (α := ℝ) (countAt N p 3),
      Nat.cast_nonneg (α := ℝ) (countAt N p 4)]
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((low N).filter fun r ↦ r ∣ N-p).card
    from Nat.pos_of_ne_zero hx)
  obtain ⟨hqx,hqd⟩ := mem_filter.mp hq
  have hq' : q ∈ start N p := mem_filter.mpr ⟨low_sub hn hqx,hqd⟩
  rw [eq,mem_singleton] at hq'
  subst q
  have ht := Article169.B76N15.small_fee hb (Next75A15.one_le_side hv) (BQ04.side_cap hv hk)
  have hb' := Article169.B76N15.lc_le hn p
  rw [Article169.A76N16.pair11,hk,Nat.cast_one,one_mul] at hb'
  rw [addend,hk,show taper 1 = 1 by norm_num [taper]]
  linarith only [hu,hi,ht,htar,small_price hn hv hr hqx,hb',Nat.cast_nonneg (α := ℝ) (countAt N p 3),
    Nat.cast_nonneg (α := ℝ) (countAt N p 4)]

theorem single_refund (hn : threshold ≤ N) :
    outside N + (0.13074 * ((collisions N).card:ℝ) + 0.106 * Next75A15.singlePairs N + ∑ p ∈ single N, newRow N p) + 0.024 * residue N
      ≤ Finish67.spill N := by
  have hs : collisions N ⊆ single N \ R66A13.both N := by
    intro p hp
    obtain ⟨h,hb⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨h,fun ha ↦ (not_le.mpr hb)
      (positive_at_most_one hn (Article169.Side75A15.pos ha))⟩
  have he : Next75A15.singlePairs N =
      ∑ p ∈ collisions N, ((countAt N p 1).choose 2:ℝ) := by
    rw [Next75A15.singlePairs,collisions,sum_filter]
    refine sum_congr rfl fun p hp ↦ ?_
    split
    · rfl
    · rename_i hb
      have hv := Next75A15.one_le_side (mem_inter.mp (mem_filter.mp hp).1).1
      rw [Nat.choose_eq_zero_of_lt (by omega : countAt N p 1 < 2),Nat.cast_zero]
  have hz : (∑ p ∈ single N, newRow N p) = ∑ p ∈ collisions N, newRow N p := by
    rw [collisions,sum_filter]
    refine sum_congr rfl fun p hp ↦ ?_
    split
    · rfl
    · next h =>
      have hvs := (mem_inter.mp (mem_filter.mp hp).1).1
      have hv := A76N15.side_le hn hvs
      have hq := (hits_le hn p).trans (Next75A15.one_le_side hvs)
      rw [newRow,addend,Article169.A76N15.local_eq hn,
        Nat.choose_eq_zero_of_lt (by omega : A76N15.sideCount N p < 2),mul_zero,Nat.cast_zero,mul_zero,
        tariff,(mem_filter.mp hp).2,Nat.choose_eq_zero_of_lt (by omega : hits N p < 2)]
      norm_num [Nat.choose]
  have hc : 0.13074 * ((collisions N).card:ℝ) + 0.106 * Next75A15.singlePairs N +
      (∑ p ∈ single N, newRow N p) + 0.024 * residue N ≤ ∑ p ∈ collisions N, Recovery67.extra N p := by
    rw [he,hz,mul_comm (0.13074:ℝ),← nsmul_eq_mul,← sum_const,mul_sum,
      ← sum_add_distrib,← sum_add_distrib,residue,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ hp ↦ singleton hn hp
  have ha := Article169.Side75A15.sub N
  have hb := Article169.Side75A15.clean N
  have hx : Finish67.spill N = outside N +
      ∑ p ∈ single N \ R66A13.both N, Recovery67.extra N p := by
    rw [Finish67.spill,R70A15.outside,← R66A13.both,
      sum_sdiff_eq_sub (ha.trans hb),sum_sdiff_eq_sub hb,sum_sdiff_eq_sub ha]
    ring
  rw [hx,add_assoc (outside N)]
  exact add_le_add le_rfl (hc.trans (sum_le_sum_of_subset_of_nonneg hs
    fun _ hp _ ↦ Recovery67.nonnegative hn (hb (mem_sdiff.mp hp).1)))

theorem aggregate (hn : threshold ≤ N) :
    (9773/16224) * (missed N - 1210 * (H N / 10^150)) +
      (149150587/23862800000) * (Fine66.tri N 1 0 - 1210 * (H N / 10^150)) +
      (2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + bonus N + credit N + 0.024 * residue N ≤
      Finish67.spill N + Panel74.unused N := by
  have hw : missed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, core N p := by
    refine Article169.Incidence75.kept hn (core N) (fun p hp ↦ Article169.Incidence75.bound hp ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      omega
    · simp [Article169.Incidence75.core,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h1 := hi 1 (by decide)
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  have h01 : (∑ p ∈ V20.survivors N, item N p 1) = Fine66.tri N 1 0 :=
    sum_congr rfl (fun p _ ↦ mul_comm _ _)
  rw [h01] at h1
  change Side75A13.missed003 N - _ ≤ _ at h3
  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have ht := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at ht
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hp).1).1,fun hb ↦ ?_⟩
    have hv : p ∈ BQ19.positive N :=
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
    exact (mem_sdiff.mp hp).2 (mem_filter.mp hv).1
  have hp := Article169.Incidence75.separate N hs
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    multi hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold Article169.A76N16.bill at hv
  rw [sum_sdiff_eq_sub (Article169.Side75A15.clean N) (f := newRow N)] at hv
  have heq : (∑ p ∈ Base57.clean N, newRow N p) = bonus N + credit N := by
    unfold newRow bonus credit
    rw [sum_add_distrib]
  rw [heq] at hv
  have hs' := single_refund hn
  unfold outside at hs'
  linarith only [hw,h1,h3,h04,h05,ht,h4,hp,hv,Article169.A76N16.kept11 hn,hs']


#print axioms aggregate

/-- Strengthening of Fusion76.before, retaining its full five-band credit.
The three added terms can be left unevaluated for finite-error applications. -/
theorem before (hn : threshold ≤ N) (he : Even N) :
    0.60626393903502910 * H N + 0.6137592207705744 * (H N / Real.log N) +
      3 * Base58.triples N - (3592432402273/119878800000) * totalErr N -
      Short76.cost N + bonus N + credit N + 0.024 * residue N <
        ((Band59.short N).card:ℝ) := by
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ha,aggregate hn,B76N16.mixed12 hn he,B76N16.mixed1 hn he,
    B76N16.mixed3 hn he,B76N13.joint45 hn he,Next75A19.mixed_lower_log hn he,
    QuarticEnvelope74.bound hn he,Rank75.priced hn he,P13.hpos (above hn),hq]

theorem extra_nonneg (N : ℕ) : 0 ≤ bonus N + credit N + 0.024 * residue N := by
  have hb : 0 ≤ bonus N := by
    refine sum_nonneg fun p _ ↦ ?_
    unfold addend taper
    exact mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (Nat.cast_nonneg _)
  have hc : 0 ≤ credit N := sum_nonneg fun _ _ ↦ tariff_nonneg _ _
  linarith only [hb,hc,residue_nonneg N]

/-- No additional error coefficient outside the positive parts. -/
theorem protected_before (hn : threshold ≤ N) (he : Even N) :
    0.60626393903502910 * H N + 0.6137592207705744 * (H N / Real.log N) +
      3 * Base58.triples N - (3592432402273/119878800000) * totalErr N -
      Short76.cost N + bonus N + stripFloor N + 0.024 * residue N <
        ((Band59.short N).card:ℝ) := by
  linarith only [before hn he,stripFloor_le hn he]

#print axioms protected_before

theorem explicit_before (hn : threshold ≤ N) (he : Even N) :
    0.60626808064502910 * H N + 0.6137592207705744 * (H N / Real.log N) +
      3 * Base58.triples N - (3592432402273/119878800000 + 0.212949) * totalErr N -
      Short76.cost N + 0.024 * residue N < ((Band59.short N).card:ℝ) := by
  linarith only [before hn he,credit_lower hn he,B76N15.bonus_lower hn he]

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.62876765238119910 * H N + 0.6362587925065194 * (H N / Real.log N) -
      (3592432402273/119878800000 + 9.212949) * totalErr N -
      Short76.cost N + 0.024 * residue N < ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [explicit_before hn he,R71A13.triples_with_log_finer hn he,hq]

theorem joined (hn : threshold ≤ N) (he : Even N) :
    3.36430210293411834 * H N + 3.32 * (H N / Real.log N) -
      50.281949 * totalErr N - Short76.cost N + 0.024 * residue N <
        Clip76.mass N + ((Band59.short N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hp,ht,div_nonneg hp.le (Real.log_natCast_nonneg N),
    Fusion76.weighted hn he,explicit_before hn he,R71A13.triples_with_log_finer hn he]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.1311708382150163 * H N + 3.32 * (H N / Real.log N) -
      69.702949 * totalErr N - Short76.combined N + 0.024 * residue N < (D b170 N:ℝ) := by
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Short76.combined
  linarith only [joined hn he,Clip76.combine hn,A76N18.short_lower hn he,ht,P13.hpos (above hn)]

open Filter
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    5.1311708382150162 * H N - Short76.combined N + 0.024 * residue N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have hp := P13.hpos (above hn)
  linarith only [combined hn he,Band55.small_error hn hb,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms before
#print axioms extra_nonneg
#print axioms explicit_before
#print axioms short
#print axioms combined
#print axioms eventual
end Article169.A77N15
