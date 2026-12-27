import Pair77
import A77N20
import Route60.Q05

/-! Every pair of non-anchor side factors pays its exact two gaps.
The comparison is with the upper main term before the error is added.
A common discrepancy controls the unordered family. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.A78N20
open Finset Sift Base57 Base60 Charge55 Tables BQ16
open private Article169.Next75A18.limits from Next75A18
open private Article169.BQ01.other_eq Article169.BQ01.dividing_pairs from Route60.Q01
open private Article169.BQ05.split_sum Article169.BQ05.mass_lower
  Article169.BQ05.log_lower Article169.BQ05.erased Article169.BQ05.kernel
  Article169.BQ05.collect Article169.BQ05.row Article169.BQ05.intercept
  Article169.BQ05.slope Article169.BQ05.base_nonneg Article169.BQ05.ordered
  Article169.BQ05.price_sum Article169.BQ05.price_bounds Article169.BQ05.subset
  Article169.BQ05.prime from Route60.Q05

variable {N p q i : ℕ} {t : Finset ℕ}
local notation "base" => BE11.base
local notation "axis" => Article169.BQ05.row
local notation "sup" => Article169.BQ05.subset

def gap (N q : ℕ) := (if level N q = 1 then 0.1195 else 0.1345) - V04.size N q
def discount (N : ℕ) (t : Finset ℕ) := ∑ q ∈ t, gap N q
def tariff (N : ℕ) (t : Finset ℕ) := 0.178 - discount N t
def pairs (N : ℕ) := (other N).powersetCard 2
def main (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N)

private theorem ranges (hn : threshold ≤ N) (hp : p ∈ other N) :
    0 ≤ gap N p ∧ gap N p ≤ 0.015 ∧
    (if level N p = 1 then 1.05639 else 1.18827) ≤ axis N 0.499899 p ∧
    axis N 0.499899 p ≤ 2 := by
  rw [Article169.BQ01.other_eq] at hp
  unfold gap Article169.BQ05.row Article169.BQ05.intercept Article169.BQ05.slope
  rcases mem_union.mp hp with h|h
  · have hx := Article169.Next75A18.limits hn (by decide : 1 < 16) h
    norm_num [Range52.edge,edges,List.getD] at hx
    rw [(mem_filter.mp h).2]
    norm_num
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hx.1,hx.2]
  · have hx := Article169.Next75A18.limits hn (by decide : 2 < 16) h
    norm_num [Range52.edge,edges,List.getD] at hx
    rw [(mem_filter.mp h).2]
    norm_num
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hx.1,hx.2]

private theorem tariff_bounds (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    0.148 ≤ tariff N t ∧ tariff N t ≤ 0.178 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨r,s,hrs,rfl⟩ := card_eq_two.mp hc
  have hr := ranges hn (hs (mem_insert_self _ _))
  have hs' := ranges hn (hs (mem_insert_of_mem (mem_singleton_self _)))
  rw [tariff,discount,sum_pair hrs]
  constructor <;> linarith only [hr.1,hr.2.1,hs'.1,hs'.2.1]

private theorem pos (hp : p ∈ other N) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (Article169.BQ05.prime hp).one_le))

private theorem gap1 (hn : threshold ≤ N) :
    0.000958044389 ≤ ∑ p ∈ J12a.band N 1, gap N p * Z13.a p := by
  have h := BE15.moment hn (by decide : 1 < 16)
  norm_num [Range52.edge,edges,List.getD] at h
  have he : (∑ p ∈ J12a.band N 1, gap N p * Z13.a p) =
      ∑ p ∈ J12a.band N 1, (0.1195 * (1 / ((p:ℝ)-1)) - V04.size N p / ((p:ℝ)-1)) := by
    refine sum_congr rfl fun p hp => ?_
    rw [gap,(mem_filter.mp hp).2,ite_eq_left rfl,Z13.a,sub_mul,mul_one_div (V04.size _ _)]
  rw [he,sum_sub_distrib,← mul_sum]
  unfold V04.size
  linarith only [BD11.band1 hn,h]

private theorem gap2 (hn : threshold ≤ N) :
    0.000904332596 ≤ ∑ p ∈ J12a.band N 2, gap N p * Z13.a p := by
  have h := BE15.moment hn (by decide : 2 < 16)
  norm_num [Range52.edge,edges,List.getD] at h
  have he : (∑ p ∈ J12a.band N 2, gap N p * Z13.a p) =
      ∑ p ∈ J12a.band N 2, (0.1345 * (1 / ((p:ℝ)-1)) - V04.size N p / ((p:ℝ)-1)) := by
    refine sum_congr rfl fun p hp => ?_
    rw [gap,(mem_filter.mp hp).2,ite_eq_right (by decide : (2:ℕ) ≠ 1),Z13.a,sub_mul,mul_one_div (V04.size _ _)]
  rw [he,sum_sub_distrib,← mul_sum]
  unfold V04.size
  linarith only [BD11.band2 hn,h]

private theorem erased_axis (hn : threshold ≤ N) (hp : p ∈ other N) :
    0.29341629 ≤ ∑ q ∈ (other N).erase p, axis N 0.499899 q * Z13.a q := by
  have hL := K15.huge hn
  have hb := (I17.late_range hn (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1).1
  unfold V04.size ordinary at hb
  rw [le_div_iff₀ (by linarith only [hL] : 0 < Real.log N)] at hb
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (Article169.BQ05.prime hp).pos)
  have ha : Z13.a p ≤ 1/10^9 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hlog,hb,hL])
  have hi := mul_le_mul (ranges hn hp).2.2.2 ha (pos hp) (by norm_num)
  rw [sum_erase_eq_sub hp]
  unfold Article169.BQ05.row Article169.BQ05.intercept Article169.BQ05.slope at hi ⊢
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  linarith only [Article169.BQ05.mass_lower hn,Article169.BQ05.log_lower hn,hi]

private def lower (N p : ℕ) :=
  (if level N p = 1 then (1.05639:ℝ) else 1.18827) * 0.247603845 + 0.29341629

private def oriented (N p q : ℕ) :=
  (gap N p * Z13.a p) *
    (axis N 0.499899 p * Z13.a q + axis N 0.499899 q * Z13.a q)

private theorem axis_sum (hn : threshold ≤ N) (hp : p ∈ other N) :
    gap N p * Z13.a p * lower N p ≤ ∑ q ∈ (other N).erase p, oriented N p q := by
  unfold lower oriented
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (erased_axis hn hp))
    (mul_nonneg (ranges hn hp).1 (pos hp))
  have h := (ranges hn hp).2.2.1
  have h0 : 0 ≤ (if level N p = 1 then (1.05639:ℝ) else 1.18827) := by split <;> norm_num
  exact mul_le_mul h (Article169.BQ05.erased hn hp) (by norm_num) (h0.trans h)

private theorem sum_lower (hn : threshold ≤ N) :
    2 * 0.00053155836833 ≤ ∑ p ∈ other N, ∑ q ∈ (other N).erase p, oriented N p q := by
  refine le_trans ?_ (sum_le_sum fun p hp => axis_sum hn hp)
  rw [Article169.BQ05.split_sum]
  have eq (i : ℕ) :
      (∑ p ∈ J12a.band N i, gap N p * Z13.a p * lower N p) =
      (∑ p ∈ J12a.band N i, gap N p * Z13.a p) *
        ((if i = 1 then (1.05639:ℝ) else 1.18827) * 0.247603845 + 0.29341629) := by
    rw [sum_mul]
    exact sum_congr rfl fun p hp => by rw [lower,(mem_filter.mp hp).2]
  rw [eq 1,eq 2,ite_eq_left rfl,ite_eq_right (by decide : (2:ℕ) ≠ 1)]
  linarith only [gap1 hn,gap2 hn]

private theorem main_lower (hn : threshold ≤ N) (he : Even N) :
    0.00053155836833 * base N ≤ ∑ t ∈ pairs N, discount N t * main N t := by
  have hb := Article169.BQ05.base_nonneg N he
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← mul_assoc,mul_comm _ (base N)]
  refine (mul_le_mul_of_nonneg_left (sum_lower hn) hb).trans ?_
  simp only [mul_sum,pairs]
  refine Article169.BQ05.collect _ _ _ fun p hp q hq hne => ?_
  have ht : ({p,q} : Finset ℕ) ∈ (other N).powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq),
      card_eq_two.mpr ⟨_,_,hne,rfl⟩⟩
  have hv : 1 / ((modulus {p,q}).totient : ℝ) = Z13.a p * Z13.a q := by
    have hpr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime :=
      fun _ h => Article169.BQ05.prime ((mem_powersetCard.mp ht).1 h)
    rw [← Z13.rho_eq hpr,Y05.rho,prod_pair hne]
  have h := Article169.BQ05.kernel hn hp hq hne (BE07.support hn (sup N ht))
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (mul_nonneg (pos hp) (pos hq))) hb
  have hi := mul_le_mul_of_nonneg_left hm (add_nonneg (ranges hn hp).1 (ranges hn hq).1)
  rw [discount,sum_pair hne,main,Ideal53.price,div_eq_mul_one_div (T09.X N),hv]
  unfold oriented BE11.base at *
  linarith only [hi]

private theorem main_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ pairs N, tariff N t * main N t) ≤ 0.076949377864 * H N := by
  have hu := (Article169.BQ05.ordered hn he).trans
    (mul_le_mul_of_nonneg_left (Article169.BQ05.price_sum hn)
      (Article169.BQ05.base_nonneg N he))
  change 2 * (∑ t ∈ pairs N, main N t) ≤ _ at hu
  have hc := mul_le_mul_of_nonneg_left Article169.BQ05.price_bounds.2
    (Article169.BQ05.base_nonneg N he)
  have hb : base N ≤ 12.902353 * H N := Integrated56.product hn he
  simp only [tariff,sub_mul,sum_sub_distrib,← mul_sum]
  linarith only [main_lower hn he,hu,hc,hb,P13.hpos (above hn)]

#print axioms main_upper

def bill (N p : ℕ) := ∑ t ∈ (off N p).powersetCard 2, tariff N t
def spent (N : ℕ) := ∑ p ∈ V20.survivors N, bill N p

theorem transpose (N : ℕ) :
    spent N = ∑ t ∈ pairs N, tariff N t * V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  unfold spent bill pairs
  simp only [← Prime55.count_eq,S14.count,← sum_boole,mul_sum]
  rw [sum_comm (s := (other N).powersetCard 2)]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,Article169.BQ01.dividing_pairs]

theorem paid (hn : threshold ≤ N) (he : Even N) :
    spent N ≤ 0.076949377864 * H N + 0.178000178 * totalErr N := by
  let err (t : Finset ℕ) := |Kernel53.test true N (modulus t) ordinary
    (BE07.radius N t) (Kernel53.realAP N) - main N t|
  have herr : (∑ t ∈ pairs N, err t) ≤ (1 + 0.000001) * totalErr N := by
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn
      (fun _ ht => BD08.fits_some hn (sup N ht)) (fun _ ht => BE07.support hn (sup N ht))
      true (by norm_num) ?_
    intro t _
    refine (BL04.beta_small hn he le_rfl _).trans ?_
    have hpow : (10:ℝ)^7 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)
  rw [transpose]
  refine le_trans ?_ (add_le_add (main_upper hn he)
    ((mul_le_mul_of_nonneg_left herr (by norm_num : (0:ℝ) ≤ 0.178)).trans_eq (by ring)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have hc : V04.restricted N ordinary (fun _ => 1) (modulus t) ≤ main N t + err t := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (BE07.radius N t)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  obtain ⟨hl,hu⟩ := tariff_bounds hn ht
  refine (mul_le_mul_of_nonneg_left hc (by linarith only [hl] : 0 ≤ tariff N t)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

theorem bill_nn (hn : threshold ≤ N) (p : ℕ) : 0 ≤ bill N p := by
  refine sum_nonneg fun t ht => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  exact le_trans (by norm_num) (tariff_bounds hn (mem_powersetCard.mpr
    ⟨hs.trans (filter_subset _ _),hc⟩)).1

def outside (N p : ℕ) := ∑ q ∈ (G19.late N).filter (fun q => q ∣ N-p) \ off N p, pay N q

theorem outside_nn (N p : ℕ) : 0 ≤ outside N p :=
  sum_nonneg fun _ _ => BG01.pay_nonneg _ _

theorem exact_weight (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    score N p + Unified77.side N p = 0.178 - discount N (off N p) - outside N p := by
  have hi : off N p ⊆ (G19.late N).filter fun q => q ∣ N-p := by
    intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp ha).1).1,hb⟩
  have h : (∑ q ∈ off N p, pay N q) = Unified77.side N p + discount N (off N p) := by
    rw [← sub_eq_iff_eq_add,discount,← sum_sub_distrib,off,Article169.BQ01.other_eq,filter_union]
    have hdis : Disjoint (J12a.band N 1) (J12a.band N 2) := by
      refine disjoint_left.mpr fun q hq hq' => ?_
      exact absurd ((mem_filter.mp hq).2.symm.trans (mem_filter.mp hq').2) (by decide)
    rw [sum_union (disjoint_filter_filter hdis),Unified77.side,countAt,countAt]
    congr 1
    · rw [mul_comm,← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun q hq => ?_
      have hq' := mem_filter.mp (mem_filter.mp hq).1
      rw [BG01.pay_eq hn hq'.1,gap,hq'.2,ite_eq_left rfl,y]
      ring
    · rw [mul_comm,← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun q hq => ?_
      have hq' := mem_filter.mp (mem_filter.mp hq).1
      rw [BG01.pay_eq hn hq'.1,gap,hq'.2,ite_eq_right (by decide : (2:ℕ) ≠ 1),y]
      ring
  rw [score,BG01.cost_eq hn hp,outside,sum_sdiff_eq_sub hi,h]
  ring

/-- After reserving one pair for the whole row, every further pair
returns at least 0.148. This includes mixed-band and same-band pairs. -/
theorem multi (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) (hb : 2 ≤ Base60.b N p) :
    score N p + Unified77.side N p + outside N p +
      0.148 * (((Base60.b N p).choose 2:ℝ) - 1) ≤ bill N p := by
  rw [BQ01.card hp] at hb
  have hc : 0 < ((off N p).powersetCard 2).card := by
    rw [card_powersetCard]
    exact Nat.choose_pos hb
  obtain ⟨t,ht⟩ := card_pos.mp hc
  have hg : discount N t ≤ discount N (off N p) := by
    refine sum_le_sum_of_subset_of_nonneg (mem_powersetCard.mp ht).1 ?_
    exact fun q hq _ => (ranges hn (mem_filter.mp hq).1).1
  let U := ((off N p).powersetCard 2).erase t
  have hm : (∑ _u ∈ U, (0.148:ℝ)) ≤ ∑ u ∈ U, tariff N u := by
    refine sum_le_sum fun u hu => ?_
    obtain ⟨ha,hc'⟩ := mem_powersetCard.mp (mem_of_mem_erase hu)
    exact (tariff_bounds hn (mem_powersetCard.mpr ⟨ha.trans (filter_subset _ _),hc'⟩)).1
  rw [sum_const,nsmul_eq_mul] at hm
  have hcard : (U.card:ℝ) = ((Base60.b N p).choose 2:ℝ) - 1 := by
    unfold U
    rw [card_erase_of_mem ht,Nat.cast_sub hc,Nat.cast_one,
      card_powersetCard,BQ01.card hp]
  rw [hcard] at hm
  rw [exact_weight hn hp,bill,← add_sum_erase _ _ ht,tariff]
  unfold U at hm
  linarith only [hm,hg]

#print axioms paid
#print axioms multi

open private Article169.A77N20.price Article169.A77N20.band Article169.A77N20.line from A77N20
open private Article169.BE15.level_lt from Route56.E15

def middle (N : ℕ) := (G19.late N).filter fun q => level N q < 13
def extra (N p : ℕ) := ∑ q ∈ middle N with q ∣ N-p, A77N20.fee .basic N q
theorem extra_nn (N p : ℕ) : 0 ≤ extra N p := sum_nonneg fun _ _ => le_max_left _ _

private theorem middle_main (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ middle N, A77N20.fee .basic N q *
      (scalar N (BL18.radius N q) / ((q:ℝ)-1))) ≤ 0.044106 * H N := by
  have hn' : (∑ i ∈ range 13, Article169.A77N20.price .basic i) ≤
      (0.044106 / 12.902353:ℚ) := by decide +kernel
  have h : (∑ i ∈ range 13, ∑ q ∈ J12a.band N i,
      A77N20.fee .basic N q * (BD19.multiplier N q / ((q:ℝ)-1))) ≤
      ∑ i ∈ range 13, (Article169.A77N20.price .basic i:ℝ) :=
    sum_le_sum fun i hi => Article169.A77N20.band .basic hn ((mem_range.mp hi).trans (by decide))
  simp only [J12a.band,sum_filter] at h
  rw [sum_comm] at h
  have hc := (Rat.cast_le (K:=ℝ)).mpr hn'
  push_cast at hc
  have hu : (∑ q ∈ middle N, A77N20.fee .basic N q *
      (BD19.multiplier N q / ((q:ℝ)-1))) ≤ 0.044106 / 12.902353 := by
    rw [middle,sum_filter]
    refine le_trans (sum_le_sum fun q _ => ?_) (h.trans hc)
    simp
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ ((mul_le_mul hu (Integrated56.product hn he) hm (by norm_num)).trans_eq
    (by ring))
  rw [sum_mul]
  refine sum_congr rfl (fun q _ => ?_) |>.le
  unfold scalar BD19.multiplier
  ring

theorem middle_paid (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, extra N p) ≤ 0.044106 * H N + 0.03575003575 * totalErr N := by
  have hr := (sum_le_sum_of_subset_of_nonneg (f := excess N (BL18.radius N))
    (show middle N ⊆ G19.late N from filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
      (A77N20.shared_error hn he)
  have herr : (∑ q ∈ middle N, A77N20.fee .basic N q * excess N (BL18.radius N) q) ≤
      0.03575003575 * totalErr N := by
    have h := mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 0.03575)
    rw [mul_sum] at h
    refine le_trans (sum_le_sum fun q hq => ?_) (h.trans_eq (by ring))
    have hl := Article169.BE15.level_lt hn (mem_filter.mp hq).1
    exact mul_le_mul_of_nonneg_right
      (Article169.A77N20.line .basic hn hl (mem_filter.mpr ⟨(mem_filter.mp hq).1,rfl⟩)).1
      (abs_nonneg _)
  simp only [extra,sum_filter]
  rw [sum_comm]
  refine le_trans ?_ (add_le_add (middle_main hn he) herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_add,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Charge55.pointwise hn he (mem_filter.mp hq).1 _)
    (le_max_left _ _)

def inner (N p : ℕ) := (middle N).filter fun q => q ∣ N-p ∧ 3 ≤ level N q

private theorem pivot : ∀ i, i < 13 → A77N20.pivot .basic i ≤ 0.2055 := by decide +kernel

theorem inner_paid (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    score N p + Unified77.side N p + 0.089 * (inner N p).card ≤ 0.178 + extra N p := by
  have ho : inner N p ⊆ (G19.late N).filter (fun q => q ∣ N-p) \ off N p := by
    intro q hq
    obtain ⟨hm,hd,hl⟩ := mem_filter.mp hq
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hm).1,hd⟩,fun ha => ?_⟩
    exact hl.not_gt (mem_filter.mp (mem_sdiff.mp (mem_filter.mp ha).1).1).2
  have hx : inner N p ⊆ (middle N).filter fun q => q ∣ N-p :=
    fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.1⟩
  have h : 0.089 * (inner N p).card ≤ outside N p + extra N p := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (add_le_add
      (sum_le_sum_of_subset_of_nonneg (f := pay N) ho (fun _ _ _ => BG01.pay_nonneg _ _))
      (sum_le_sum_of_subset_of_nonneg (f := A77N20.fee .basic N) hx (fun _ _ _ => le_max_left _ _)))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have hc := (Rat.cast_le (K:=ℝ)).mpr (pivot _ (mem_filter.mp (mem_filter.mp hq).1).2)
    push_cast at hc
    unfold pay y A77N20.fee
    linarith only [hc,le_max_right (0:ℝ) (0.2945 - V04.size N q),
      le_max_right (0:ℝ) (V04.size N q - A77N20.pivot .basic (level N q))]
  have hd : 0 ≤ discount N (off N p) := sum_nonneg fun _ hq => (ranges hn (mem_filter.mp hq).1).1
  linarith only [h,hd,exact_weight hn hp]

#print axioms middle_paid
#print axioms inner_paid

open Filter
open private Article169.BQ16.side_eq from Route60.Q16

def fee (deep : Bool) (N p : ℕ) := bill N p + if deep then extra N p else 0
def weight (deep : Bool) (N p : ℕ) := score N p + Unified77.side N p - fee deep N p
def rows (deep : Bool) (N : ℕ) := (Unified77.free N).filter fun p => 0 < weight deep N p
def charge (deep : Bool) (N : ℕ) := ∑ p ∈ rows deep N, weight deep N p
def refund (deep : Bool) (N : ℕ) :=
  (∑ p ∈ V20.survivors N \ Unified77.free N, fee deep N p) +
  ∑ p ∈ Unified77.free N, max (-(weight deep N p)) 0

variable (deep : Bool)

theorem fee_nn (hn : threshold ≤ N) (p : ℕ) : 0 ≤ fee deep N p :=
  add_nonneg (bill_nn hn p) (by split; exact extra_nn N p; exact le_rfl)

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund deep N :=
  add_nonneg (sum_nonneg fun p _ => fee_nn deep hn p) (sum_nonneg fun _ _ => le_max_right _ _)

private theorem old_zero (hs : p ∈ V20.survivors N) (hb : Base60.b N p ≤ 1) :
    Pair77.fee N p = 0 := by
  unfold Pair77.fee
  rw [Article169.BQ16.side_eq hs] at hb
  generalize countAt N p 1 = x at hb ⊢
  generalize countAt N p 2 = y at hb ⊢
  rcases (show x = 0 ∧ y = 0 ∨ x = 1 ∧ y = 0 ∨ x = 0 ∧ y = 1 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Pair77.units,Nat.choose]

theorem support (hn : threshold ≤ N) (hp : p ∈ rows deep N) :
    p ∈ Pair77.rows N ∧ Base60.b N p ≤ 1 ∧ (deep = true → (inner N p).card ≤ 1) := by
  obtain ⟨hf,hw⟩ := mem_filter.mp hp
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  unfold weight at hw
  have hpos := lt_of_le_of_lt (fee_nn deep hn p) (sub_pos.mp hw)
  unfold fee at hw
  have hb : Base60.b N p ≤ 1 := by
    by_contra! h
    have hc : (1:ℝ) ≤ ((Base60.b N p).choose 2:ℝ) := by
      exact_mod_cast (show 1 ≤ (Base60.b N p).choose 2 from Nat.choose_pos h)
    have he : (0:ℝ) ≤ if deep then extra N p else 0 := by
      split; exact extra_nn N p; exact le_rfl
    linarith only [multi hn hs h,hw,hc,outside_nn N p,he]
  refine ⟨mem_filter.mpr ⟨hf,?_⟩,hb,?_⟩
  · have hz := old_zero hs hb
    simpa only [Pair77.weight,hz,sub_zero] using hpos
  · intro ht
    subst deep
    simp only [ite_true] at hw
    by_contra! h
    have hh : (2:ℝ) ≤ (inner N p).card := by exact_mod_cast h
    linarith only [hw,hh,inner_paid hn hs,bill_nn hn p]

theorem rank_four (hn : threshold ≤ N) (hp : p ∈ rows deep N)
    (hk : (N-p).primeFactorsList.length = 4) : Base60.b N p = 1 := by
  obtain ⟨hr,hb,_⟩ := support deep hn hp
  obtain ⟨_,_,_,_,_,_,hl,_⟩ := Pair77.geometry hn hr
  omega

theorem disjoint (hn : threshold ≤ N) : Disjoint (Reduced77.target N) (rows deep N) :=
  (Pair77.disjoint hn).mono_right (fun _ hp => (support deep hn hp).1)

def signedSum (N : ℕ) := ∑ p ∈ Unified77.free N, (score N p + Unified77.side N p)

theorem balance (hn : threshold ≤ N) :
    signedSum N + refund deep N = charge deep N + ∑ p ∈ V20.survivors N, fee deep N p := by
  have hsub : Unified77.free N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (Support77.clean hn hp)).1
  unfold signedSum refund charge rows
  rw [← sum_sdiff hsub,sum_filter,add_left_comm,← sum_add_distrib,
    add_left_comm (∑ p ∈ Unified77.free N, _) (∑ p ∈ V20.survivors N \ Unified77.free N, fee deep N p),
    ← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun p _ => ?_)
  split
  · next h => rw [max_eq_right (neg_nonpos.mpr h.le)]; unfold weight; ring
  · next h => rw [max_eq_left (neg_nonneg.mpr (le_of_not_gt h))]; unfold weight; ring

#print axioms support
#print axioms balance

open private Article169.Unified77.high Article169.Unified77.good Article169.Unified77.rest
  Article169.Unified77.row Article169.Unified77.upper from Unified77

/-- Keep the entire signed contribution on free rows, including negative rows. -/
theorem signed_book (hn : threshold ≤ N) :
    Unified77.total N + 0.178 * (Band59.short N).card ≤
      0.178 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ) + 2 * (H N / 10^150)) + signedSum N := by
  have hs : Band59.short N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hf : Unified77.free N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (Support77.clean hn hp)).1
  have hrw (p : ℕ) (hp : p ∈ V20.survivors N) :
      Unified77.term N p + 0.178 * (if p ∈ Band59.short N then (1:ℝ) else 0) ≤
        0.178 * (if p ∈ Article169.Unified77.good N then (1:ℝ) else 0) +
        0.178 * (if p ∈ Article169.Unified77.high N then (1:ℝ) else 0) +
        0.178 * (if p ∈ Article169.Unified77.rest N then (1:ℝ) else 0) +
        (if p ∈ Unified77.free N then score N p + Unified77.side N p else 0) := by
    by_cases h : p ∈ Unified77.free N
    · have hz := (mem_filter.mp h).2
      have hnsh : p ∉ Band59.short N := by
        intro ha
        have ho : countAt N p 0 = 1 := (mem_filter.mp (mem_filter.mp ha).1).2
        omega
      rw [ite_eq_right hnsh,ite_eq_left h,Unified77.zero hz,mul_zero,add_zero]
      exact le_add_of_nonneg_left (by split_ifs <;> norm_num)
    simpa only [ite_eq_right h] using Article169.Unified77.row hn hp
  have h := sum_le_sum hrw
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs] at h
  have hh := (Article169.Unified77.upper (N:=N) (Article169.Unified77.high N)).trans
    (Nat.cast_le.mpr (BG05.high_count N))
  have hg : (∑ p ∈ V20.survivors N, if p ∈ Article169.Unified77.good N then (1:ℝ) else 0) ≤
      (D b170 N:ℝ) := Article169.Unified77.upper _
  have hr := (Article169.Unified77.upper (N:=N) (Article169.Unified77.rest N)).trans
    (BN09.exceptional_card hn)
  have hu : (∑ p ∈ V20.survivors N, if p ∈ Unified77.free N then
      score N p + Unified77.side N p else 0) = signedSum N := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hf]; rfl
  unfold Unified77.total
  linarith only [h,hh,hg,hr,hu]

def cost (deep : Bool) (N : ℕ) := Short76.cost N + (500/89) * (charge deep N - refund deep N)

theorem exact_count (hn : threshold ≤ N) (he : Even N) :
    5.956252742707748 * H N + 5.963748024437799 * (H N / Real.log N) -
      40.493 * totalErr N - cost deep N - (500/89) * (∑ p ∈ V20.survivors N, fee deep N p) -
      (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold cost
  linarith only [Surplus77.lower hn he,signed_book hn,A77N16.before hn he,balance deep hn,
    R71A13.triples_with_log_finer hn he,Band55.total_nonneg N,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms exact_count

theorem count (hn : threshold ≤ N) (he : Even N) :
    5.52395286706729856 * H N + 5.963748024437799 * (H N / Real.log N) -
      41.493001 * totalErr N - cost false N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := exact_count false hn he
  simp only [fee,Bool.false_eq_true,ite_false,add_zero] at h
  have ht := paid hn he
  unfold spent at ht
  linarith only [h,ht,P13.hpos (above hn)]

theorem deep_count (hn : threshold ≤ N) (he : Even N) :
    5.27616635021336597 * H N + 5.963748024437799 * (H N / Real.log N) -
      41.693844 * totalErr N - cost true N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := exact_count true hn he
  simp only [fee,ite_true,sum_add_distrib] at h
  have ht := paid hn he
  unfold spent at ht
  linarith only [h,ht,middle_paid hn he,Band55.total_nonneg N,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.27051445838192924 * H N + 5.963748024437799 * (H N / Real.log N) -
      cost false N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem deep_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.02272794152799665 * H N + 5.963748024437799 * (H N / Real.log N) -
      cost true N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [deep_count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms count
#print axioms deep_count
#print axioms eventual
#print axioms deep_eventual

/-- Exact reduction of the positive charge. This is separate from the net
price of the new sieve terms, which is included in count and deep_count. -/
theorem saved (hn : threshold ≤ N) :
    Pair77.charge N = (∑ p ∈ Pair77.rows N \ rows deep N, Pair77.weight N p) +
      charge deep N + ∑ p ∈ rows deep N, fee deep N p := by
  have hs : rows deep N ⊆ Pair77.rows N := fun _ hp => (support deep hn hp).1
  unfold Pair77.charge charge
  rw [← sum_sdiff hs,add_assoc,← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun p hp => ?_)
  have hv := (mem_inter.mp (Support77.clean hn (mem_filter.mp hp).1)).1
  rw [Pair77.weight,old_zero hv (support deep hn hp).2.1,weight,sub_zero,sub_add_cancel]

theorem deep_cap (hn : threshold ≤ N) :
    charge true N + 0.089 * (∑ p ∈ rows true N, ((inner N p).card:ℝ)) ≤
      0.178 * (rows true N).card := by
  rw [charge,mul_sum,← sum_add_distrib,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  have hv := (mem_inter.mp (Support77.clean hn (mem_filter.mp hp).1)).1
  simp only [weight,fee,ite_true]
  linarith only [inner_paid hn hv,bill_nn hn p]

def negative (N : ℕ) :=
  ∑ p ∈ Unified77.free N, max (-(score N p + Unified77.side N p)) 0

theorem negative_nn (N : ℕ) : 0 ≤ negative N := sum_nonneg fun _ _ => le_max_right _ _

theorem recover (N : ℕ) : signedSum N + negative N = Unified77.expense N := by
  unfold signedSum negative Unified77.expense
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rcases le_total 0 (score N p + Unified77.side N p) with h|h
  · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h,add_zero]
  rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,add_neg_cancel]

/-- Upgrade without switching the existing Pair77 tariff or rest. -/
theorem pair_count (hn : threshold ≤ N) (he : Even N) :
    5.27554802560477876 * H N + 5.963748024437799 * (H N / Real.log N) -
      48.185 * totalErr N - Pair77.cost N + (500/89) * negative N -
      (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := exact_count false hn he
  unfold cost at h
  unfold Pair77.cost
  linarith only [h,balance false hn,recover N,Pair77.strip hn he,Pair77.separate hn,
    Pair77.upper hn he,Band55.total_nonneg N,P13.hpos (above hn)]

theorem pair_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.02210961691940945 * H N + 5.963748024437799 * (H N / Real.log N) -
      Pair77.cost N + (500/89) * negative N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [pair_count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms saved
#print axioms deep_cap
#print axioms pair_count
#print axioms pair_eventual
end Article169.A78N20
