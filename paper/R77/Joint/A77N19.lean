import Sieve76
import A76N18
import A76N01
import B76N19
import B76N09
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
open scoped Classical
namespace Article169.A77N19
open Finset Sift Tables Angle Pricing Charge55 A76N10
open private Article169.BG12.words Article169.BG12.mem_words from Route57.G12
open private Article169.A76N10.envelope Article169.A76N10.subset_rows from A76N10
open private Article169.B76N06.unitsDue from B76N06
open private Article169.BQ12.single Article169.BQ12.cost Article169.BQ12.labels from Route60.Q12
open private Article169.BP12.envelope from Route59.P12
open private Article169.V20.empty_table Article169.V20.single_table from Article169.V20
open private Article169.BN16.length_le from Route58.N16
open private Article169.A76N01.ordinary_card from A76N01
variable {N p : ℕ}
open private Article169.B76N06.hitsSum Article169.B76N06.bound from B76N06
open private Article169.A76N18.counts Article169.A76N18.kernel Article169.A76N18.single_lower from A76N18

private def fee (i : ℕ) : ℕ :=
  [0,7411321,15335849,0,0,0,7924529,0,0,0,0,0,6792454,16981132,24905660,55471698].getD i 0

private structure Plan where
  c : ℕ
  a : ℕ
  b : ℕ
  e : ℕ
  m : ℕ
  x : ℕ
  f : ℕ
  t : ℕ

private def light : Plan := ⟨92830189,60618868,22641510,31675474,3267927,9686795,1,6000000⟩
private def full : Plan := ⟨148301887,100754717,70188679,53207547,22641509,35094340,0,5660377⟩

private def pos (r : Plan) (i j : ℕ) :=
  r.c + r.e * i.choose 2 + r.m * j.choose 2 + r.x * (i*j)
private def neg (r : Plan) (i j : ℕ) := r.a*i + r.b*j + r.t * i.choose 3
private def test (r : Plan) (s : List ℕ) : Bool :=
  let i := Duo55.hits s
  let j := BQ12.marksIn s
  decide (max (Article169.A76N10.envelope s) 0 + (neg r i j : ℤ) ≤
    (pos r i j : ℤ) + ((r.f * (s.map fee).sum : ℕ):ℤ) +
    (Article169.B76N06.unitsDue (s.map BG12.bin) : ℤ) +
    (if s = [] then 180000000 - (r.c:ℤ) else 0))

private def Valid (r : Plan) : Prop :=
  (∀ n : Fin 5, (Article169.BG12.words 16 n.val).all (test r) = true) ∧
  (∀ i j : Fin 12, neg r i.val j.val ≤ pos r i.val j.val)

set_option maxHeartbeats 650000000 in
private theorem light_ok : Valid light := by unfold Valid; decide +kernel
set_option maxHeartbeats 650000000 in
private theorem full_ok : Valid full := by unfold Valid; decide +kernel

private def early (N p : ℕ) := Duo55.hits (V20.low N (N-p))
private def mid (N p : ℕ) := BQ12.marksIn (V20.low N (N-p))
private def extra (N p : ℕ) := Article169.BQ12.single fee (V20.low N (N-p))
private def line (r : Plan) (N p : ℕ) : ℝ :=
  ((pos r (early N p) (mid N p) : ℝ) - neg r (early N p) (mid N p)) / 10^7 +
    r.f * extra N p

private theorem nn {r : Plan} (ok : Valid r) (hp : p ∈ V20.survivors N) :
    0 ≤ line r N p := by
  have hh : early N p ≤ 11 :=
    (List.length_filter_le _ _).trans (Article169.BN16.length_le hp)
  have hm : mid N p ≤ 11 :=
    (List.length_filter_le _ _).trans (Article169.BN16.length_le hp)
  have ht := ok.2 ⟨early N p,by omega⟩ ⟨mid N p,by omega⟩
  exact add_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ht)) (by norm_num))
    (by unfold extra Article169.BQ12.single; positivity)

private theorem point {r : Plan} (ok : Valid r) (hp : p ∈ smallRanks N) :
    V17.positive N (N-p) ≤ line r N p + B76N06.due N p +
      (if V20.low N (N-p) = [] then 18 - (r.c:ℝ)/10^7 else 0) := by
  let s := V20.low N (N-p)
  obtain ⟨hl,hk⟩ := mem_filter.mp hp
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  have hlen : s.length < 5 := (List.length_filter_le _ _).trans_lt
    ((X08.budget hl).1.trans_lt (mem_Ico.mp hk).2)
  have h := List.all_eq_true.mp (ok.1 ⟨s.length,hlen⟩) s
    (Article169.BG12.mem_words (by decide : 16 ≤ 25) hs rfl hb)
  simp only [test,decide_eq_true_eq] at h
  have hu : units s ≤ Article169.A76N10.envelope s := by
    have hw := Article169.BP12.envelope hs hb
    generalize s = t at hb hw ⊢
    match t with
    | [] => exact Article169.V20.empty_table.le
    | [i] => exact (Article169.V20.single_table i (hb i (by simp))).le
    | _::_::_ => exact hw
  have hv := (Int.cast_le (R := ℝ)).mpr (le_trans (add_le_add (max_le_max hu le_rfl) le_rfl) h)
  rw [V17.positive,W,ite_eq_left (mem_filter.mp hl).2.1,V20.units_low]
  change max ((units s:ℝ) / 10^7) 0 ≤
    ((pos r (Duo55.hits s) (BQ12.marksIn s):ℝ) - neg r (Duo55.hits s) (BQ12.marksIn s)) / 10^7 +
      r.f * (((s.map fee).sum:ℝ)/10^7) +
    (Article169.B76N06.unitsDue (s.map BG12.bin):ℝ) / 10^7 +
    (if s = [] then 18 - (r.c:ℝ)/10^7 else 0)
  generalize (s.map fee).sum = w at hv ⊢
  push_cast at hv
  split_ifs at hv ⊢ <;>
    apply max_le <;> linarith only [hv,le_max_left (units s:ℝ) 0,le_max_right (units s:ℝ) 0]

private theorem marksSum (s : List ℕ) :
    (BQ12.marksIn s:ℝ) = ∑ i ∈ Ico 3 7, (s.count i:ℝ) := by
  induction s with
  | nil => simp [BQ12.marksIn]
  | cons a s ih =>
    unfold BQ12.marksIn at *
    simp only [List.filter_cons,List.count_cons,beq_iff_eq,Nat.cast_add,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,sum_add_distrib,Finset.sum_ite_eq,mem_Ico]
    simp at ih
    by_cases h : 3 ≤ a ∧ a < 7 <;> simp [h,ih]

private theorem label_sum {i : ℕ} (hi : i < 16) (N : ℕ) :
    (∑ p ∈ V20.survivors N, ((V20.low N (N-p)).count i:ℝ)) = J12a.bandCount N i := by
  rw [Article169.A76N18.counts]
  exact sum_congr rfl fun _ hp ↦ by rw [BQ16.countAt,BN01.band_card hp hi]

private theorem early_lower (hn : threshold ≤ N) (he : Even N) :
    5.5542114 * H N - 9 * totalErr N ≤ ∑ p ∈ V20.survivors N, (early N p:ℝ) := by
  simp only [early,Article169.B76N06.hitsSum]
  rw [sum_comm]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  rw [label_sum (by decide), label_sum (by decide), label_sum (by decide)]
  linarith only [BE11.level0_lower hn he,A76N18.label1 hn he,A76N18.label2 hn he,
    BE11.base_lower hn he,P13.hpos (above hn)]

private theorem label3 (hn : threshold ≤ N) (he : Even N) :
    0.98312 * 0.059530648 * BE11.base N - 3 * totalErr N ≤ J12a.bandCount N 3 := by
  have hl : 1.132576 ≤ Real.log (4.10364201 - 1) := by
    rw [Real.le_log_iff_exp_le (by norm_num),show (1.132576:ℝ) = (2:ℕ)*(1.132576/2) by norm_num,Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_bound' (by norm_num) (by norm_num) (n:=12) (by norm_num)) _).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  refine Article169.A76N18.single_lower hn he (by decide) (by norm_num) (by norm_num) ?_ ?_
  · exact Article169.A76N18.kernel hn (by norm_num [ordinary,BD15.power,Range52.edge,Tables.edges,List.getD])
      (by norm_num [ordinary,BD15.power,Range52.edge,Tables.edges,List.getD])
      (by norm_num) hl (by norm_num) (by norm_num)
  · exact le_trans (by norm_num [BL09.width,List.getD]) (BD11.band_numeric hn (by decide : 3 < 16))

private theorem label4 (hn : threshold ≤ N) (he : Even N) :
    0.97836 * 0.061139580 * BE11.base N - 3 * totalErr N ≤ J12a.bandCount N 4 := by
  have hl : 1.098689 ≤ Real.log (4.00023201 - 1) := by
    rw [Real.le_log_iff_exp_le (by norm_num),show (1.098689:ℝ) = (2:ℕ)*(1.098689/2) by norm_num,Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_bound' (by norm_num) (by norm_num) (n:=12) (by norm_num)) _).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  refine Article169.A76N18.single_lower hn he (by decide) (by norm_num) (by norm_num) ?_ ?_
  · exact Article169.A76N18.kernel hn (by norm_num [ordinary,BD15.power,Range52.edge,Tables.edges,List.getD])
      (by norm_num [ordinary,BD15.power,Range52.edge,Tables.edges,List.getD])
      (by norm_num) hl (by norm_num) (by norm_num)
  · exact le_trans (by norm_num [BL09.width,List.getD]) (BD11.band_numeric hn (by decide : 4 < 16))

private theorem label5 (hn : threshold ≤ N) (he : Even N) :
    0.96736 * 0.094261253 * BE11.base N - 3 * totalErr N ≤ J12a.bandCount N 5 := by
  have hl : 1.039528 ≤ Real.log (3.82788201 - 1) := by
    rw [Real.le_log_iff_exp_le (by norm_num),show (1.039528:ℝ) = (2:ℕ)*(1.039528/2) by norm_num,Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_bound' (by norm_num) (by norm_num) (n:=12) (by norm_num)) _).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  refine Article169.A76N18.single_lower hn he (by decide) (by norm_num) (by norm_num) ?_ ?_
  · exact Article169.A76N18.kernel hn (by norm_num [ordinary,BD15.power,Range52.edge,Tables.edges,List.getD])
      (by norm_num [ordinary,BD15.power,Range52.edge,Tables.edges,List.getD])
      (by norm_num) hl (by norm_num) (by norm_num)
  · exact le_trans (by norm_num [BL09.width,List.getD]) (BD11.band_numeric hn (by decide : 5 < 16))

private theorem label6 (hn : threshold ≤ N) (he : Even N) :
    0.94919 * 0.097080452 * BE11.base N - 3 * totalErr N ≤ J12a.bandCount N 6 := by
  have hl : 0.967953 ≤ Real.log (3.63255201 - 1) := by
    rw [Real.le_log_iff_exp_le (by norm_num),show (0.967953:ℝ) = (2:ℕ)*(0.967953/2) by norm_num,Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_bound' (by norm_num) (by norm_num) (n:=12) (by norm_num)) _).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  refine Article169.A76N18.single_lower hn he (by decide) (by norm_num) (by norm_num) ?_ ?_
  · exact Article169.A76N18.kernel hn (by norm_num [ordinary,BD15.power,Range52.edge,Tables.edges,List.getD])
      (by norm_num [ordinary,BD15.power,Range52.edge,Tables.edges,List.getD])
      (by norm_num) hl (by norm_num) (by norm_num)
  · exact le_trans (by norm_num [BL09.width,List.getD]) (BD11.band_numeric hn (by decide : 6 < 16))

private theorem mid_lower (hn : threshold ≤ N) (he : Even N) :
    3.8885259 * H N - 12 * totalErr N ≤ ∑ p ∈ V20.survivors N, (mid N p:ℝ) := by
  simp only [mid,marksSum]
  rw [sum_comm, show Ico 3 7 = ({3,4,5,6} : Finset ℕ) by decide]
  simp only [sum_insert (by decide : 3 ∉ ({4,5,6}:Finset ℕ)),
    sum_insert (by decide : 4 ∉ ({5,6}:Finset ℕ)),sum_insert (by decide : 5 ∉ ({6}:Finset ℕ)),
    sum_singleton]
  rw [label_sum (by decide),label_sum (by decide),label_sum (by decide),label_sum (by decide)]
  linarith only [label3 hn he,label4 hn he,label5 hn he,label6 hn he,
    BE11.base_lower hn he,P13.hpos (above hn)]

private theorem mixed (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, (early N p:ℝ) * mid N p) ≤
      2.512403 * H N + 36 * totalErr N := by
  have h : (∑ i ∈ range 3, ∑ j ∈ Ico 3 7, Article169.B76N06.bound i j) ≤ (2.512403:ℚ) :=
    by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hc
  have hb := sum_le_sum (s := range 3) fun i hi ↦ sum_le_sum (s := Ico 3 7) fun j hj ↦
    B76N06.cross_bound hn he hi (show j ∈ Ico 3 12 by simp only [mem_Ico] at hj ⊢; omega)
  have hx : (∑ p ∈ V20.survivors N, (early N p:ℝ) * mid N p) =
      ∑ i ∈ range 3, ∑ j ∈ Ico 3 7, BQ16.cross N i j := by
    simp only [early,mid,Article169.B76N06.hitsSum,marksSum,sum_mul,BQ16.cross]
    simp only [mul_sum]
    rw [sum_comm (s := V20.survivors N)]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj ↦ sum_congr rfl fun p hp ↦ ?_
    simp only [mem_range,mem_Ico] at hi hj
    rw [BQ16.countAt,BQ16.countAt,BN01.band_card hp (by omega),BN01.band_card hp (by omega)]
  rw [hx]
  simp only [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,card_range,Nat.card_Ico] at hb
  norm_num at hb
  linarith only [hb,mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le]

private theorem extra_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, extra N p) ≤ 12.902353 * H N * 1.4980573 + 720 * totalErr N := by
  have ha : ∀ j : Fin 16, fee j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, (fee i : ℚ) / 10^7 * BE15.budget i) ≤
      14980573 / 10^7 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  exact Article169.BQ12.cost hn he fee (by norm_num : (0:ℝ) ≤ 1.4980573)
    (fun i hi ↦ ha ⟨i,hi⟩) (hr.trans (by norm_num))

/-- Only the part of the upper-rank reserve located on the two lower ranks. -/
def used (N : ℕ) := ∑ p ∈ smallRanks N, B76N06.due N p

theorem used_le (hn : threshold ≤ N) : used N ≤ B76N06.unused N := by
  have hu : smallRanks N ⊆ V20.survivors N \ B76N06.rows N := by
    intro p h
    refine mem_sdiff.mpr ⟨Article169.A76N10.subset_rows hn h,fun h' ↦ ?_⟩
    exact (mem_Ico.mp (mem_filter.mp h).2).2.not_ge (mem_Ico.mp (mem_filter.mp h').2).1
  exact sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ ↦ by unfold B76N06.due; positivity)

private theorem exact_paid (N : ℕ) :
    Next75A10.low N + paid N = ∑ p ∈ smallRanks N, V17.positive N (N-p) := by
  unfold Next75A10.low reduced
  rw [sum_fiberwise_eq_sum_filter (live N) (Ico 3 5) (fun p ↦ (N-p).primeFactorsList.length)
    (fun p ↦ max (W N (N-p) - pay (charge N) (N-p)) 0)]
  change (∑ p ∈ smallRanks N, U20.residual N (N-p)) + paid N = _
  rw [paid,← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ V17.residual_add_min N (N-p)

open private Article169.V20.low_nil_of_levels from Article169.V20

private theorem account {r : Plan} (ok : Valid r) (hn : threshold ≤ N) :
    Next75A10.low N + paid N - used N + (r.c:ℝ) / 10^7 * (Cut.dead N).card ≤
      (∑ p ∈ V20.survivors N, line r N p) +
      (18 - (r.c:ℝ) / 10^7) * ((emptyRows N).card:ℝ) := by
  have hs : smallRanks N ∪ Cut.dead N ⊆ V20.survivors N := by
    refine union_subset (Article169.A76N10.subset_rows hn) ?_
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, Q13.high_rough N _ (tower_facts.2.1.trans hn)
      (mem_filter.mp hp).2⟩
  have hd : (∑ p ∈ Cut.dead N, line r N p) = (r.c:ℝ) / 10^7 * (Cut.dead N).card := by
    have hx (p : ℕ) (hp : p ∈ Cut.dead N) : line r N p = (r.c:ℝ) / 10^7 := by
      have hu : V20.low N (N-p) = [] := Article169.V20.low_nil_of_levels fun q hq ↦
        (by rw [Q13.high_level N _ (tower_facts.2.1.trans hn) (mem_filter.mp hp).2 q hq]; decide)
      simp [line,early,mid,extra,Article169.BQ12.single,hu,Duo55.hits,BQ12.marksIn,pos,neg]
    rw [sum_congr rfl hx,sum_const,nsmul_eq_mul,mul_comm]
  have hh := sum_le_sum_of_subset_of_nonneg (f := line r N) hs (fun _ hp _ ↦ nn ok hp)
  have dis : Disjoint (smallRanks N) (Cut.dead N) := (Shared.apart N).mono_left (filter_subset _ _)
  rw [sum_union dis,hd] at hh
  have hp := sum_le_sum (s := smallRanks N) fun _ h ↦ point ok h
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hp
  rw [exact_paid,used,emptyRows]
  linarith only [hp,hh]

private theorem total (r : Plan) (N : ℕ) :
    (∑ p ∈ V20.survivors N, line r N p) =
    (((r.c:ℝ) * ((V20.survivors N).card:ℝ) + r.e * Duo55.moments N +
        r.m * BQ12.second N + r.x * (∑ p ∈ V20.survivors N, (early N p:ℝ) * mid N p)) -
      (r.a * (∑ p ∈ V20.survivors N, (early N p:ℝ)) +
        r.b * (∑ p ∈ V20.survivors N, (mid N p:ℝ)) +
        r.t * (∑ p ∈ V20.survivors N, B76N19.mass N p))) / 10^7 +
      r.f * ∑ p ∈ V20.survivors N, extra N p := by
  simp only [line,pos,neg,Nat.cast_add,Nat.cast_mul,sum_add_distrib,← sum_div,
    sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,Duo55.moments,BQ12.second,early,mid,B76N19.mass,Base60.h]
  ring

private theorem first (ok : Valid light) (hn : threshold ≤ N) (he : Even N) :
    Next75A10.low N + paid N - used N + 9.2830189 * (OffDiagonal.count N:ℝ) +
      (8.7169811/18) * B76N10.refund N ≤ 120.148375 * H N + 933.884 * totalErr N := by
  have h := account ok hn
  rw [total] at h
  norm_num [light] at h
  have ho : (OffDiagonal.count N : ℝ) ≤ Sector.highB N := Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  linarith only [h,ho,R56.highB_le hn,Article169.A76N01.ordinary_card hn he,
    BE07.explicit_error hn he,BQ12.pair_bound hn he,early_lower hn he,mid_lower hn he,
    mixed hn he,extra_bound hn he,B76N10.empty_upper hn he,B76N19.mass_lower hn he,P13.hpos (above hn),Band55.total_nonneg N]

private theorem second (ok : Valid full) (hn : threshold ≤ N) (he : Even N) :
    Next75A10.low N + paid N - used N + 14.8301887 * (OffDiagonal.count N:ℝ) +
      (3.1698113/18) * B76N10.refund N ≤ 134.058022 * H N + 455.593 * totalErr N := by
  have h := account ok hn
  rw [total] at h
  norm_num [full] at h
  have ho : (OffDiagonal.count N : ℝ) ≤ Sector.highB N := Nat.cast_le.mpr (OffDiagonal.sandwich hn).1
  linarith only [h,ho,R56.highB_le hn,Article169.A76N01.ordinary_card hn he,
    BE07.explicit_error hn he,BQ12.pair_bound hn he,early_lower hn he,mid_lower hn he,
    mixed hn he,B76N10.empty_upper hn he,B76N19.mass_lower hn he,P13.hpos (above hn),Band55.total_nonneg N]

/-- Joint bound with the smaller constant. Only 'used' is drawn from
the higher-rank account, and no high-rank refund is spent. -/
theorem joint_paid (hn : threshold ≤ N) (he : Even N) :
    Next75A10.low N + A76N10.paid N - used N + 9.2830189 * (OffDiagonal.count N:ℝ) +
      (8.7169811/18) * B76N10.refund N ≤ 120.148375 * H N + 933.884 * totalErr N :=
  first light_ok hn he

/-- Alternative joint bound paying a larger share of the dead sector. -/
theorem joint_dead (hn : threshold ≤ N) (he : Even N) :
    Next75A10.low N + A76N10.paid N - used N + 14.8301887 * (OffDiagonal.count N:ℝ) +
      (3.1698113/18) * B76N10.refund N ≤ 134.058022 * H N + 455.593 * totalErr N :=
  second full_ok hn he

/-- The reserve on the complement of the two disjoint rank sets is kept. -/
def retained (N : ℕ) : ℝ :=
  (B76N06.unused N - used N) + B76N06.refund N + R70A11.refund N +
    J07a.credit N + V17.saving N + A76N20.negative N + A76N10.paid N

theorem retained_nonneg (hn : threshold ≤ N) : 0 ≤ retained N := by
  have hp : 0 ≤ A76N10.paid N := sum_nonneg fun _ _ ↦ le_min (le_max_right _ _)
    (sum_nonneg fun _ _ ↦ charge_nonneg _ _ _)
  unfold retained
  linarith only [used_le hn,(B76N06.nonneg N).1,R70A11.refund_nonneg N,
    J07a.credit_nonneg N,V17.saving_nonneg N,A76N20.negative_nonneg N,hp]

theorem low_upper (hn : threshold ≤ N) (he : Even N) :
    Sieve76.low N + retained N ≤ min
      (120.148375 * H N + 933.884 * totalErr N + 8.7169811 * (OffDiagonal.count N:ℝ) -
        (8.7169811/18) * B76N10.refund N)
      (134.058022 * H N + 455.593 * totalErr N + 3.1698113 * (OffDiagonal.count N:ℝ) -
        (3.1698113/18) * B76N10.refund N) := by
  unfold Sieve76.low retained B76N06.credits
  exact le_min (by linarith only [joint_paid hn he]) (by linarith only [joint_dead hn he])

/-- A bound on the entire two-rank contribution without spending 'unused'. -/
theorem gross (hn : threshold ≤ N) (he : Even N) :
    Next75A10.low N + A76N10.paid N + 9.2830189 * (OffDiagonal.count N:ℝ) +
      (8.7169811/18) * B76N10.refund N + B76N06.refund N + (B76N06.unused N - used N) +
      (∑ i ∈ Ico 5 8, reduced N (charge N) i) ≤
      132.195652 * H N + 1169.1067916 * totalErr N := by
  linarith only [joint_paid hn he,B76N06.ranks hn he]

open Filter
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Sieve76.low N + retained N + (3.1698113/18) * B76N10.refund N <
      150.710431 * H N := by
  filter_upwards [B76N09.count_upper,Prefix54.eventual,eventually_ge_atTop threshold]
    with N h hb hn he
  have hu := (low_upper hn he).trans (min_le_right _ _)
  linarith only [hu,h he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms joint_paid
#print axioms joint_dead
#print axioms low_upper
#print axioms retained_nonneg
#print axioms gross
#print axioms eventual
end Article169.A77N19
