import Close78

/-! An anchor cannot occur on a positive Balance78 row. Retain the
negative part of Exact78.term on anchored rows. Pay a linear pair
moment on levels 8--10 out of this part, leaving the entire tail
starting at level 11 for the ordered region. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000
open scoped Classical
namespace Article169.A79N20
open Finset Sift Base57 BQ16 Anchor57 Charge55 Tables
open private Article169.BN16.length_le from Route58.N16
open private Article169.Next75A18.limits from Next75A18
open private Article169.BP03.shape from Route59.P03
open private Article169.R70A01.unique from R70A01
open private Article169.Exact78.row Article169.Exact78.high Article169.Exact78.good
  Article169.Exact78.rest Article169.Exact78.upper from Exact78
variable {N p q r i : ℕ} {z : ℕ × ℕ}

def block := Ico 8 11
def mass (N p i : ℕ) := ∑ q ∈ J12a.band N i with q ∣ N-p, pay N q
def mid (N p : ℕ) := ∑ i ∈ block, (countAt N p i:ℝ)
def far (N p : ℕ) := ∑ i ∈ Ico 11 16, mass N p i
def pairRow (N p : ℕ) := (0.07475/3) * (countAt N p 0:ℝ) * mid N p
def returned (N p : ℕ) := if countAt N p 0 = 0 then 0 else -Exact78.term N p
def dist (N q : ℕ) := 0.21975 - V04.size N q
def inside (N p : ℕ) := ∑ i ∈ block, ∑ q ∈ J12a.band N i with q ∣ N-p, dist N q
def localGain (N p : ℕ) := (countAt N p 0:ℝ) * inside N p / 4
def extra (N : ℕ) := ∑ p ∈ V20.survivors N, localGain N p
def reserve (N p : ℕ) := returned N p - pairRow N p - localGain N p

private theorem indices (hi : i ∈ block) : 8 ≤ i ∧ i < 11 := mem_Ico.mp hi

private theorem span (hn : threshold ≤ N) (hi : i ∈ block) (hq : q ∈ J12a.band N i) :
    0.1953125 ≤ V04.size N q ∧ V04.size N q < 0.21975 := by
  obtain ⟨hl,hiu⟩ := indices hi
  have hu := Article169.Next75A18.limits hn (by omega : i < 16) hq
  interval_cases i <;> norm_num [Range52.edge,edges,List.getD] at hu <;>
    constructor <;> linarith only [hu.1,hu.2]

private theorem counts (s : List ℕ) :
    s.count 0 + s.count 8 + s.count 9 + s.count 10 ≤ s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.count_cons,beq_iff_eq,List.length_cons]
    split_ifs <;> omega

theorem cap (hp : p ∈ V20.survivors N) :
    (countAt N p 0:ℝ) + mid N p ≤ 11 := by
  have h := (counts _).trans (Article169.BN16.length_le hp)
  rw [mid,show block = {8,9,10} by decide]
  simp only [sum_insert (by decide : (8:ℕ) ∉ ({9,10} : Finset ℕ)),
    sum_insert (by decide : (9:ℕ) ∉ ({10} : Finset ℕ)),sum_singleton,← add_assoc]
  exact_mod_cast (show countAt N p 0 + countAt N p 8 + countAt N p 9 + countAt N p 10 ≤ 11 by
    simpa only [countAt,BN01.band_card hp (by decide : 0 < 16),
      BN01.band_card hp (by decide : 8 < 16),BN01.band_card hp (by decide : 9 < 16),
      BN01.band_card hp (by decide : 10 < 16)] using h)

theorem anchor_identity (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (ha : countAt N p 0 ≠ 0) :
    Exact78.term N p + (∑ i ∈ block, mass N p i) + far N p =
      0.178 * (1 - (countAt N p 0:ℝ) + ((countAt N p 0).choose 2:ℝ) -
        ((countAt N p 0).choose 3:ℝ)) := by
  have hcost : (∑ i ∈ range 16, mass N p i) = Base57.cost N p := by
    rw [BG01.cost_eq hn hp]
    simp only [mass,J12a.band,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    have hl : level N q < 16 :=
      (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
        (F18.mem_late.mp (mem_filter.mp hq).1).2.2
    simp [hl]
  rw [← sum_range_add_sum_Ico (mass N p) (by decide : 11 ≤ 16),
    ← sum_range_add_sum_Ico (mass N p) (by decide : 8 ≤ 11),
    ← sum_range_add_sum_Ico (mass N p) (by decide : 3 ≤ 8)] at hcost
  simp only [sum_range_succ,sum_range_zero,zero_add] at hcost
  have hout : A77N04.outside N p = ∑ i ∈ Ico 3 8, mass N p i := rfl
  have h0 : 0.1895 * countAt N p 0 + B76N04.extra N p = mass N p 0 := B76N04.row_exact N p
  have h1 : Exact78.side N p = mass N p 1 + mass N p 2 := Exact78.side_eq N p
  unfold Exact78.term Unified77.term score A77N04.bonus
  rw [ite_eq_right ha]
  unfold Exact78.side at h1
  unfold block far
  linarith only [hcost,hout,h0,h1]

private theorem inside_bounds (hn : threshold ≤ N) (p : ℕ) :
    0 ≤ inside N p ∧ inside N p ≤ 0.0244375 * mid N p := by
  constructor
  · exact sum_nonneg fun i hi => sum_nonneg fun q hq =>
      sub_nonneg.mpr (span hn hi (mem_filter.mp hq).1).2.le
  rw [mid,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [countAt,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq => ?_
  unfold dist
  linarith only [(span hn hi (mem_filter.mp hq).1).1]

theorem extra_nn (hn : threshold ≤ N) : 0 ≤ extra N :=
  sum_nonneg fun p _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (inside_bounds hn p).1) (by norm_num)

private theorem capacity {k : ℕ} {m v : ℝ} (hk : k ≤ 11) (ha : k ≠ 0)
    (hm : 0 ≤ m) (hu : (k:ℝ) + m ≤ 11)
    (hv : 0 ≤ v) (hw : v ≤ 0.0244375 * m) :
    (0.07475/3) * k * m + k * v / 4 + 0.178 * (1 - (k:ℝ) + (k.choose 2:ℝ) - (k.choose 3:ℝ)) ≤
      0.07475 * m + v := by
  interval_cases k <;> first | contradiction | norm_num [Nat.choose] at hu ⊢
  all_goals linarith only [hm,hu,hv,hw]

theorem far_le (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (ha : countAt N p 0 ≠ 0) : far N p ≤ reserve N p := by
  have hm : 0 ≤ mid N p := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ht := Clip76.cap hp
  have hc := capacity (by omega : countAt N p 0 ≤ 11) ha hm (cap hp) (inside_bounds hn p).1 (inside_bounds hn p).2
  have hl : 0.07475 * mid N p + inside N p ≤ ∑ i ∈ block, mass N p i := by
    rw [mid,inside,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [countAt,mul_comm,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [BG01.pay_eq hn (mem_filter.mp (mem_filter.mp hq).1).1,y]
    unfold dist
    apply le_of_eq; ring
  rw [reserve,returned,ite_eq_right ha,pairRow,localGain]
  linarith only [hc,hl,anchor_identity hn hp ha]

theorem reserve_nn (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) : 0 ≤ reserve N p := by
  by_cases h : countAt N p 0 = 0
  · simp [reserve,returned,pairRow,localGain,h]
  exact le_trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ => BG01.pay_nonneg _ _)
    (far_le hn hp h)

#print axioms anchor_identity
#print axioms far_le

open private Article169.F18.cut_iff from Article169.F18

def region (N : ℕ) := A77N08.region N 0.222
def ordered (N : ℕ) := ∑ z ∈ region N, pay N z.2 * BP03.orderedActual N z
def orderedRows (N : ℕ) := (region N).biUnion (BP03.orderedHits N)

private theorem ordered_surv (hh : p ∈ BP03.orderedHits N z) : p ∈ V20.survivors N :=
  (mem_filter.mp (mem_filter.mp (mem_filter.mp hh).1).1).1

theorem ordered_shape (hz : z ∈ region N) (hh : p ∈ BP03.orderedHits N z) :
    countAt N p 0 = 1 ∧ (N-p).primeFactorsList.length = 3 := by
  obtain ⟨hf,hs⟩ := Article169.BP03.shape (mem_filter.mp (mem_filter.mp hz).1).1 hh
  change (start N p).card = 1 ∧ _
  rw [hs,card_singleton,hf]
  exact ⟨rfl,rfl⟩

theorem disjoint (N : ℕ) : Disjoint (orderedRows N) (Balance78.rows N) := by
  refine disjoint_left.mpr fun p hp h => ?_
  obtain ⟨z,hz,hh⟩ := mem_biUnion.mp hp
  have h1 := (ordered_shape hz hh).1
  have h0 := (mem_filter.mp (mem_filter.mp h).1).2
  omega

private theorem large_level (hn : threshold ≤ N) (hq : q ∈ G19.late N)
    (h : 0.222 ≤ V04.size N q) : level N q ∈ Ico 11 16 := by
  have ht := (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
    (F18.mem_late.mp (mem_filter.mp hq).1).2.2
  refine mem_Ico.mpr ⟨?_,ht⟩
  by_contra! hu
  have hc : ∀ i ∈ range 11, edges.getD (i+1) 0 ≤ 0.21975 := by decide +kernel
  have hd := (Rat.cast_le (K:=ℝ)).mpr (hc _ (mem_range.mpr hu))
  push_cast at hd
  have he := (Article169.Next75A18.limits hn ht (mem_filter.mpr ⟨hq,rfl⟩)).2
  unfold Range52.edge at he
  linarith only [he,hd,h]

theorem offset (hn : threshold ≤ N) (hz : z ∈ region N) (hh : p ∈ BP03.orderedHits N z) :
    pay N z.2 ≤ reserve N p := by
  have h1 := (ordered_shape hz hh).1
  have hs := ordered_surv hh
  by_cases ht : 0 < pay N z.2
  · have hx := (mem_filter.mp (mem_filter.mp hz).1).1
    have hu := V04.mem_band.mp (mem_product.mp (mem_filter.mp hx).1).2
    have hp := (mem_filter.mp hu.1).2
    have hl := le_of_not_gt (mem_filter.mp hz).2.1
    have hq : z.2 ∈ G19.late N := by
      refine mem_filter.mpr ⟨F18.mem_late.mpr ⟨hp,?_,(BG01.pay_pos_iff hn).mp ht⟩,hu.2.1⟩
      exact (Article169.F18.cut_iff (above hn) hp ordinary).mpr
        (le_trans (by norm_num [ordinary]) hl)
    have hd := (mem_filter.mp (mem_filter.mp (mem_filter.mp hh).1).1).2
    rw [modulus,prod_pair (mem_filter.mp hx).2] at hd
    refine le_trans ?_ (far_le hn hs (by omega))
    refine le_trans ?_ (single_le_sum (f:=mass N p)
      (fun _ _ => sum_nonneg fun _ _ => BG01.pay_nonneg _ _) (large_level hn hq hl))
    exact single_le_sum (f:=pay N) (fun _ _ => BG01.pay_nonneg _ _)
      (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,rfl⟩,dvd_trans (dvd_mul_left _ _) hd⟩)
  exact (le_of_not_gt ht).trans (reserve_nn hn hs)

theorem ordered_le (hn : threshold ≤ N) :
    ordered N ≤ ∑ p ∈ V20.survivors N, reserve N p := by
  have eq : ordered N = ∑ p ∈ V20.survivors N, ∑ z ∈ region N,
      if p ∈ BP03.orderedHits N z then pay N z.2 else 0 := by
    rw [ordered,sum_comm (s := V20.survivors N)]
    refine sum_congr rfl fun z _ => ?_
    have hs : BP03.orderedHits N z ⊆ V20.survivors N := fun _ h => ordered_surv h
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [eq]
  refine sum_le_sum fun p hp => ?_
  by_cases ho : ∃ z ∈ region N, p ∈ BP03.orderedHits N z
  · obtain ⟨z,hz,hh⟩ := ho
    rw [sum_eq_single_of_mem _ hz,ite_eq_left hh]
    · exact offset hn hz hh
    exact fun y hy hne => ite_eq_right fun h =>
      hne (Article169.R70A01.unique (mem_filter.mp hy).1 h (mem_filter.mp hz).1 hh)
  rw [sum_eq_zero fun z hz => ite_eq_right fun h => ho ⟨z,hz,h⟩]
  exact reserve_nn hn hp

#print axioms ordered_le

/-- On the low end of the ordered region there is even positive change
after reimbursing the entire old residue, uniformly in the anchor. -/
theorem clear (hz : z ∈ region N) (hl : V04.size N z.2 ≤ 0.223) :
    Panel74.residue N z + 0.0012 ≤ (500/89) * pay N z.2 := by
  obtain ⟨ha,hb⟩ := BM19.band_size
    (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).1).1
  unfold ordinary at ha
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith only [ha]
  have hq : V04.size N z.2 ≤ 0.2945 := by linarith only [hl]
  have hx : 0.0715 ≤ pay N z.2 := by
    unfold pay y
    linarith only [hl,le_max_right (0:ℝ) (0.2945 - V04.size N z.2)]
  have hf : Panel74.residue N z ≤ (0.178 + 0.105 - 0.0715 - 0.2945/3) / (0.178+0.105) := by
    unfold Panel74.residue R70A01.fee R70A04.price R70A04.share R66A12.high BN11.price
    rw [max_eq_left (sub_nonpos.mpr hq),max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),
      sub_zero,← sub_div]
    refine max_le (by norm_num) ((div_le_iff₀ hd).mpr ?_)
    linarith only [hb,hx]
  linarith only [hf,hx]

open private Article169.Clip76.paid from Union76

private theorem signed_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    Exact78.term N p + returned N p + 0.178 * (if p ∈ Band59.short N then (1:ℝ) else 0) ≤
      0.178 * (if p ∈ Article169.Exact78.good N then (1:ℝ) else 0) +
      0.178 * (if p ∈ Article169.Exact78.high N then (1:ℝ) else 0) +
      0.178 * (if p ∈ Article169.Exact78.rest N then (1:ℝ) else 0) +
      (if p ∈ Unified77.free N then Exact78.raw N p else 0) := by
  by_cases hz : countAt N p 0 = 0
  · simpa only [returned,ite_eq_left hz,add_zero] using Article169.Exact78.row hn hp
  have hf : p ∉ Unified77.free N := fun h => hz (mem_filter.mp h).2
  rw [returned,ite_eq_right hz,add_neg_cancel,zero_add,ite_eq_right hf,add_zero]
  by_cases hs : p ∈ Band59.short N
  · have hg : p ∈ Article169.Exact78.good N := Article169.Clip76.paid hn hs
    rw [ite_eq_left hs,ite_eq_left hg]
    split_ifs <;> norm_num
  rw [ite_eq_right hs]
  split_ifs <;> norm_num

def earned (N : ℕ) := ∑ p ∈ V20.survivors N, pairRow N p
def saved (N : ℕ) := (∑ p ∈ V20.survivors N, reserve N p) - ordered N

theorem saved_nn (hn : threshold ≤ N) : 0 ≤ saved N := sub_nonneg.mpr (ordered_le hn)

theorem book (hn : threshold ≤ N) :
    Exact78.total N + earned N + extra N + ordered N + saved N + 0.178 * (Band59.short N).card ≤
      0.178 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ) + 2 * (H N / 10^150)) + Exact78.signed N := by
  have hs : Band59.short N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have h := sum_le_sum (fun _ hp => signed_row hn hp)
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs] at h
  have hh := (Article169.Exact78.upper (N:=N) (Article169.Exact78.high N)).trans
    (Nat.cast_le.mpr (BG05.high_count N))
  have hg : (∑ p ∈ V20.survivors N, if p ∈ Article169.Exact78.good N then (1:ℝ) else 0) ≤
      (D b170 N:ℝ) := Article169.Exact78.upper _
  have hr := (Article169.Exact78.upper (N:=N) (Article169.Exact78.rest N)).trans (BN09.exceptional_card hn)
  have hu : (∑ p ∈ V20.survivors N, if p ∈ Unified77.free N then Exact78.raw N p else 0) =
      Exact78.signed N := by
    have ht : Unified77.free N ⊆ V20.survivors N := fun _ hp =>
      (mem_inter.mp (Support77.clean hn hp)).1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
    rfl
  unfold Exact78.total earned extra saved reserve
  rw [sum_sub_distrib,sum_sub_distrib]
  linarith only [h,hh,hg,hr,hu]

#print axioms clear
#print axioms book

section Pair
open GoldbachBelowTwo.Sieve
open private Article169.R66A14.chord Article169.R66A14.vertex Article169.R66A14.certified
  Article169.R66A14.ap Article169.R66A14.ps Article169.R66A14.level
  Article169.R66A14.pairsAt Article169.R66A14.lossAt from R66A14
open private Article169.BQ11.product_eq Article169.BQ11.orientation from Route60.Q11
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BN15.moment Article169.BN15.edge Article169.BN15.lower_moment from Route58.N15
attribute [local irreducible] Mertens52.eps

private theorem line {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.0425) :
    0.0219 + 13.08 * x ≤ buchstabf cBuchstab (2.01246201 + x*11.49) - 1/10^10 := by
  refine Article169.R66A14.chord (by norm_num) (by norm_num) hx hu
    (fun z => 0.0219 + 13.08 * z) (by ring) ?_
  intro z hz
  have h0 : Article169.R66A14.certified 2.01246201 0.0219 := by
    unfold Article169.R66A14.certified
    decide +kernel
  have h1 : Article169.R66A14.certified 2.50078701 0.5778 := by
    unfold Article169.R66A14.certified
    decide +kernel
  rcases hz with rfl|rfl
  · convert Article169.R66A14.vertex h0 using 1 <;> norm_num
  · convert Article169.R66A14.vertex h1 using 1 <;> norm_num

private def factor (N p q : ℕ) :=
  0.0219 + 13.08 * ((0.105 - V04.size N p) + (0.21975 - V04.size N q))

private theorem point (hn : threshold ≤ N) (he : Even N) (hi : i ∈ block)
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N i) :
    BE11.base N * Z13.a q * (factor N p q * Z13.a p) ≤
      actual N (p,q) + BG08.loss N (BE07.radius N) {p,q} := by
  have hne : p ≠ q := by
    intro h
    subst q
    have h0 := (mem_filter.mp hp).2
    have h1 := (mem_filter.mp hq).2
    have := indices hi
    omega
  have hN : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hm : (N:ℝ)^(V04.size N p + V04.size N q) = modulus {p,q} := by
    rw [Real.rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      modulus,prod_pair hne,Nat.cast_mul]
  obtain ⟨hl,hu⟩ := BM19.band_size hp
  unfold ordinary at hl
  obtain ⟨hl',hu'⟩ := span hn hi hq
  let x := (0.105 - V04.size N p) + (0.21975 - V04.size N q)
  have hx : 0 ≤ x := by unfold x; linarith only [hu,hu']
  have hb : x ≤ 0.0425 := by unfold x; linarith only [hl,hl']
  have hf := line hx hb
  have hd := (Article169.R66A14.level hn hm (s:=2.01246201 + x*11.49)
    (by unfold x; ring) (by linarith only [hx])).2
  have hh := hf.trans (sub_le_sub le_rfl Article169.BP08.eps_le)
  rw [← hd] at hh
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht,Y05.rho,prod_pair hne]
  have hbase : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hbase)
    (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
  refine le_trans (b:=Ideal53.price false N (modulus {p,q}) ordinary
    (BE07.radius N {p,q}) (T09.X N)) ?_ ?_
  · refine le_trans (le_of_eq ?_) (hh'.trans_eq ?_)
    · unfold factor x; ring
    rw [← hv]
    simp only [BE11.base,Ideal53.price,Kernel53.factor,Bool.false_eq_true,ite_false]
    ring
  have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

private def wt (N i : ℕ) := ∑ r ∈ J12a.band N i, Z13.a r
private def moment (N i : ℕ) (a : ℝ) := ∑ r ∈ J12a.band N i, (a - V04.size N r)*Z13.a r

private theorem axes (hn : threshold ≤ N) :
    0.187682162 ≤ wt N 0 ∧ 0.00173882892 ≤ moment N 0 0.105 ∧
    0.117889692 ≤ ∑ i ∈ block, wt N i ∧
    0.00146875981 ≤ ∑ i ∈ block, moment N i 0.21975 := by
  have w (i : ℕ) (hi : i < 16) : (BL09.width i : ℝ) - 2/10^9 ≤ wt N i := BD11.band_numeric hn hi
  have m (i : ℕ) (hi : i < 16) (a : ℚ) (ha : 0 ≤ a) :
      (Article169.BN15.moment i a : ℝ) ≤ moment N i a :=
    Article169.BN15.lower_moment hn hi ha
  have w0 := w 0 (by decide)
  have m0 := m 0 (by decide) 0.105 (by norm_num)
  have w1 := sum_le_sum (s:=block) fun i hi => w i (by have := indices hi; omega)
  have m1 := sum_le_sum (s:=block) fun i hi => m i (by have := indices hi; omega)
    0.21975 (by norm_num)
  have wc : (0.117889692:ℚ) ≤ ∑ i ∈ block, (BL09.width i - 2/10^9) := by decide +kernel
  have mc : (0.00146875981:ℚ) ≤ ∑ i ∈ block, Article169.BN15.moment i 0.21975 := by decide +kernel
  have ww := (Rat.cast_le (K:=ℝ)).mpr wc
  have mm := (Rat.cast_le (K:=ℝ)).mpr mc
  push_cast at ww mm m1 m0
  refine ⟨?_,?_,ww.trans w1,mm.trans m1⟩
  · norm_num [BL09.width,List.getD] at w0 ⊢; exact w0
  · exact le_trans (by norm_num [Article169.BN15.moment,Article169.BN15.edge,BL09.width,
      edges,List.getD]) m0

#print axioms point
#print axioms axes

private theorem integrated (hn : threshold ≤ N) :
    0.00677145714399 ≤ ∑ i ∈ block, ∑ q ∈ J12a.band N i, ∑ p ∈ J12a.band N 0,
      Z13.a q * (factor N p q * Z13.a p) := by
  have eq : (∑ i ∈ block, ∑ q ∈ J12a.band N i, ∑ p ∈ J12a.band N 0,
      Z13.a q * (factor N p q * Z13.a p)) =
        0.0219 * (wt N 0 * ∑ i ∈ block, wt N i) +
        13.08 * (moment N 0 0.105 * ∑ i ∈ block, wt N i) +
        13.08 * (wt N 0 * ∑ i ∈ block, moment N i 0.21975) := by
    simp only [moment,wt,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
    unfold factor
    ring
  rw [eq]
  obtain ⟨ha,hb,hc,hd⟩ := axes hn
  have h0 := (show (0:ℝ) ≤ 0.187682162 by norm_num).trans ha
  have h1 := (show (0:ℝ) ≤ 0.00173882892 by norm_num).trans hb
  linarith only [mul_le_mul ha hc (by norm_num) h0,mul_le_mul hb hc (by norm_num) h1,
    mul_le_mul ha hd (by norm_num) h0]

def keys (N : ℕ) := block.biUnion (bag N)
def debit (N : ℕ) := ∑ t ∈ keys N, BG08.loss N (BE07.radius N) t

theorem debit_nn (N : ℕ) : 0 ≤ debit N := sum_nonneg fun _ _ => abs_nonneg _

private theorem pack_debit (N : ℕ) :
    debit N = ∑ i ∈ block, ∑ q ∈ J12a.band N i, Article169.R66A14.lossAt N q := by
  have hd : (↑block : Set ℕ).PairwiseDisjoint (bag N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j hj ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,he⟩ := mem_image.mp hb
    have hj' := indices hj
    have hxy := Article169.BQ11.orientation (by omega : 1 ≤ j) hx hy he.symm
    subst y
    exact (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).2).2.symm.trans
      (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).2).2
  rw [debit,keys,sum_biUnion hd]
  refine sum_congr rfl fun i hi => ?_
  have hl := indices hi
  rw [bag,sum_image (fun _ hx _ hy h => Article169.BQ11.orientation (by omega : 1 ≤ i) hx hy h),
    Article169.BQ11.product_eq N (by omega : 1 ≤ i),sum_product,sum_comm]
  rfl

theorem pack_earned (N : ℕ) :
    earned N = (0.07475/3) * ∑ i ∈ block, ∑ q ∈ J12a.band N i, Article169.R66A14.pairsAt N q := by
  have h (i : ℕ) (hi : i ∈ block) (q : ℕ) (hq : q ∈ J12a.band N i) :
      Article169.R66A14.pairsAt N q = ∑ p ∈ V20.survivors N,
        if q ∣ N-p then (countAt N p 0 : ℝ) else 0 := by
    have hr (r : ℕ) (hr : r ∈ J12a.band N 0) : (r,q) ∈ pairs N i := by
      rw [Article169.BQ11.product_eq N (by have := indices hi; omega)]
      exact mem_product.mpr ⟨hr,hq⟩
    rw [Article169.R66A14.pairsAt,sum_congr rfl (fun r hr' => BM13.actual_of_pair (hr r hr')),sum_comm]
    refine sum_congr rfl fun p _ => ?_
    by_cases hd : q ∣ N-p <;> simp [hd,countAt]
  rw [earned]
  simp only [pairRow,mid,mul_assoc,← mul_sum]
  congr 1
  rw [sum_congr rfl (fun i hi => sum_congr rfl (fun q hq => h i hi q hq))]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=J12a.band N i)]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem earned_lower (hn : threshold ≤ N) (he : Even N) :
    0.00217691024206 * (H N + 0.999999999999 * (H N / Real.log N)) ≤
      earned N + (0.07475/3) * debit N := by
  have hs := sum_le_sum (s:=block) fun i hi => sum_le_sum (s:=J12a.band N i) fun q hq =>
    sum_le_sum (s:=J12a.band N 0) fun p hp => point hn he hi hp hq
  simp only [sum_add_distrib,mul_assoc,← mul_sum] at hs
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hm := mul_le_mul_of_nonneg_left (integrated hn) hb
  have hu := R71A08.base_tight hn he
  change _ ≤ BE11.base N at hu
  have hp := P13.hpos (above hn)
  rw [pack_earned,pack_debit]
  unfold Article169.R66A14.lossAt Article169.R66A14.pairsAt
  simp only [← mul_sum] at hm
  linarith only [hm,hs,hu,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms earned_lower
end Pair

section Shared
open private Article169.A77N16.shared Article169.A77N16.loss Article169.A77N16.exact0
  Article169.A77N16.shared_nn Article169.A77N16.separated Article169.A77N16.separate0
  Article169.A77N16.join Article169.A77N16.Good Article169.A77N16.good3
  Article169.A77N16.early_good from A77N16
open private Article169.A76N13.family Article169.A76N13.valid from A76N13
open private Article169.Dual69.early from Dual69
open private Article169.R71A12.family Article169.R71A12.subset from R71A12
open private Article169.BQ14.apart from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13

private theorem keys_good (hn : threshold ≤ N) : Article169.A77N16.Good N (keys N) := by
  constructor
  · intro t ht
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
    have := indices hi
    exact ⟨[0,i],BM06.eligible hn (by omega : i < 16) ht⟩
  intro t ht
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
  have := indices hi
  exact BM15.support hn (by omega : i < 16) ht

def tripleKeys (N : ℕ) :=
  Article169.R71A12.family N ∪ Article169.A76N13.family N 3 ∪ Article169.A76N13.family N 4 ∪
    Article169.A76N13.family N 5 ∪ Triple67.window N

theorem apart (N : ℕ) : Disjoint (tripleKeys N) (keys N) := by
  have hc (i : ℕ) (hi : i ≠ 0) (t : Finset ℕ) (ht : t ∈ Article169.A76N13.family N i) :
      t.card = 3 := by
    obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    have hq' : q ∉ u := fun h => (disjoint_left.mp (Article169.BQ13.bands_disjoint hi) hq) (hs h)
    change (insert q u).card = 3
    rw [card_insert_of_notMem hq',hc]
  refine disjoint_left.mpr fun t ht hk => ?_
  have h3 : t.card = 3 := by
    simp only [tripleKeys,mem_union] at ht
    rcases ht with (((ha|ha)|ha)|ha)|ha
    · exact (mem_powersetCard.mp (Article169.R71A12.subset N ha)).2
    · exact hc 3 (by decide) _ ha
    · exact hc 4 (by decide) _ ha
    · exact hc 5 (by decide) _ ha
    exact (mem_powersetCard.mp (Article169.Dual69.early ha)).2
  obtain ⟨i,_,hk⟩ := mem_biUnion.mp hk
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  have h2 : ({x.1,x.2} : Finset ℕ).card = 2 :=
    card_eq_two.mpr ⟨_,_,(mem_filter.mp hx).2,rfl⟩
  exact (by decide : (2:ℕ) ≠ 3) (h2.symm.trans h3)

/-- Enlarge the A78N15 lower-sieve family by all three pair bands,
at no increase to the original error coefficient. -/
theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    Article169.A77N16.shared N + Article169.A77N16.loss N (Triple67.window N) + debit N ≤ 1.00000000000001 * totalErr N := by
  have hd (i : ℕ) (hi : 3 ≤ i) : Disjoint (Article169.R71A12.family N)
      (Article169.A76N13.family N i) := by
    refine Article169.A77N16.separated (Article169.BQ14.apart N).symm ?_
    refine disjoint_left.mpr fun q h g => ?_
    have hx := (mem_filter.mp (mem_sdiff.mp h).1).2
    have hy := (mem_filter.mp g).2
    omega
  have hh (i j : ℕ) (hi : i ≠ 0) (h : i ≠ j) : Disjoint (Article169.A76N13.family N i)
      (Article169.A76N13.family N j) :=
    Article169.A77N16.separated (Article169.BQ13.bands_disjoint hi) (Article169.BQ13.bands_disjoint h)
  have hz (i : ℕ) (hi : i ≠ 0) : Disjoint (Article169.A76N13.family N i) (Triple67.window N) :=
    Article169.A77N16.separate0 (Article169.BQ13.bands_disjoint hi)
  have hz' : Disjoint (Article169.R71A12.family N) (Triple67.window N) :=
    Article169.A77N16.separate0 (Article169.BQ14.apart N).symm
  have d4 := disjoint_union_left.mpr ⟨hd 4 (by decide),hh 3 4 (by decide) (by decide)⟩
  have d5 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hd 5 (by decide),hh 3 5 (by decide) (by decide)⟩,hh 4 5 (by decide) (by decide)⟩
  have d0 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hz',hz 3 (by decide)⟩,hz 4 (by decide)⟩,hz 5 (by decide)⟩
  have h4 : Article169.A77N16.Good N (Article169.A76N13.family N 4) := Article169.A76N13.valid hn (Or.inl rfl)
  have h5 : Article169.A77N16.Good N (Article169.A76N13.family N 5) := Article169.A76N13.valid hn (Or.inr rfl)
  have h0 : Article169.A77N16.Good N (Triple67.window N) := Article169.A77N16.early_good hn (fun _ h => Article169.Dual69.early h)
  have h := Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.early_good hn (Article169.R71A12.subset N)) (Article169.A77N16.good3 hn)) h4) h5) h0
  have ha := apart N
  unfold tripleKeys at ha
  unfold Article169.A77N16.shared Article169.A77N16.loss debit
  rw [← sum_union (hd 3 (by decide)),← sum_union d4,← sum_union d5,← sum_union d0,← sum_union ha,
    show (1.00000000000001:ℝ) = 1 + 0.00000000000001 by norm_num]
  have hall := Article169.A77N16.join h (keys_good hn)
  refine BM17.mixed_abs_sum (D := BE07.radius N) hn hall.1 hall.2 false (by norm_num) ?_
  intro t _
  have hv := (T10.density_le hn he (le_refl ordinary)).trans
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
      (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
  exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
    ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))

#print axioms joint_error
end Shared

open private Article169.A77N16.exact0 from A77N16
open private Article169.A78N16.raw from A78N16
open private Article169.A77N04.tail_nn from A77N04

def bonus (N : ℕ) :=
  (500/89) * (ordered N + saved N + extra N) + (2 - (500/89)*(0.07475/3)) * debit N

theorem ordered_nn (N : ℕ) : 0 ≤ ordered N := sum_nonneg fun _ _ =>
  mul_nonneg (BG01.pay_nonneg _ _) (Nat.cast_nonneg _)

theorem bonus_leaves (hn : threshold ≤ N) : (500/89) * ordered N ≤ bonus N := by
  unfold bonus
  linarith only [saved_nn hn,debit_nn N,extra_nn hn]

theorem bonus_nn (hn : threshold ≤ N) : 0 ≤ bonus N :=
  le_trans (mul_nonneg (by norm_num) (ordered_nn N)) (bonus_leaves hn)

/-- Same cost, credit and error coefficient as Window78.combined. -/
theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.44051098013439340 * H N + 6.17791937828284720 * (H N / Real.log N) -
      29.983 * totalErr N - Window78.cost N + Window78.credit N + bonus N -
        (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold Window78.cost Window78.credit Window78.shortCredit A78N16.saved bonus
  linarith only [Net78.lower hn he,book hn,Balance78.separate hn,Cover78.upper hn he,
    Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,joint_error hn he,
    earned_lower hn he,A78N03.pair_price hn he,ht,Article169.A77N04.tail_nn N,hp,
    R70A12.marked_le N,Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.18707257144902409 * H N + 6.17791937828284720 * (H N / Real.log N) -
      29.983 * totalErr N - Window78.cost N + Window78.credit N + bonus N +
      A78N09.credit N - A78N09.net N < (D b170 N:ℝ) := by
  linarith only [combined hn he,A78N09.optimized hn he,P13.hpos (above hn)]

open Filter

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.18707257144902409 * H N + 6.17791937828284720 * (H N / Real.log N) -
      Window78.cost N + Window78.credit N + bonus N + A78N19.improvement N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A78N19.sharp]
    with N hn hb ho he
  linarith only [combined hn he,ho he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms combined
#print axioms effective
#print axioms eventual
#print axioms bonus_nn

section Weighted

open private Article169.R66A14.ap Article169.R66A14.pairsAt Article169.R66A14.lossAt from R66A14
open private Article169.BQ11.product_eq from Route60.Q11

private theorem wt_bound (hn : threshold ≤ N) :
    0.012458 * (∑ i ∈ block, wt N i) ≤ ∑ i ∈ block, moment N i 0.21975 := by
  have h : ∑ i ∈ block, wt N i ≤ ∑ i ∈ block, (BL09.width i:ℝ) :=
    sum_le_sum fun i hi => BL09.band_numeric hn (by have := indices hi; omega)
  have hq : (∑ i ∈ block, BL09.width i) ≤ (0.117889698:ℚ) := by decide +kernel
  have hh := (Rat.cast_le (K:=ℝ)).mpr hq
  push_cast at hh
  linarith only [h,hh,(axes hn).2.2.2]

private theorem weighted_integral (hn : threshold ≤ N) :
    0.000084361230697 ≤ ∑ i ∈ block, ∑ q ∈ J12a.band N i, ∑ p ∈ J12a.band N 0,
      dist N q * (Z13.a q * (factor N p q * Z13.a p)) := by
  let t : ℝ := 0.012458
  refine le_trans (b:=(0.0219 + 2*13.08*t) *
    (wt N 0 * ∑ i ∈ block, moment N i 0.21975) -
    13.08*t^2 * (wt N 0 * ∑ i ∈ block, wt N i) +
    13.08 * (moment N 0 0.105 * ∑ i ∈ block, moment N i 0.21975)) ?_ ?_
  · obtain ⟨ha,hb,_,hd⟩ := axes hn
    have h0 := (show (0:ℝ) ≤ 0.187682162 by norm_num).trans ha
    have h1 := (show (0:ℝ) ≤ 0.00173882892 by norm_num).trans hb
    unfold t
    linarith only [mul_le_mul ha hd (by norm_num) h0,mul_le_mul hb hd (by norm_num) h1,
      mul_le_mul_of_nonneg_left (wt_bound hn) h0]
  simp only [moment,wt,mul_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun q hq => sum_le_sum fun p hp => ?_
  have hs := mul_nonneg (sq_nonneg (0.21975 - V04.size N q - t))
    (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
  unfold dist factor
  linarith only [hs]

private theorem extra_eq (N : ℕ) :
    4 * extra N = ∑ i ∈ block, ∑ q ∈ J12a.band N i, dist N q * Article169.R66A14.pairsAt N q := by
  have h (i : ℕ) (hi : i ∈ block) (q : ℕ) (hq : q ∈ J12a.band N i) :
      dist N q * Article169.R66A14.pairsAt N q = ∑ p ∈ V20.survivors N,
        if q ∣ N-p then (countAt N p 0 : ℝ) * dist N q else 0 := by
    have hr (r : ℕ) (hr : r ∈ J12a.band N 0) : (r,q) ∈ pairs N i := by
      rw [Article169.BQ11.product_eq N (by have := indices hi; omega)]
      exact mem_product.mpr ⟨hr,hq⟩
    rw [Article169.R66A14.pairsAt,sum_congr rfl (fun r hr' => BM13.actual_of_pair (hr r hr')),
      sum_comm,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hd : q ∣ N-p <;> simp [hd,countAt,mul_comm]
  have hx : 4 * extra N = ∑ p ∈ V20.survivors N, (countAt N p 0:ℝ) * inside N p := by
    rw [extra,mul_sum]
    exact sum_congr rfl fun p _ => by unfold localGain; ring
  rw [hx,sum_congr rfl (fun i hi => sum_congr rfl (fun q hq => h i hi q hq))]
  simp only [inside,mul_sum,sum_filter,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem extra_lower (hn : threshold ≤ N) (he : Even N) :
    0.00027211429778 * (H N + 0.999999999999 * (H N / Real.log N)) ≤
      extra N + (0.0244375/4) * debit N := by
  have hs (i : ℕ) (hi : i ∈ block) (q : ℕ) (hq : q ∈ J12a.band N i) (p : ℕ)
      (hp : p ∈ J12a.band N 0) :
      BE11.base N * (dist N q * (Z13.a q * (factor N p q * Z13.a p))) ≤
        dist N q * actual N (p,q) + 0.0244375 * BG08.loss N (BE07.radius N) {p,q} := by
    have hd : 0 ≤ dist N q := sub_nonneg.mpr (span hn hi hq).2.le
    have hu : dist N q ≤ 0.0244375 := by unfold dist; linarith only [(span hn hi hq).1]
    have hl : 0 ≤ BG08.loss N (BE07.radius N) {p,q} := abs_nonneg _
    linarith only [mul_le_mul_of_nonneg_left (point hn he hi hp hq) hd,
      mul_le_mul_of_nonneg_right hu hl]
  have h := sum_le_sum fun i hi => sum_le_sum fun q hq => sum_le_sum (hs i hi q hq)
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hm := mul_le_mul_of_nonneg_left (weighted_integral hn) hb
  have hu := R71A08.base_tight hn he
  change _ ≤ BE11.base N at hu
  have hp := P13.hpos (above hn)
  have heq := extra_eq N
  have hd := pack_debit N
  unfold Article169.R66A14.lossAt at hd
  unfold Article169.R66A14.pairsAt at heq
  simp only [sum_add_distrib,← mul_sum] at h hm heq
  linarith only [h,hm,hu,hp,hd,heq,div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms extra_lower
end Weighted

/-- Keep the old Window78 cost intact. Both new pair moments were
integrated before taking the remaining credit. -/
def credit (N : ℕ) :=
  (500/89) * (ordered N + saved N) + (2 - (500/89)*(0.07475/3 + 0.0244375/4)) * debit N

theorem credit_leaves (hn : threshold ≤ N) : (500/89) * ordered N ≤ credit N := by
  unfold credit
  linarith only [saved_nn hn,debit_nn N]

theorem credit_nn (hn : threshold ≤ N) : 0 ≤ credit N :=
  le_trans (mul_nonneg (by norm_num) (ordered_nn N)) (credit_leaves hn)

theorem count (hn : threshold ≤ N) (he : Even N) :
    5.44203971214439340 * H N + 6.17944811029284567 * (H N / Real.log N) -
      29.983 * totalErr N - Window78.cost N + Window78.credit N + credit N -
        (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := combined hn he
  have hp := P13.hpos (above hn)
  unfold bonus at h
  unfold credit
  linarith only [h,extra_lower hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem window (hn : threshold ≤ N) (he : Even N) :
    0.18860130345902409 * H N + 6.17944811029284567 * (H N / Real.log N) -
      29.983 * totalErr N - Window78.cost N + Window78.credit N + credit N +
      A78N09.credit N - A78N09.net N < (D b170 N:ℝ) := by
  linarith only [count hn he,A78N09.optimized hn he,P13.hpos (above hn)]

theorem sharp : ∀ᶠ N : ℕ in atTop, Even N →
    0.18860130345902409 * H N + 6.17944811029284567 * (H N / Real.log N) -
      Window78.cost N + Window78.credit N + credit N + A78N19.improvement N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A78N19.sharp]
    with N hn hb ho he
  linarith only [count hn he,ho he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms credit_nn
#print axioms count
#print axioms window
#print axioms sharp

/-! Remove the whole low slice, and count the remaining ordered and
positive rows only once. Retain the exact debit through level 15. -/
def signedPrice (N : ℕ) (z : ℕ × ℕ) := Panel74.residue N z - (500/89) * pay N z.2

def kept (N : ℕ) := (region N).filter fun z => 0 < signedPrice N z
def cut (N : ℕ) := (region N).filter fun z => ¬ 0 < signedPrice N z
def marked (N : ℕ) := (kept N).biUnion (BP03.orderedHits N)
def support (N : ℕ) := marked N ∪ Balance78.rows N

theorem distinct (N : ℕ) : Disjoint (marked N) (Balance78.rows N) := by
  refine (disjoint N).mono_left ?_
  intro p hp
  obtain ⟨z,hz,hh⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨z,(mem_filter.mp hz).1,hh⟩

theorem support_card (N : ℕ) :
    ((support N).card:ℝ) =
      (∑ z ∈ kept N, BP03.orderedActual N z) + ((Balance78.rows N).card:ℝ) := by
  have hd : (↑(kept N) : Set (ℕ × ℕ)).PairwiseDisjoint (BP03.orderedHits N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro x hx y hy ⟨p,hp⟩
    exact Article169.R70A01.unique (mem_filter.mp (mem_filter.mp hx).1).1 (mem_inter.mp hp).1
      (mem_filter.mp (mem_filter.mp hy).1).1 (mem_inter.mp hp).2
  rw [support,card_union_of_disjoint (distinct N),marked,card_biUnion hd,Nat.cast_add,Nat.cast_sum]
  rfl

theorem support_rank (hn : threshold ≤ N) (hp : p ∈ support N) :
    (N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4 := by
  rcases mem_union.mp hp with hm|hr
  · obtain ⟨z,hz,hh⟩ := mem_biUnion.mp hm
    exact Or.inl (ordered_shape (mem_filter.mp hz).1 hh).2
  exact (Cover78.geometry hn hr).2.2.2.1

def residual (N p : ℕ) := Balance78.fee N p + ∑ i ∈ Ico 3 16, mass N p i

theorem positive_identity (hn : threshold ≤ N) (hp : p ∈ Balance78.rows N) :
    Balance78.weight N p + residual N p = 0.178 := by
  obtain ⟨hf,_⟩ := mem_filter.mp hp
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hz := (mem_filter.mp hf).2
  have h0 : mass N p 0 = 0 := by
    have he : (J12a.band N 0).filter (fun q => q ∣ N-p) = ∅ := card_eq_zero.mp hz
    rw [mass,he,sum_empty]
  have hcost : (∑ i ∈ range 16, mass N p i) = Base57.cost N p := by
    rw [BG01.cost_eq hn hs]
    simp only [mass,J12a.band,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    have hl : level N q < 16 :=
      (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
        (F18.mem_late.mp (mem_filter.mp hq).1).2.2
    simp [hl]
  rw [← sum_range_add_sum_Ico (mass N p) (by decide : 3 ≤ 16)] at hcost
  simp only [sum_range_succ,sum_range_zero,zero_add,h0] at hcost
  have h1 : Exact78.side N p = mass N p 1 + mass N p 2 := Exact78.side_eq N p
  unfold Balance78.weight Exact78.raw score residual
  linarith only [hcost,h1]

theorem positive_total (hn : threshold ≤ N) :
    (500/89) * (Balance78.charge N + ∑ p ∈ Balance78.rows N, residual N p) =
    ((Balance78.rows N).card:ℝ) := by
  rw [Balance78.charge,← sum_add_distrib,
    sum_congr rfl (fun _ hp => positive_identity hn hp),sum_const,nsmul_eq_mul]
  ring
#print axioms support_card
#print axioms positive_total

theorem kept_above (hz : z ∈ kept N) : 0.223 < V04.size N z.2 := by
  obtain ⟨hr,hp⟩ := mem_filter.mp hz
  by_contra! h
  unfold signedPrice at hp
  linarith only [hp,clear hr h]

theorem kept_le_one (hz : z ∈ kept N) : signedPrice N z ≤ 1 := by
  have hp := (mem_filter.mp (mem_filter.mp hz).1).1
  have h := (R70A01.fee_bounds hp).2
  have hr := BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  unfold ordinary at hr
  have hn : 0 ≤ R70A04.price N z := div_nonneg (le_max_left _ _) (by linarith only [hr.1])
  have hs : Panel74.residue N z ≤ 1 := max_le (by norm_num) (by linarith only [h,hn])
  unfold signedPrice
  linarith only [hs,BG01.pay_nonneg N z.2]

def oldOrdered (N : ℕ) :=
  ∑ z ∈ region N, Panel74.residue N z * BP03.orderedActual N z
def change (N : ℕ) :=
  ∑ z ∈ cut N, (-signedPrice N z) * BP03.orderedActual N z
def markedSlack (N : ℕ) :=
  ∑ z ∈ kept N, (1 - signedPrice N z) * BP03.orderedActual N z

theorem change_lower (N : ℕ) :
    0.0012 * (∑ z ∈ region N with V04.size N z.2 ≤ 0.223, BP03.orderedActual N z) ≤
      change N := by
  have h : ((region N).filter fun z => V04.size N z.2 ≤ 0.223) ⊆ cut N := by
    intro z hz
    obtain ⟨hr,hl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hr,fun hp => hl.not_gt (kept_above (mem_filter.mpr ⟨hr,hp⟩))⟩
  unfold change
  rw [mul_sum]
  refine le_trans (sum_le_sum fun z hz => ?_)
    (sum_le_sum_of_subset_of_nonneg h fun z hz _ =>
      mul_nonneg (neg_nonneg.mpr (le_of_not_gt (mem_filter.mp hz).2)) (Nat.cast_nonneg _))
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold signedPrice
  linarith only [clear (mem_filter.mp hz).1 (mem_filter.mp hz).2]

theorem ordered_identity (N : ℕ) :
    oldOrdered N - (500/89) * ordered N + change N + markedSlack N =
      ∑ z ∈ kept N, BP03.orderedActual N z := by
  have he : oldOrdered N - (500/89) * ordered N =
      ∑ z ∈ region N, signedPrice N z * BP03.orderedActual N z := by
    simp only [oldOrdered,ordered,signedPrice,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
  rw [he,← sum_filter_add_sum_filter_not _ (fun z => 0 < signedPrice N z)]
  simp only [markedSlack,change,kept,cut,sub_mul,one_mul,sum_sub_distrib,neg_mul,sum_neg_distrib]
  ring

/-- Everything in Pair77.rest other than the region. -/
def outside (N : ℕ) :=
  A77N08.outside N 0.222 - Rank75.credit N - 0.10597 * Next75A15.singlePairs N -
    Next75A01.missed N 0.1345 - A76N11.missed N true - B76N03.missed N -
    B76N08.missed N - A77N08.missed N 0.222 -
    max 0 (A77N03.Left.base N - 0.076584186333421 * H N) - (409/566) * B76N08.error N

theorem old_split (N : ℕ) : Pair77.rest N = outside N + oldOrdered N := by
  unfold Pair77.rest A77N08.remaining outside oldOrdered region
  ring

def deductions (N : ℕ) :=
  change N + markedSlack N +
  (500/89) * ((∑ p ∈ Balance78.rows N, residual N p) + Balance78.rebate N + saved N) +
  (2 - (500/89)*(0.07475/3 + 0.0244375/4)) * debit N

theorem deductions_lower (hn : threshold ≤ N) :
    0.0012 * (∑ z ∈ region N with V04.size N z.2 ≤ 0.223, BP03.orderedActual N z) +
      (500/89) * Balance78.rebate N ≤ deductions N := by
  have hm : 0 ≤ markedSlack N := sum_nonneg fun z hz =>
    mul_nonneg (sub_nonneg.mpr (kept_le_one hz)) (Nat.cast_nonneg _)
  have hr : 0 ≤ ∑ p ∈ Balance78.rows N, residual N p :=
    sum_nonneg fun p _ => add_nonneg (by unfold Balance78.fee; positivity)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => BG01.pay_nonneg _ _)
  unfold deductions
  linarith only [change_lower N,hm,hr,debit_nn N,saved_nn hn]

theorem cost_identity (hn : threshold ≤ N) :
    Window78.cost N - credit N = outside N + ((support N).card:ℝ) - deductions N := by
  rw [Window78.cost,old_split,support_card]
  unfold deductions credit
  linarith only [ordered_identity N,positive_total hn]

theorem cost_upper (hn : threshold ≤ N) :
    Window78.cost N - credit N ≤ outside N + ((support N).card:ℝ) -
      0.0012 * (∑ z ∈ region N with V04.size N z.2 ≤ 0.223, BP03.orderedActual N z) -
        (500/89) * Balance78.rebate N := by
  linarith only [cost_identity hn,deductions_lower hn]

theorem support_count (hn : threshold ≤ N) (he : Even N) :
    0.18860130345902409 * H N + 6.17944811029284567 * (H N / Real.log N) -
      29.983 * totalErr N - outside N + deductions N + Window78.credit N +
      A78N09.credit N - A78N09.net N <
        (D b170 N:ℝ) + ((support N).card:ℝ) := by
  linarith only [window hn he,cost_identity hn]

#print axioms distinct
#print axioms support_rank
#print axioms kept_above
#print axioms cost_identity
#print axioms cost_upper
#print axioms support_count
end Article169.A79N20
