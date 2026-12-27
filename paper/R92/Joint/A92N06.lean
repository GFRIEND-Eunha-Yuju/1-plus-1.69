import Close91

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A92N06
open Finset Real Sift Charge55
open A90N18 (Y M)
open A90N09.Coupled (pairWave)
variable {N : ℕ}

open private Article169.A77N17.rectangle Article169.A77N17.rate Article169.A77N17.pair
  Article169.A77N17.pairMass Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new04 Article169.A77N17.new05 Article169.A77N17.new06
  Article169.A77N17.new07 from A77N17
open private Article169.A81N17.mix08 Article169.A81N17.mix09 Article169.A81N17.mix010 from A81N17
open private Article169.A78N06.block_cross from A78N06
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.base_pos from Next75A17
open private Article169.A80N17.cellErr Article169.A80N17.expanded from A80N17
open private Article169.A77N06.grid Article169.A77N06.fibers from A77N06
open private Article169.B76N06.cross_eq from B76N06
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.acts from Route60.Q16
open private Article169.R66A14.x0 Article169.R66A14.X from R66A14
open private Article169.A90N08.disjoint_tags Article169.A90N08.marginal from A90N08
open private Article169.A85N04.widened from A85N04
local notation "fee" => Article169.A80N17.cellErr
local notation "base" => Article169.Next75A17.base
local notation "keys" => Article169.BQ16.keys

theorem cell_le (i : ℕ) (hi : (0,i) ∈ Article169.A77N06.grid) :
    fee N 0 i ≤ A80N17.wideErr N := by
  unfold Article169.A80N17.cellErr A80N17.wideErr Article169.A80N17.expanded
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
  intro t ht
  exact mem_union_right _ (mem_biUnion.mpr ⟨(0,i),hi,ht⟩)

theorem charge {j : ℕ} {x : ℝ} (hj : j < 12) (hj' : 0 ≠ j)
    (hn : threshold ≤ N) (he : Even N)
    (h : x ≤ ∑ t ∈ keys N 0 j, Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N)) :
    x - fee N 0 j ≤ BQ16.cross N 0 j := by
  rw [Article169.B76N06.cross_eq (by decide : 0 < 12) hj hj']
  unfold Article169.A80N17.cellErr
  refine (sub_le_sub h le_rfl).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

set_option maxHeartbeats 80000000 in
private theorem finer : 0.12077446645 ≤ Article169.A77N17.rate 0 3 := by decide +kernel

/-- Use the fine quadrature for the one missing early rectangle, with its own fee. -/
theorem mix03 (hn : threshold ≤ N) (he : Even N) :
    0.12077446645 * base N - fee N 0 3 ≤ BQ16.cross N 0 3 := by
  apply charge (by decide) (by decide) hn he
  have h := (Rat.cast_le (K:=ℝ)).mpr finer
  unfold Article169.A77N17.rate at h
  rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num,
    show ((0.12077446645:ℚ):ℝ) = 0.12077446645 by norm_num] at h
  refine (mul_le_mul_of_nonneg_right h (Article169.Next75A17.base_pos N he)).trans ?_
  rw [mul_right_comm,Article169.Next75A17.base_id,Article169.BQ16.keys,
    sum_image (Article169.BQ16.inject (by decide : 0 ≠ 3) N),sum_product]
  refine (mul_le_mul_of_nonneg_left (Article169.A77N17.rectangle hn
    (by decide : 0 < 8) (by decide : 3 < 8) (by decide +kernel)) (Article169.R66A14.x0 he)).trans ?_
  unfold Article169.A77N17.pairMass
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun q hq ↦ Article169.A77N17.pair hn he (by decide : 0 < 8)
    (by decide : 3 < 8) (by decide +kernel) (by decide) hp hq

theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    1.710753537229264 * H N + 4 * A78N17.plus00 N - 3 * A80N17.wideErr N ≤ A90N08.pairs N := by
  have hx (j : ℕ) (hj : j ∈ Ico 3 12) := Article169.A78N06.block_cross hj N
  have hp := P13.hpos (above hn)
  unfold A90N08.pairs
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd]
  linarith only [Article169.Next75A17.base_id N,D89N01.Density.base_tight hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N),A78N17.price00 hn he,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,mix03 hn he,
    Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,
    Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,
    Article169.A81N17.mix08 hn he,Article169.A81N17.mix09 hn he,Article169.A81N17.mix010 hn he,
    hx 4 (by decide),hx 5 (by decide),hx 6 (by decide),hx 7 (by decide),
    Article169.A90N08.disjoint_tags N,Article169.A90N08.marginal N,Article169.A85N04.widened N,
    cell_le (N:=N) 3 (by decide)]

#print axioms mix03
#print axioms pair_price

open Anchor57
open BQ16 (countAt)
open A90N18 (marksAt wing core)
open Tail90 (tailT)
open Clip90 (saved)
open B90N08 (units cross)
open private Article169.B90N08.table from B90N08
open private Article169.BQ04.low_floor from Route60.Q04
variable {p : ℕ}

namespace Extra
def more (N p : ℕ) := ∑ i ∈ range 11, countAt N p (i+1)
def pairAt (N p : ℕ) : ℝ :=
  2 * ((start N p).card.choose 2:ℝ) + ((start N p).card:ℝ) * more N p

private theorem occupancy (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (start N p).card + more N p ≤ marksAt N p Y := by
  have e : (start N p).card + more N p = ∑ i ∈ range 12, countAt N p i := by
    rw [show 12 = 11+1 by rfl,sum_range_succ',add_comm]
    rfl
  rw [e]
  · let F := fun i ↦ (J12a.band N i).filter fun q ↦ q ∣ N-p
    have hd : Set.PairwiseDisjoint (↑(range 12)) F := by
      intro i _ j _ hij
      refine disjoint_left.mpr fun q hi hj ↦ hij ?_
      exact (mem_filter.mp (mem_filter.mp hi).1).2.symm.trans
        (mem_filter.mp (mem_filter.mp hj).1).2
    change ∑ i ∈ range 12, (F i).card ≤ _
    rw [← card_biUnion hd]
    refine card_le_card fun q hq ↦ ?_
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
    obtain ⟨hq,hdiv⟩ := mem_filter.mp hi
    have hl := (mem_filter.mp hq).1
    have pr := (Prime55.facts hn hl).1
    have hu := (I17.late_range hn (mem_filter.mp hl).1).2
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,hdiv,(zero_lt_one.trans (mem_filter.mp hp).2.1).ne'⟩,hu.trans (by norm_num [Y])⟩

private theorem counts (s : List ℕ) :
    s.count 0 + (∑ i ∈ range 11, s.count (i+1)) ≤ s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.count_cons,beq_iff_eq,List.length_cons,sum_add_distrib]
    have h : (∑ j ∈ range 11, if i = j+1 then 1 else 0) ≤ (if i = 0 then 0 else 1) := by
      rw [sum_boole]
      split
      · subst i
        simp
      exact card_le_one_iff.mpr fun ha hb ↦ by
        have hA := (mem_filter.mp ha).2
        have := (mem_filter.mp hb).2
        omega
    split_ifs at h ⊢ <;> omega

theorem budget (hp : p ∈ V20.survivors N) :
    100 * (start N p).card + 120 * more N p ≤ 1148 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,pp⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (pp.pos.trans (mem_range.mp hm)) pp.pos) hr
  have hf := Article169.BQ04.low_floor (V20.low N (N-p))
    (fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)
  have hz : (V20.low N (N-p)).count 0 = (start N p).card :=
    (BN01.band_card hp (by decide : 0 < 16)).symm
  have he : more N p = ∑ i ∈ range 11, (V20.low N (N-p)).count (i+1) := by
    refine sum_congr rfl fun i hi ↦ BN01.band_card hp ?_
    have := mem_range.mp hi
    omega
  have hl := counts (V20.low N (N-p))
  omega

theorem row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) + (units (start N p).card (more N p):ℝ) / 6 ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 8 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  have h1 := occupancy hn hp
  have hb := budget hp
  have ht := Article169.B90N08.table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) hb
  have hr : 6*(2*(start N p).card.choose 2 + (start N p).card * more N p +
      (if p ∈ wing N Y then 1 else 0)) + units (start N p).card (more N p) ≤
      6*((start N p).card + 3 * Anchor90.excess N p + 8 * (start N p).card.choose 4 +
      (if p ∈ tailT N then 1 else 0)) := by
    have hi : p ∈ tailT N ↔ p ∈ wing N Y ∧ (start N p).card = 0 := mem_filter
    have hx : p ∈ wing N Y → marksAt N p Y = 1 := fun h ↦ (mem_filter.mp h).2
    unfold Anchor90.excess
    by_cases hT : p ∈ wing N Y
    · have hm := hx hT
      by_cases hz : (start N p).card = 0
      · rw [ite_eq_left hT,ite_eq_left (hi.mpr ⟨hT,hz⟩)]
        split_ifs at ht <;> omega
      · rw [ite_eq_left hT,ite_eq_right (fun h ↦ hz (hi.mp h).2)]
        split_ifs at ht <;> omega
    · rw [ite_eq_right hT,ite_eq_right (fun h ↦ hT (hi.mp h).1)]
      split_ifs at ht <;> omega
  unfold pairAt
  have hr' := (Nat.cast_le (α:=ℝ)).mpr hr
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] at hr'
  linarith only [hr']

theorem combined (hn : threshold ≤ N) :
    (A90N08.pairs N + BQ16.cross N 0 11) + ((wing N Y).card:ℝ) + cross N / 6 ≤ J12a.bandCount N 0 + 3 * saved N Y +
      8 * Quartic70.fourth N + ((tailT N).card:ℝ) := by
  have h := sum_le_sum fun p hp ↦ row hn hp
  unfold Anchor90.excess at h
  unfold saved B90N08.cross
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',BM13.count] at h
  have hm : ∑ p ∈ V20.survivors N, B90N08.crossAt N p ≤
      ∑ p ∈ V20.survivors N, (units (start N p).card (more N p):ℝ) := by
    refine sum_le_sum fun p _ => Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 ?_))
    rw [more,sum_range_succ]
    exact Nat.le_add_right _ _
  have heq : ∑ p ∈ V20.survivors N, pairAt N p = A90N08.pairs N + BQ16.cross N 0 11 := by
    rw [A90N08.pair_eq,BQ16.cross,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold pairAt more
    rw [sum_range_succ,Nat.cast_add,mul_add,← add_assoc]
    rfl
  rw [heq] at h
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right hm (by norm_num))) h

theorem weighted (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card:ℝ) - M N Y + ((A90N08.pairs N + BQ16.cross N 0 11) - J12a.bandCount N 0)/3 +
      cross N / 18 ≤ 2 * (D12 N:ℝ) + (2 * ((wing N Y).card:ℝ) + (tailT N).card)/3 +
      2 * ((core N Y).card:ℝ) + 8/3 * Quartic70.fourth N + 2 * H N / 10^107 := by
  linarith only [Clip90.chen_cut hn Y,Clip90.split N Y,combined hn]


#print axioms weighted
end Extra

namespace Strip
open GoldbachBelowTwo.Sieve
open V04 (size)
open private Article169.R66A17.bounds Article169.R66A17.block from R66A17
open private Article169.R66A03.block from R66A03
open private Article169.R66A14.level Article169.R66A14.ap Article169.R66A14.ps from R66A14
open private Article169.A81N17.cell Article169.A81N17.vert Article169.A81N17.coeff
  Article169.A81N17.ker from A81N17
open private Article169.BQ11.poly Article169.BQ11.poly_le from Route60.Q11
open private Article169.BQ16.apart from Route60.Q16
open private Article169.BP08.eps_le from Route59.P08
local notation "bl" => Article169.R66A03.block
local notation "ker" => Article169.A81N17.ker
local notation "coef" => Article169.A81N17.coeff
local notation "X" => Article169.R66A14.X
variable {q : ℕ}

def bill (N : ℕ) (t : Finset ℕ) :=
  Article169.BQ16.acts N t + BG08.loss N (BE07.radius N) t

theorem nonneg (N : ℕ) (t : Finset ℕ) : 0 ≤ bill N t := by
  unfold bill Article169.BQ16.acts
  rw [← Prime55.count_eq]
  exact add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

theorem pair (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N 11) (h : size N p + size N q ≤ 0.325) :
    X N * (ker (size N p) (size N q) * Z13.a q * Z13.a p) ≤ bill N {p,q} := by
  have hne := Article169.BQ16.apart (by decide : 0 ≠ 11) hp hq
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have hm : (N:ℝ)^(size N p + size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,modulus,prod_pair hne,Nat.cast_mul]
  have hd := (Article169.R66A14.level hn hm rfl (by linarith only [h])).2
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne]
  have hf : ker (size N p) (size N q) ≤ Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
    simp only [Article169.A81N17.ker,Kernel53.factor,Bool.false_eq_true,ite_false,hd]
    exact sub_le_sub le_rfl Article169.BP08.eps_le
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (Article169.R66A14.x0 he))
    (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
  have hprice : X N * (ker (size N p) (size N q) * Z13.a q * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
    refine le_trans (le_of_eq (by ring)) (hw.trans_eq ?_)
    rw [← hv]
    unfold Article169.R66A14.X Ideal53.price
    ring
  refine hprice.trans (sub_le_iff_le_add.mp (le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus {p,q}) (BE07.radius N {p,q})).1))
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

structure Side where
  a : ℚ
  b : ℚ
  u : ℚ
  v : ℚ

def ok (s : Side) : Prop :=
  0.08 ≤ s.a ∧ s.a < s.b ∧ s.b ≤ 1 ∧ 0 ≤ s.u ∧ 0 ≤ s.v ∧
  s.u + s.v + 2/10^12 ≤ Article169.BQ11.poly (s.b/s.a+1) ∧
  s.b-s.a+1/10^12 ≤ s.a*s.u + s.b*s.v
instance (s : Side) : Decidable (ok s) := by unfold ok; infer_instance

def pts (N : ℕ) (s : Side) := bl N s.a s.b

theorem axis (hn : threshold ≤ N) {s : Side} (hs : ok s) {x : ℝ}
    (hx : x + s.b ≤ 0.325) :
    s.u * ker x s.a + s.v * ker x s.b ≤ ∑ p ∈ pts N s, ker x (size N p) * Z13.a p := by
  obtain ⟨ha,hab,hb,_,_,hL,hU⟩ := hs
  have ha' : 0.08 ≤ (s.a:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr ha
  have hab' : (s.a:ℝ) < s.b := Rat.cast_lt.mpr hab
  refine Article169.A81N17.cell hn ha' hab' (by exact_mod_cast hb) hx ?_ ?_
  · have h1 : 2 ≤ ((s.b / s.a + 1 : ℚ) : ℝ) := by
      push_cast
      have h := (one_le_div (by linarith only [ha'] : 0 < (s.a:ℝ))).mpr hab'.le
      linarith only [h]
    have h := (Rat.cast_le (K:=ℝ)).mpr hL |>.trans (Article169.BQ11.poly_le h1)
    push_cast at h
    rw [add_sub_cancel_right] at h
    exact le_sub_iff_add_le.mpr h
  · have h := (Rat.cast_le (K:=ℝ)).mpr hU
    push_cast at h
    exact h

def value (s : Side) (z : ℚ) := s.u * coef z s.a + s.v * coef z s.b
def area (r s : Side) := r.u * value s r.a + r.v * value s r.b

theorem lower (hn : threshold ≤ N) {s : Side} (hs : ok s) {z : ℚ} (hz : 0.08 ≤ (z:ℝ))
    (h : (z:ℝ)+s.b ≤ 0.325) :
    (value s z:ℝ) ≤ ∑ q ∈ pts N s, ker z (size N q) * Z13.a q := by
  have ha : 0.08 ≤ (s.a:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hs.1
  have hb := (Rat.cast_lt (K:=ℝ)).mpr hs.2.1
  unfold value
  push_cast
  refine le_trans ?_ (axis hn hs h)
  exact add_le_add (mul_le_mul_of_nonneg_left (Article169.A81N17.vert hz ha
    (by linarith only [hb,h])) (Rat.cast_nonneg.mpr hs.2.2.2.1))
    (mul_le_mul_of_nonneg_left (Article169.A81N17.vert hz (ha.trans hb.le) h)
      (Rat.cast_nonneg.mpr hs.2.2.2.2.1))
def box (N : ℕ) (r s : Side) := pts N r ×ˢ pts N s
def cost (N : ℕ) (z : ℕ × ℕ) := bill N {z.1,z.2}

theorem inside (hn : threshold ≤ N) {i : ℕ} (hi : i < 16) {s : Side}
    (hl : Range52.edge i ≤ s.a) (hu : (s.b:ℝ) ≤ Range52.edge (i+1)) :
    pts N s ⊆ J12a.band N i := by
  rw [BD11.band_eq hn hi]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have mono {x y : ℝ} (h : x ≤ y) : primes (Cut.z N x) ⊆ primes (Cut.z N y) :=
    Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h))
  intro q hq
  obtain ⟨hq,hd⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mono hu h1,fun h => h2 (mono hl h)⟩,hd⟩

def fits (r s : Side) : Prop :=
  100/1149 ≤ r.a ∧ r.b ≤ 0.105 ∧ 0.21975 ≤ s.a ∧ s.b ≤ 0.22975 ∧ r.b + s.b ≤ 0.325
instance (r s : Side) : Decidable (fits r s) := by unfold fits; infer_instance

theorem subset (hn : threshold ≤ N) {r s : Side} (h : fits r s) :
    box N r s ⊆ J12a.band N 0 ×ˢ J12a.band N 11 := by
  obtain ⟨ha,hb,hc,hd,_⟩ := h
  apply product_subset_product (inside hn (by decide : 0 < 16) _ _) (inside hn (by decide : 11 < 16) _ _)
  · have hx := (Rat.cast_le (K:=ℝ)).mpr ha
    norm_num [Range52.edge,Tables.edges,List.getD] at hx ⊢
    exact hx
  · have hx := (Rat.cast_le (K:=ℝ)).mpr hb
    norm_num [Range52.edge,Tables.edges,List.getD] at hx ⊢
    exact hx
  · have hx := (Rat.cast_le (K:=ℝ)).mpr hc
    norm_num [Range52.edge,Tables.edges,List.getD] at hx ⊢
    exact hx
  · have hx := (Rat.cast_le (K:=ℝ)).mpr hd
    norm_num [Range52.edge,Tables.edges,List.getD] at hx ⊢
    exact hx

theorem tile (hn : threshold ≤ N) (he : Even N) {r s : Side}
    (hr : ok r) (hs : ok s) (h : fits r s) :
    X N * (area r s:ℝ) ≤ ∑ z ∈ box N r s, cost N z := by
  have hh : (r.b:ℝ) + s.b ≤ 0.325 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h.2.2.2.2
  have ha : 0.08 ≤ (r.a:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr.1
  have hb := (Rat.cast_lt (K:=ℝ)).mpr hr.2.1
  have sub := subset hn h
  have lu := lower hn hs ha (by linarith only [hh,hb])
  have lv := lower hn hs (ha.trans hb.le) hh
  have hu := mul_le_mul_of_nonneg_left lu (Rat.cast_nonneg.mpr hr.2.2.2.1)
  have hv := mul_le_mul_of_nonneg_left lv (Rat.cast_nonneg.mpr hr.2.2.2.2.1)
  unfold area box
  push_cast
  rw [sum_product,sum_comm]
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hv) (Article169.R66A14.x0 he)).trans ?_
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq' := (Article169.R66A17.bounds hn (a:=(s.a:ℝ)) (b:=(s.b:ℝ)) (mem_filter.mp hq).1).2.2
  have hq0 : 0 ≤ Z13.a q := one_div_nonneg.mpr (sub_nonneg.mpr
    (by exact_mod_cast (Article169.R66A17.bounds hn (a:=(s.a:ℝ)) (b:=(s.b:ℝ)) (mem_filter.mp hq).1).1.one_le))
  have ax := mul_le_mul_of_nonneg_right
    (axis hn hr (x:=size N q) (by linarith only [hh,hq'])) hq0
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ax (Article169.R66A14.x0 he)).trans ?_)
  · unfold Article169.A81N17.ker
    rw [add_comm (r.a:ℝ) (size N q),add_comm (r.b:ℝ) (size N q)]
    ring
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp0,hq0'⟩ := mem_product.mp (sub (show (p,q) ∈ box N r s from mem_product.mpr ⟨hp,hq⟩))
  have hp' := (Article169.R66A17.bounds hn (a:=(r.a:ℝ)) (b:=(r.b:ℝ)) (mem_filter.mp hp).1).2.2
  refine le_trans (le_of_eq ?_) (pair hn he hp0 hq0' (by linarith only [hh,hp',hq']))
  unfold Article169.A81N17.ker
  rw [add_comm (size N q)]
  ring

def strips (i : ℕ) : Side × Side :=
  ([(⟨100/1149,0.089,0.0112207427799,0.0111374397308⟩,⟨0.21975,0.22975,0.0224156343075,0.0220855902630⟩),
    (⟨0.089,0.091,0.0111527181543,0.0110704185304⟩,⟨0.21975,0.22975,0.0224156343075,0.0220855902630⟩),
    (⟨0.091,0.093,0.0109093729429,0.0108306135935⟩,⟨0.21975,0.22975,0.0224156343075,0.0220855902630⟩),
    (⟨0.093,0.09525,0.0120003776782,0.0119051430753⟩,⟨0.21975,0.22975,0.0224156343075,0.0220855902630⟩),
    (⟨0.09525,0.095875,0.0032736688656,0.0032665767150⟩,⟨0.21975,0.229125,0.0210340222343,0.0207431472603⟩),
    (⟨0.095875,0.0965,0.0032523740811,0.0032453744764⟩,⟨0.21975,0.2285,0.0196498778698,0.0193957957992⟩),
    (⟨0.0965,0.097125,0.0032313545422,0.0032244457007⟩,⟨0.21975,0.227875,0.0182631907699,0.0180435055636⟩),
    (⟨0.097125,0.09775,0.0032106049466,0.0032037851311⟩,⟨0.21975,0.22725,0.0168739504201,0.0166862459722⟩),
    (⟨0.09775,0.098375,0.0031901201273,0.0031833876448⟩,⟨0.21975,0.226625,0.0154821462334,0.0153239861763⟩),
    (⟨0.098375,0.099,0.0031698950484,0.0031632482486⟩,⟨0.21975,0.226,0.0140877675491,0.0139566950579⟩),
    (⟨0.099,0.099625,0.0031499248008,0.0031433620750⟩,⟨0.21975,0.225375,0.0126908036295,0.0125843412287⟩),
    (⟨0.099625,0.10025,0.0031302045984,0.0031237243779⟩,⟨0.21975,0.22475,0.0112912436556,0.0112068930308⟩),
    (⟨0.10025,0.100875,0.0031107297743,0.0031043305291⟩,⟨0.21975,0.224125,0.0098890767200,0.0098243185400⟩),
    (⟨0.100875,0.1015,0.0030914957768,0.0030851760149⟩,⟨0.21975,0.2235,0.0084842918116,0.0084365855768⟩),
    (⟨0.1015,0.102125,0.0030724981663,0.0030662564320⟩,⟨0.21975,0.222875,0.0070768777851,0.0070436617330⟩),
    (⟨0.102125,0.10275,0.0030537326115,0.0030475674847⟩,⟨0.21975,0.22225,0.0056668232839,0.0056455144448⟩),
    (⟨0.10275,0.103375,0.0030351948864,0.0030291049811⟩,⟨0.21975,0.221625,0.0042541165112,0.0042421112178⟩),
    (⟨0.103375,0.104,0.0030168808669,0.0030108648306⟩,⟨0.21975,0.221,0.0028387443161,0.0028334205364⟩),
    (⟨0.104,0.104625,0.0029987865278,0.0029928430404⟩,⟨0.21975,0.220375,0.0014206857989,0.0014194182538⟩)] :
    List (Side × Side)).getD i (⟨0,0,0,0⟩,⟨0,0,0,0⟩)

private theorem cert : ∀ i ∈ range 19, ok (strips i).1 ∧ ok (strips i).2 ∧
    fits (strips i).1 (strips i).2 ∧ ∀ j ∈ range 19, i < j → (strips i).1.b ≤ (strips j).1.a := by
  decide +kernel

private theorem total : 0.00089358775 ≤ ∑ i ∈ range 19, area (strips i).1 (strips i).2 := by
  decide +kernel

theorem mix011 (hn : threshold ≤ N) (he : Even N) :
    0.00089358775 * BE11.base N ≤ BQ16.cross N 0 11 + fee N 0 11 := by
  let F := fun i => box N (strips i).1 (strips i).2
  have aux {i j : ℕ} (hi : i ∈ range 19) (hj : j ∈ range 19) (h : i < j) :
      Disjoint (F i) (F j) := by
    refine disjoint_left.mpr fun z h1 h2 => ?_
    have h1' := (mem_filter.mp (mem_product.mp h1).1).1
    have h2' := (mem_filter.mp (mem_product.mp h2).1).1
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hle := (Rat.cast_le (K:=ℝ)).mpr ((cert i hi).2.2.2 j hj h)
    exact (mem_sdiff.mp h2').2 (Nat.primesBelow_mono
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hle)) (mem_sdiff.mp h1').1)
  have hd : Set.PairwiseDisjoint (↑(range 19)) F := by
    intro i hi j hj h
    rcases lt_or_gt_of_ne h with h|h
    · exact aux hi hj h
    · exact (aux hj hi h).symm
  have hsub : (range 19).biUnion F ⊆ J12a.band N 0 ×ˢ J12a.band N 11 := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    exact subset hn (cert i hi).2.2.1 hz
  have h := (Rat.cast_le (K:=ℝ)).mpr total
  rw [Rat.cast_sum,show ((0.00089358775:ℚ):ℝ) = 0.00089358775 by norm_num] at h
  rw [Article169.B76N06.cross_eq (by decide : 0 < 12) (by decide : 11 < 12) (by decide)]
  unfold Article169.A80N17.cellErr
  rw [← sum_add_distrib,Article169.BQ16.keys,sum_image (Article169.BQ16.inject (by decide : 0 ≠ 11) N)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=cost N) hsub (fun z _ _ => nonneg N _))
  rw [sum_biUnion hd,mul_comm]
  refine (mul_le_mul_of_nonneg_left h (Article169.R66A14.x0 he)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i hi => tile hn he (cert i hi).1 (cert i hi).2.1 (cert i hi).2.2.1
#print axioms mix011

end Strip

theorem boost (hn : threshold ≤ N) (he : Even N) :
    0.01152937201141124 * H N ≤ BQ16.cross N 0 11 := by
  have h := Strip.mix011 hn he
  unfold BE11.base at h
  have hp := P13.hpos (above hn)
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h,h1,h3,B90N06.corrected hn he,cell_le (N:=N) 11 (by decide),
    D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem net (hn : threshold ≤ N) (he : Even N) :
    4 * A78N17.plus00 N - 0.71021819335101576 * H N ≤
      A90N08.pairs N + BQ16.cross N 0 11 - J12a.bandCount N 0 := by
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h := B90N06.first hn he
  unfold BE11.base at h
  linarith only [pair_price hn he,h,B90N06.corrected hn he,Triples74.scale hn he,
    h1,h3,P13.hpos (above hn),boost hn he]

#print axioms boost
#print axioms net

/-- Keep the first band on the same density as the root and the marked sum. -/
theorem joint_net (hn : threshold ≤ N) (he : Even N) :
    6.76311355135144893 * H N + (4 * A78N17.plus00 N - 0.721747469841482 * H N)/3 +
      5.95 * (H N / log N) <
    2 * ((V20.survivors N).card:ℝ) - M N Y +
      (A90N08.pairs N - J12a.bandCount N 0)/3 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := A90N18.joint_product hn he A90N18.Y_lt.le
  have g := mul_le_mul_of_nonneg_right (B90N06.grid hn) hb
  have h0 := B90N06.first hn he
  unfold BE11.base at h g h0
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h,g,h0,h1,h3,pair_price hn he,B90N06.corrected hn he,
    D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.766213597083413 * H N + 2/3 * A78N17.plus00 N + 2.975 * (H N / log N) < (D12 N:ℝ) := by
  linarith only [joint_net hn he,Extra.weighted hn,boost hn he,B90N08.cross_lower hn he,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.766213597083413 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.766210157825413 * H N + 2/3 * A78N17.plus00 N < (B b170 N:ℝ) ∧
    0.422836445232565392 * H N + 16/3 * A78N17.plus00 N < pairWave N 4 := by
  have hc := signed hn he
  rw [P01.split b170,Nat.cast_add] at hc
  have hl := div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)
  constructor <;> linarith only [hc,hd,hl,Ledger90.wave hn he]

#print axioms joint_net
#print axioms signed
#print axioms chen
#print axioms forced

theorem log_cut :
    log ((1-0.476074219225081541212)/0.476074219225081541212) ≤ 0.095776269728163830050 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476074219225081541212) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392581023 * H N < (D 0.90866728970836 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.90866728970836, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.90866728970836) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',A90N09.refund_nn hn 0.476074219225081541212,P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.90866728970836 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p90866728970836 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90866728970836 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p90866728970836

end Article169.A92N06
