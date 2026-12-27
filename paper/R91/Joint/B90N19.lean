import Anchor90
import A90N19

/-! Refine the fourth moment using the lower edge of every non-anchor band.
Keep the entire overcharge on the union of the two free supports. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.B90N19
open Finset Real Anchor57 Sift
open Charge55 hiding excess
open A90N18 (Y marksAt M core wing)
open A90N08 (pairAt more pair_eq)
open BQ16 (countAt)
open Clip90 (saved)
open Tail90 (tailT)
open Anchor90 (excess)
open V04 (size)
open Unified77 (free)
open B89N19 (exception)
open A90N19 (returnedTwo)
open private Article169.Anchor90.occupancy from Anchor90
variable {N p : ℕ}

theorem capacity (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    87 * (start N p).card + 119 * more N p ≤ 1000 + 14 * countAt N p 1 := by
  let F := fun i : ℕ ↦ (J12a.band N (i+1)).filter fun q ↦ q ∣ N-p
  let B := (range 10).biUnion F
  have hd : Set.PairwiseDisjoint (↑(range 10)) F := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun q hi hj ↦ hij ?_
    exact Nat.succ.inj ((mem_filter.mp (mem_filter.mp hi).1).2.symm.trans
      (mem_filter.mp (mem_filter.mp hj).1).2)
  have hb : B.card = more N p := card_biUnion hd
  have hlt : p < N := by have := (mem_filter.mp hp).2.1; omega
  have info (q : ℕ) (hq : q ∈ B) : q ∈ (N-p).primeFactors ∧ 0.105 ≤ size N q := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
    obtain ⟨hq,hdv⟩ := mem_filter.mp hi
    obtain ⟨hl,hi⟩ := mem_filter.mp hq
    have pr := (Prime55.facts hn hl).1
    have h := (V18.le_level_iff (N:=N) (q:=q) (j:=1) (by decide) (by decide)).mp
      (show 1 ≤ Tables.level N q by omega)
    change (((21/200:ℚ):ℝ)) ≤ size N q at h
    refine ⟨Nat.mem_primeFactors.mpr ⟨pr,hdv,Nat.sub_ne_zero_of_lt hlt⟩,?_⟩
    norm_num at h
    linarith only [h]
  have ha : Disjoint (start N p) B := disjoint_left.mpr fun q h g =>
    (BM19.start_size h).2.not_ge (info q g).2
  have hs : start N p ∪ B ⊆ (N-p).primeFactors :=
    union_subset (BM19.start_subset hlt) (fun q h => (info q h).1)
  have ht := (sum_le_sum_of_subset_of_nonneg (f:=size N) hs fun q _ _ =>
    div_nonneg (log_natCast_nonneg q) (log_natCast_nonneg N)).trans
    (BG02.sum_size (above hn) (Nat.sub_le N p))
  rw [sum_union ha] at ht
  have h0 := sum_le_sum (s:=start N p) fun q hq => (BM19.start_size hq).1
  simp only [sum_const,nsmul_eq_mul,ordinary] at h0
  have hi : F 0 ⊆ B := subset_biUnion_of_mem F (mem_range.mpr (by decide : 0 < 10))
  have h2 : (∑ _q ∈ B \ F 0, (0.119:ℝ)) ≤ ∑ q ∈ B \ F 0, size N q := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hb',hno⟩ := mem_sdiff.mp hq
    obtain ⟨i,_,hj⟩ := mem_biUnion.mp hb'
    have hne : i ≠ 0 := by intro he; subst i; exact hno hj
    have hj' := (mem_filter.mp (mem_filter.mp hj).1).2
    have h := (V18.le_level_iff (N:=N) (q:=q) (j:=2) (by decide) (by decide)).mp
      (show 2 ≤ Tables.level N q by omega)
    change (((239/2000:ℚ):ℝ)) ≤ size N q at h
    norm_num at h
    linarith only [h]
  have h3 := sum_le_sum (s:=F 0) fun q hq => (info q (hi hq)).2
  have h4 := sum_sdiff (f:=size N) hi
  have heq : (F 0).card = countAt N p 1 := rfl
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hi,Nat.cast_sub (card_le_card hi),heq,hb] at h2
  rw [sum_const,nsmul_eq_mul,heq] at h3
  exact_mod_cast (show 87 * ((start N p).card:ℝ) + 119 * more N p ≤ 1000 + 14 * countAt N p 1 by
    linarith only [h0,h2,h3,h4,ht,Nat.cast_nonneg (α:=ℝ) (start N p).card])

private theorem table : ∀ a ∈ range 12, ∀ b ∈ range 12, a+b ≤ 11 → (a = 4 → b ≤ 5) →
    2*a.choose 2 + a*b + (if a+b = 1 ∧ a ≠ 0 then 1 else 0) ≤
      a + 3*(a+b-2) + 7*a.choose 4 := by decide +kernel

def block (N : ℕ) := exception N ∪ returnedTwo N
def refund (N : ℕ) := ∑ p ∈ block N, (excess N p:ℝ)
theorem refund_nn (N : ℕ) : 0 ≤ refund N := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem block_sub (hn : threshold ≤ N) : block N ⊆ free N :=
  union_subset (filter_subset _ _) ((A90N19.returned_sub hn).trans (filter_subset _ _))

theorem row_bound (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) +
      3 * (if p ∈ block N then (excess N p:ℝ) else 0) ≤
      ((start N p).card:ℝ) + 3 * excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) / 40 +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  have hi : p ∈ tailT N ↔ p ∈ wing N Y ∧ (start N p).card = 0 := mem_filter
  have hk : countAt N p 0 = (start N p).card := rfl
  by_cases hs : p ∈ block N
  · have hz : (start N p).card = 0 := (mem_filter.mp (block_sub hn hs)).2
    simp [pairAt,hk,hz,hs,hi,add_comm]
  rw [ite_eq_right hs,mul_zero,add_zero]
  obtain ⟨h1,h2⟩ := Article169.Anchor90.occupancy hn hp
  have ht' := capacity hn hp
  have hx : countAt N p 1 ≤ more N p := by
    rw [more,show 10 = 9+1 by rfl,sum_range_succ',Nat.zero_add]
    omega
  by_cases hc : (start N p).card = 4 ∧ 6 ≤ more N p
  · have hb : more N p = 6 := by omega
    have hn1 : 5 ≤ countAt N p 1 := by omega
    have he1 : (10:ℝ) ≤ (countAt N p 1).choose 2 := by
      have h := Nat.choose_le_choose 2 hn1
      norm_num [Nat.choose] at h
      exact_mod_cast h
    have hE : (8:ℝ) ≤ excess N p := by
      exact_mod_cast (show 8 ≤ excess N p by unfold excess; omega)
    have hw : p ∉ wing N Y := fun hw => by have := (mem_filter.mp hw).2; omega
    rw [ite_eq_right hw,ite_eq_right (show p ∉ tailT N from fun h => hw (hi.mp h).1)]
    rw [pairAt,hk,hc.1,hb]
    norm_num only [show Nat.choose 4 4 = 1 by decide,show Nat.choose 4 2 = 6 by decide,Nat.cast_ofNat, Nat.cast_one]
    linarith only [he1,hE]
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) h2 (by omega)
  have hr : 2*(start N p).card.choose 2 + (start N p).card * more N p +
      (if p ∈ wing N Y then 1 else 0) ≤
      (start N p).card + 3 * excess N p + 7 * (start N p).card.choose 4 +
      (if p ∈ tailT N then 1 else 0) := by
    unfold excess
    by_cases hT : p ∈ wing N Y
    · have hm : marksAt N p Y = 1 := (mem_filter.mp hT).2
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
  have ht0 : 0 ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) := by positivity
  linarith only [hr',ht0]

theorem combined (hn : threshold ≤ N) :
    A90N08.pairs N + ((wing N Y).card:ℝ) + 3*refund N ≤
      J12a.bandCount N 0 + 3 * saved N Y + 7 * Quartic70.fourth N + Fine66.tri N 0 1 / 40 + ((tailT N).card:ℝ) := by
  have h := sum_le_sum fun p hp ↦ row_bound hn hp
  have hs : wing N Y ⊆ V20.survivors N := (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  have hb : block N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (Support77.clean hn (block_sub hn hp))).1
  simp only [sum_add_distrib,← mul_sum,sum_boole,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',inter_eq_right.mpr hb,← pair_eq,BM13.count] at h
  rw [← sum_div] at h
  exact h

theorem weighted (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3 + refund N ≤
      2 * (D12 N:ℝ) + (2 * ((wing N Y).card:ℝ) + (tailT N).card)/3 +
      2 * ((core N Y).card:ℝ) + (7/3) * Quartic70.fourth N + Fine66.tri N 0 1 / 120 + 2 * H N / 10^107 := by
  linarith only [Clip90.chen_cut hn Y,Clip90.split N Y,combined hn]

open private Article169.A79N03.first from A79N03
open private Article169.A78N17.part from A78N17
open private Article169.R70A16.tri01_local from R70A16

open private Article169.A77N17.new01 Article169.A77N17.new02 Article169.A77N17.new04
  Article169.A77N17.new05 Article169.A77N17.new06 Article169.A77N17.new07 from A77N17
open private Article169.A81N17.mix08 Article169.A81N17.mix09 Article169.A81N17.mix010 from A81N17
open private Article169.A78N06.block_cross from A78N06
open private Article169.Next75A17.base_id Article169.Next75A17.fee from Next75A17
open private Article169.A80N17.cellErr Article169.A80N17.expanded from A80N17
open private Article169.A77N06.grid Article169.A77N06.fibers from A77N06
open private Article169.A85N04.widened from A85N04


open private Article169.A81N17.rate Article169.A81N17.off from A81N17
open private Article169.Next75A17.base from Next75A17
open private Article169.A90N08.disjoint_tags Article169.A90N08.marginal from A90N08
set_option maxHeartbeats 20000000 in
private theorem num03 : 0.12077017064465 ≤ Article169.A81N17.rate 0 3 := by decide +kernel

theorem mix03 (hn : threshold ≤ N) (he : Even N) :
    0.12077017064465 * Article169.Next75A17.base N - Article169.A80N17.cellErr N 0 3 ≤ BQ16.cross N 0 3 := by
  rw [show (0.12077017064465:ℝ) = ((0.12077017064465:ℚ):ℝ) by norm_num]
  exact Article169.A81N17.off (i := 0) (j := 3) hn he
    (by decide) (by decide) (by decide +kernel) (by decide) num03

theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    1.71074922064465 * H N + 4 * A78N17.plus00 N - 3 * A80N17.wideErr N ≤ A90N08.pairs N := by
  have hw (i : ℕ) (hi : (0,i) ∈ Article169.A77N06.grid) :
      Article169.A80N17.cellErr N 0 i ≤ A80N17.wideErr N := by
    unfold Article169.A80N17.cellErr A80N17.wideErr Article169.A80N17.expanded
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
    intro t ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨(0,i),hi,ht⟩)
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
    Article169.A90N08.disjoint_tags N,Article169.A90N08.marginal N,Article169.A85N04.widened N,hw 3 (by decide)]

#print axioms mix03
#print axioms pair_price

theorem net (hn : threshold ≤ N) (he : Even N) :
    4 * A78N17.plus00 N - 0.72288251103635 * H N +
      (Fine66.tri N 0 1 - 0.034966124298198 * H N)/40 ≤
    A90N08.pairs N - J12a.bandCount N 0 := by
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [pair_price hn he,Article169.A79N03.first hn he,
    A85N04.error_budget hn he,h1,h3,Article169.A78N17.part N 6,
    Article169.R70A16.tri01_local hn he,P13.hpos (above hn)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.764212571126992546331 * H N + 2/3 * A78N17.plus00 N + refund N / 2 < (D12 N:ℝ) := by
  linarith only [A90N18.joint_lower hn he,weighted hn,net hn he,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.764212571126992546331 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N,refund_nn N]

#print axioms net
#print axioms capacity
#print axioms combined
#print axioms weighted
#print axioms signed
#print axioms chen
open C86N02 (latePay)
open A79N07 (triples)
open private Article169.A80N07.off_subset from A80N07

/-- Once the two side primes have been removed, the exact excess is
the number of remaining prime divisors below the moving cut. -/
def residual (N p : ℕ) := (A79N07.others N p).filter fun q => size N q < Y

theorem block_shape (hn : threshold ≤ N) (hp : p ∈ block N) :
    p ∈ free N ∧ Base60.b N p = 2 ∧ A81N07.u N p = 0 := by
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨hf,hb,hu,_⟩ := mem_filter.mp hp
    exact ⟨hf,hb,hu⟩
  exact mem_filter.mp (A90N19.returned_sub hn hp)

theorem residual_eq (hn : threshold ≤ N) (hp : p ∈ block N) :
    excess N p = (residual N p).card := by
  obtain ⟨hf,hb,_⟩ := block_shape hn hp
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have hs := Article169.A80N07.off_subset hn hf
  have hsub : Base60.off N p ⊆ (N-p).primeFactors.filter fun q => size N q < Y :=
    fun q hq => mem_filter.mpr ⟨hs hq,(A90N19.side_size hn hq).trans (by norm_num [Y])⟩
  have hset : residual N p = ((N-p).primeFactors.filter (fun q => size N q < Y)) \
      Base60.off N p := by
    ext q
    simp only [residual,A79N07.others,mem_sdiff,mem_filter]
    tauto
  rw [hset,card_sdiff_of_subset hsub,← BQ01.card hv,hb]
  rfl

theorem extra_of_pay (hn : threshold ≤ N) (hp : p ∈ block N) (hl : 0 < latePay N p) :
    1 ≤ excess N p := by
  rw [residual_eq hn hp]
  have hex : ∃ q ∈ A79N07.others N p \ C86N02.marks N p, 0 < Base57.pay N q := by
    by_contra! h
    exact hl.not_ge (sum_nonpos h)
  obtain ⟨q,hq,hpos⟩ := hex
  have hlow : size N q < 0.2945 := by
    change 0 < max (0:ℝ) (0.2945 - size N q) at hpos
    exact sub_pos.mp ((lt_max_iff.mp hpos).resolve_left (lt_irrefl _))
  exact card_pos.mpr ⟨q,mem_filter.mpr ⟨(mem_sdiff.mp hq).1,hlow.trans (by norm_num [Y])⟩⟩

theorem outside_one (hn : threshold ≤ N) (hp : p ∈ returnedTwo N \ exception N) :
    excess N p = 1 := by
  obtain ⟨ht,he⟩ := mem_sdiff.mp hp
  have hm : p ∈ block N := mem_union_right _ ht
  obtain ⟨hf,hb,hu⟩ := block_shape hn hm
  have h3 := (mem_filter.mp (mem_filter.mp ht).1).2
  have hl : 0 < latePay N p := by
    by_contra! hl
    exact he (mem_filter.mpr ⟨hf,hb,hu,by omega,by linarith only [hl]⟩)
  have h1 := extra_of_pay hn hm hl
  have h2 : marksAt N p Y ≤ (N-p).primeFactors.card := card_le_card (filter_subset _ _)
  rw [(BG19.clean_sizes (Support77.clean hn hf)).1,h3] at h2
  unfold excess at *
  omega

def recovery (N : ℕ) (S : Finset ℕ) := ∑ p ∈ S, ((residual N p).card:ℝ)

theorem difference (hn : threshold ≤ N) :
    refund N = ((returnedTwo N \ exception N).card:ℝ) +
      recovery N (exception N ∩ triples N) + recovery N (exception N \ triples N) := by
  have hs : exception N ⊆ block N := subset_union_left
  have hd : block N \ exception N = returnedTwo N \ exception N := by
    ext p
    simp only [block,mem_sdiff,mem_union]
    tauto
  rw [refund,← sum_sdiff hs,hd]
  have he : (∑ p ∈ exception N, (excess N p:ℝ)) = recovery N (exception N) :=
    sum_congr rfl fun p hp => by rw [residual_eq hn (hs hp)]
  have ht : (∑ p ∈ returnedTwo N \ exception N, (excess N p:ℝ)) =
      ((returnedTwo N \ exception N).card:ℝ) := by
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun p hp => by rw [outside_one hn hp,Nat.cast_one])]
    simp
  rw [ht,he,add_assoc]
  unfold recovery
  rw [sum_inter_add_sum_sdiff]

theorem exceptional (hn : threshold ≤ N) (he : Even N) :
    0.764212571126992546331 * H N + 2/3 * A78N17.plus00 N +
      (((returnedTwo N \ exception N).card:ℝ) +
        recovery N (exception N ∩ triples N) + recovery N (exception N \ triples N))/2 <
      (D12 N:ℝ) := by
  rw [← difference hn]
  exact signed hn he

#print axioms residual_eq
#print axioms extra_of_pay
#print axioms difference
#print axioms exceptional

theorem log_cut :
    log ((1-0.476136707345397)/0.476136707345397) ≤ 0.095525745099544 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476136707345397) (by norm_num) 10
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.000003439258 * H N + 2/3 * A78N17.plus00 N + refund N / 2 <
      (D 0.9088949617612 N:ℝ) := by
  have h := signed hn he
  rw [P01.split 0.9088949617612, Nat.cast_add] at h
  have h' := Fine89.excluded hn he (b:=0.9088949617612) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.9088949617612 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,refund_nn N,A78N17.plus_nonneg N]

theorem one_plus_1p9088949617612 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.9088949617612 N := by
  rw [← Nero.e] at hn
  have hd : 0.000003439258 * H N < (D 0.9088949617612 N:ℝ) := by
    linarith only [count hn he,refund_nn N,A78N17.plus_nonneg N]
  exact Chen89.standard hn (by norm_num) hd

#print axioms log_cut
#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p9088949617612

theorem signed_log (hn : threshold ≤ N) (he : Even N) :
    0.764212571126992546331 * H N + 3.38155580302465 * (H N / log N) +
      2/3 * A78N17.plus00 N + refund N / 2 < (D12 N:ℝ) := by
  linarith only [A90N18.joint hn he,weighted hn,net hn he,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.764209131868992546331 * H N + 3.38155580302465 * (H N / log N) +
      2/3 * A78N17.plus00 N + refund N / 2 < (B b170 N:ℝ) := by
  have h := signed_log hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,hd]

#print axioms block_sub
#print axioms refund_nn
#print axioms row_bound
#print axioms block_shape
#print axioms outside_one
#print axioms signed_log
#print axioms obstruction
end Article169.B90N19
