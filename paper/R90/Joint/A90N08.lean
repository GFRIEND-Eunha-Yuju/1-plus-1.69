import C86N06
import Fine89
import B89N19
import A86N07
import A78N16

/-! R90. Retain the overcharge in the ordinary Chen moment before switching. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A90N08
open Finset Real Sift Charge55 Anchor57
open C89N03 (M T)
open V04 (size)
open private Article169.R70A15.budget from R70A15
open private Article169.A81N07.side_cnt Article169.A81N07.facts from A81N07
open private Article169.A77N16.exact0 Article169.A77N16.shared_nn from A77N16
variable {N p : ℕ}

def marks (N p : ℕ) := (N-p).primeFactors.filter fun q ↦ size N q < 1/3
def excess (N p : ℕ) := ((marks N p).card - 2 : ℕ)
def refund (N : ℕ) := ∑ p ∈ V20.survivors N, (excess N p : ℝ)
def debit (N : ℕ) := M N - refund N

theorem clipped (N : ℕ) :
    debit N = ∑ p ∈ V20.survivors N, ((min (marks N p).card 2 : ℕ):ℝ) := by
  unfold debit M refund
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  change ((marks N p).card:ℝ) - (excess N p:ℝ) = _
  rw [← Nat.cast_sub (show excess N p ≤ (marks N p).card from Nat.sub_le _ _)]
  congr 1
  unfold excess
  omega

theorem transfer (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card : ℝ) ≤
      2 * (D12 N : ℝ) + debit N + ((T N).card:ℝ) + 2 * H N / 10^107 := by
  have h : (∑ _p ∈ Base57.clean N, (2 : ℝ)) ≤
      ∑ p ∈ Base57.clean N, (2 * (if Two (N-p) then (1 : ℝ) else 0) +
        (min (marks N p).card 2 : ℕ) +
        (if ¬ Two (N-p) ∧ (marks N p).card < 2 then (1 : ℝ) else 0)) := by
    refine sum_le_sum fun p hp ↦ ?_
    by_cases htwo : Two (N-p)
    · simp only [htwo, not_true, false_and, ite_true, ite_false, mul_one, add_zero]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    by_cases hf : (marks N p).card < 2
    · have ht : p ∈ T N := mem_filter.mpr ⟨hp, htwo, hf⟩
      have h1 : (marks N p).card = 1 := (C89N03.T_ranks hn ht).2
      norm_num [htwo,h1]
    rw [ite_eq_right htwo, ite_eq_right (fun h ↦ hf h.2), min_eq_right (le_of_not_gt hf)]
    norm_num
  rw [sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ), sum_add_distrib,
    sum_add_distrib, ← mul_sum, sum_boole, sum_boole] at h
  change _ ≤ _ + ((T N).card : ℝ) at h
  have hd : (((Base57.clean N).filter fun p ↦ Two (N-p)).card : ℝ) ≤ (D12 N : ℝ) := by
    apply Nat.cast_le.mpr
    refine card_le_card ?_
    intro p hp
    obtain ⟨hc, ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hc).2).1, ht⟩
  have hm : (∑ p ∈ Base57.clean N, ((min (marks N p).card 2 : ℕ):ℝ)) ≤ debit N := by
    rw [clipped]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ ↦ Nat.cast_nonneg _
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hrem : V20.survivors N \ Base57.clean N ⊆ Exceptions.removed N := by
    intro p hp
    obtain ⟨hv, hc⟩ := mem_sdiff.mp hp
    have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hv).1).1
    exact by_contra fun h ↦ hc (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hpr, h⟩⟩)
  have herr : ((V20.survivors N \ Base57.clean N).card : ℝ) ≤ H N / 10^107 :=
    (Nat.cast_le.mpr (card_le_card hrem)).trans (Exceptions.removed_card hn)
  have hcard : ((V20.survivors N \ Base57.clean N).card : ℝ) +
      ((Base57.clean N).card : ℝ) = ((V20.survivors N).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  linarith only [h,hd,hm,herr,hcard]

theorem retained (hn : threshold ≤ N) (he : Even N) :
    0.713986464858148740117 * H N + 3.010888361191605 * (H N / log N) +
      refund N / 2 < (D12 N : ℝ) := by
  have ht := Shift89.bounded hn he (D89N04.region_count_grid hn)
  have hm := D89N01.joint hn he
  change _ < 2 * ((V20.survivors N).card:ℝ) - M N at hm
  have h := transfer hn
  unfold debit at h
  linarith only [ht,hm,h,P13.hpos (above hn)]

theorem contained (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (start N p).card + Base60.b N p ≤ (marks N p).card := by
  let B := (A81N07.left N).filter fun q ↦ q ∣ N-p
  have hb : B.card = Base60.b N p := Article169.A81N07.side_cnt hn hp
  have hd : Disjoint (start N p) B := by
    refine disjoint_left.mpr fun q h g ↦ ?_
    exact (BM19.start_size h).2.not_ge (Article169.A81N07.facts hn (mem_filter.mp g).1).2.2.1
  have hz := (zero_lt_one.trans (mem_filter.mp hp).2.1).ne'
  rw [← hb, ← card_union_of_disjoint hd]
  refine card_le_card fun q hq ↦ ?_
  rcases mem_union.mp hq with h|h
  · have pr := (Prime55.facts hn (mem_filter.mp (mem_filter.mp h).1).1).1
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,(mem_filter.mp h).2,hz⟩,
      (BM19.start_size h).2.trans (by norm_num)⟩
  obtain ⟨hr,hq⟩ := mem_filter.mp h
  obtain ⟨pr,_,_,hu⟩ := Article169.A81N07.facts hn hr
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,hq,hz⟩,hu.trans (by norm_num)⟩

private theorem test : ∀ k ∈ range 12, k.choose 3 ≤ k-2 + 2*k.choose 4 := by
  decide +kernel

theorem raw (hn : threshold ≤ N) :
    Base58.triples N ≤ refund N + 2 * Quartic70.fourth N := by
  simp only [Base58.triples,refund,Quartic70.fourth,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hb := Article169.R70A15.budget hp
  have hc := contained hn hp
  have h := test (start N p).card (mem_range.mpr (by omega))
  have hx : (start N p).card.choose 3 ≤ excess N p + 2*(start N p).card.choose 4 := by
    unfold excess
    omega
  exact_mod_cast hx

theorem pure (hn : threshold ≤ N) (he : Even N) :
    0.007499857239357 * H N ≤ Base58.triples N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := A85N12.lower_error a hn he
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold A85N12.fee at ht
  have hp := P13.hpos (above hn)
  linarith only [ht,ha,A85N12.split_net a,hx 1,hx 2,hx 4,hp,
    div_nonneg hp.le (log_natCast_nonneg N),Article169.A77N16.exact0 hn he,
    Article169.A77N16.shared_nn N,A81N18.Reserve.third_nn N]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.71592366823815 * H N < (D12 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [retained hn he,raw hn,pure hn he,(B89N19.moments hn he).2,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms chen

section Tail
open C86N05 (strip)
open A88N05 (region abovePrimes partners)
open private Article169.C89N04.ys Article169.C89N04.row Article169.C89N04.row_nonneg
  Article169.C89N04.count from C89N04
open private Article169.D89N04.node Article169.D89N04.X Article169.D89N04.price
  Article169.D89N04.cell_bound Article169.D89N04.price_sum from D89N04
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15
open private Article169.A76N10.cut from A76N10
local notation "node" => Article169.D89N04.node
local notation "price" => Article169.D89N04.price
local notation "row" => Article169.C89N04.row
local notation "ys" => Article169.C89N04.ys
def tailT (N : ℕ) := (T N).filter fun p ↦ (start N p).card = 0
def tailS (N : ℕ) :=
  ((strip N (node 2064) (1/3)).sigma (ys N)).image C86N05.mulPair

theorem tail_embedding (hn : threshold ≤ N) :
    tailT N ⊆ A88N05.outputs (Shift89.restrict (tailS N) N) (Shift89.third N) N := by
  intro p hp
  obtain ⟨htp,hzero⟩ := mem_filter.mp hp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,hb,hc,_⟩ := C89N03.T_factors hn htp
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hv := (mem_inter.mp (mem_filter.mp htp).1).1
  have hpool := (mem_filter.mp hv).1
  have hp' : p ∈ primes N := (mem_filter.mp hpool).1
  have hr' : 0.105 ≤ size N r := by
    by_contra! hu
    have hd : r ∣ N-p := eq ▸ dvd_mul_of_dvd_left (dvd_mul_right r s) t
    have hband : r ∈ J12a.band N 0 := by
      rw [BD11.band_eq hn (by decide : 0 < 16)]
      rw [show Range52.edge 0 = ordinary by norm_num [Range52.edge,Tables.edges,List.getD,ordinary],
        show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]]
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        (Nat.lt_ceil.mpr ((Article169.A76N10.cut hn pr).mpr hu)),pr⟩,?_⟩,
        F11.not_dvd_of_hit hpool pr hd⟩
      intro h
      exact ha.not_gt ((Article169.A76N10.cut hn pr).mp
        (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp h).1)))
    exact (card_pos.mpr ⟨r,mem_filter.mpr ⟨hband,hd⟩⟩ : 0 < (start N p).card).ne' hzero
  apply Shift89.enter hn hp' pr ps pt (by linarith only [hr']) hc hst eq
  have hlo : node 2064 ≤ 0.105 := by norm_num [Article169.D89N04.node,Article169.D89N04.X]
  have hst' := Shift89.below hn pr ps hst hle
  exact mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨hr,hlo.trans hr',hb.le⟩,
    mem_filter.mpr ⟨hs,hc,show size N s ≤ (1-size N r)/2 by linarith only [hst']⟩⟩,rfl⟩

set_option maxHeartbeats 20000000 in
private theorem prefix_sum : A88N15.accumulate price 2064 = 111660187525 := by
  decide +kernel

private theorem tail_sum :
    (∑ i ∈ range 26236, (price (2064+i):ℝ)) = 462449207237 := by
  have h := sum_range_add (fun i ↦ (price i:ℝ)) 2064 26236
  change (∑ i ∈ range 28300, (price i:ℝ)) = _ at h
  rw [Article169.A88N15.sum_acc,Article169.D89N04.price_sum,
    Article169.A88N15.sum_acc,prefix_sum] at h
  push_cast at h
  linarith only [h]

theorem tail_grid (hn : threshold ≤ N) :
    ((region (tailS N) (abovePrimes N (1/3)) N).card : ℝ) ≤
      0.462449207237 * ((N:ℝ) / log N) := by
  have heq : (region (tailS N) (abovePrimes N (1/3)) N).card =
      ∑ m ∈ tailS N, (partners (abovePrimes N (1/3)) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ tailS N, Article169.C89N04.count N m) ≤ _
  refine (sum_image_le_of_nonneg (f := Article169.C89N04.count N)
    (fun _ _ ↦ Nat.cast_nonneg _)).trans ?_
  rw [sum_sigma]
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  have h := Article169.A88N15.cover (Article169.C89N04.row_nonneg N)
    (fun i ↦ node (2064+i)) (strip N) hsub 26236 (by decide)
  rw [show node (2064+26236) = 1/3 by norm_num [Article169.D89N04.node,Article169.D89N04.X]] at h
  refine h.trans ?_
  have h' := sum_le_sum (s := range 26236) fun i hi ↦
    Article169.D89N04.cell_bound hn (i:=2064+i) (by have := mem_range.mp hi; omega)
  rw [← sum_mul,← sum_div,tail_sum] at h'
  refine h'.trans_eq ?_
  norm_num

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) ≤ (8.001617522 * 0.462449207237 + 1/10^99) * H N :=
  Shift89.cap hn he (tail_embedding hn) (tail_grid hn)

#print axioms tail_bound
end Tail

section Quadratic
open BQ16 (diag cross countAt)
open private Article169.A79N03.first from A79N03
open private Article169.A77N17.new01 Article169.A77N17.new02 Article169.A77N17.new04
  Article169.A77N17.new05 Article169.A77N17.new06 Article169.A77N17.new07 from A77N17
open private Article169.A81N17.mix08 Article169.A81N17.mix09 Article169.A81N17.mix010 from A81N17
open private Article169.A78N06.block_cross from A78N06
open private Article169.Next75A17.base_id Article169.Next75A17.fee from Next75A17
open private Article169.A80N17.cellErr Article169.A80N17.expanded from A80N17
open private Article169.A77N06.grid Article169.A77N06.fibers from A77N06
open private Article169.A85N04.widened from A85N04

def pairs (N : ℕ) := 2 * diag N 0 + ∑ i ∈ range 10, cross N 0 (i+1)

open private Article169.A81N17.cells_le Article169.A81N17.cell_nn from A81N17
local notation "pairFee" => Article169.Next75A17.fee
local notation "cellFee" => Article169.A80N17.cellErr

/-- Pay the diagonal twice and each distinct off-diagonal tag just once. -/
private theorem disjoint_tags (N : ℕ) :
    2 * pairFee N 0 + pairFee N 1 + pairFee N 4 + pairFee N 14 +
      pairFee N 15 + pairFee N 16 + pairFee N 17 ≤ 2 * Next75A17.pairErr N := by
  simp only [Article169.Next75A17.fee,Next75A17.pairErr,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  have h : 0 ≤ BG08.loss N (BE07.radius N) t := abs_nonneg _
  split_ifs <;> first | omega | linarith only [h]

private theorem marginal (N : ℕ) :
    Next75A17.pairErr N + cellFee N 0 8 + cellFee N 0 9 + cellFee N 0 10 ≤
      A80N17.wideErr N := by
  have hc := Article169.A81N17.cell_nn N
  linarith only [Article169.A81N17.cells_le N,hc 1 4,hc 1 5,hc 1 6,hc 2 4,hc 2 5,
    hc 1 7,hc 2 6,hc 1 8,hc 1 3,hc 2 3,hc 1 9]

theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    1.69997905 * H N + 4 * A78N17.plus00 N - 3 * A80N17.wideErr N ≤ pairs N := by
  have hw (i : ℕ) (hi : (0,i) ∈ Article169.A77N06.grid) :
      Article169.A80N17.cellErr N 0 i ≤ A80N17.wideErr N := by
    unfold Article169.A80N17.cellErr A80N17.wideErr Article169.A80N17.expanded
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
    intro t ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨(0,i),hi,ht⟩)
  have hx (j : ℕ) (hj : j ∈ Ico 3 12) := Article169.A78N06.block_cross hj N
  have hp := P13.hpos (above hn)
  unfold pairs
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd]
  linarith only [Article169.Next75A17.base_id N,D89N01.Density.base_tight hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N),A78N17.price00 hn he,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,C86N06.mix03 hn he,
    Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,
    Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,
    Article169.A81N17.mix08 hn he,Article169.A81N17.mix09 hn he,Article169.A81N17.mix010 hn he,
    hx 4 (by decide),hx 5 (by decide),hx 6 (by decide),hx 7 (by decide),
    disjoint_tags N,marginal N,Article169.A85N04.widened N,hw 3 (by decide)]

theorem net (hn : threshold ≤ N) (he : Even N) :
    4 * A78N17.plus00 N - 0.733652681681 * H N ≤ pairs N - J12a.bandCount N 0 := by
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [pair_price hn he,Article169.A79N03.first hn he,A85N04.error_budget hn he,
    h1,h3,P13.hpos (above hn)]
#print axioms net

open private Article169.BN16.length_le from Route58.N16

def more (N p : ℕ) := ∑ i ∈ range 10, countAt N p (i+1)

private theorem occupancy (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (start N p).card + more N p ≤ (marks N p).card ∧
    (start N p).card + more N p ≤ 11 := by
  have e : (start N p).card + more N p = ∑ i ∈ range 11, countAt N p i := by
    rw [show 11 = 10+1 by rfl,sum_range_succ',add_comm]
    rfl
  rw [e]
  constructor
  · let F := fun i ↦ (J12a.band N i).filter fun q ↦ q ∣ N-p
    have hd : Set.PairwiseDisjoint (↑(range 11)) F := by
      intro i _ j _ hij
      refine disjoint_left.mpr fun q hi hj ↦ hij ?_
      exact (mem_filter.mp (mem_filter.mp hi).1).2.symm.trans
        (mem_filter.mp (mem_filter.mp hj).1).2
    change ∑ i ∈ range 11, (F i).card ≤ _
    rw [← card_biUnion hd]
    refine card_le_card fun q hq ↦ ?_
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
    obtain ⟨hq,hdiv⟩ := mem_filter.mp hi
    have hl := (mem_filter.mp hq).1
    have pr := (Prime55.facts hn hl).1
    have hu := (I17.late_range hn (mem_filter.mp hl).1).2
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,hdiv,(zero_lt_one.trans (mem_filter.mp hp).2.1).ne'⟩,hu.trans (by norm_num)⟩
  · have hcount (s : List ℕ) : (∑ i ∈ range 11, s.count i) ≤ s.length := by
      induction s with
      | nil => simp
      | cons i s ih =>
        simp only [List.count_cons,beq_iff_eq,List.length_cons,sum_add_distrib]
        by_cases hi : i ∈ range 11
        · simpa [hi] using (show (∑ j ∈ range 11, s.count j) + (if i ∈ range 11 then 1 else 0)
            ≤ s.length + 1 by rw [ite_eq_left hi]; omega)
        simp [hi]
        omega
    refine le_trans (le_of_eq ?_) ((hcount _).trans (Article169.BN16.length_le hp))
    exact sum_congr rfl fun i hi ↦ BN01.band_card hp ((mem_range.mp hi).trans (by decide))

private theorem table : ∀ a ∈ range 12, ∀ b ∈ range 12, a+b ≤ 11 →
    2*a.choose 2 + a*b + (if a+b = 1 ∧ a ≠ 0 then 1 else 0) ≤
      a + 3*(a+b-2) + 9*a.choose 4 := by decide +kernel

def pairAt (N p : ℕ) : ℝ :=
  2 * ((start N p).card.choose 2:ℝ) + ((start N p).card:ℝ) * more N p

theorem row_bound (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ T N then (1:ℝ) else 0) ≤
      ((start N p).card:ℝ) + 3 * excess N p + 9 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  obtain ⟨h1,h2⟩ := occupancy hn hp
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) h2
  have hr : 2*(start N p).card.choose 2 + (start N p).card * more N p +
      (if p ∈ T N then 1 else 0) ≤
      (start N p).card + 3 * excess N p + 9 * (start N p).card.choose 4 +
      (if p ∈ tailT N then 1 else 0) := by
    have hi : p ∈ tailT N ↔ p ∈ T N ∧ (start N p).card = 0 := mem_filter
    have hx : p ∈ T N → (marks N p).card = 1 := fun h ↦ (C89N03.T_ranks hn h).2
    unfold excess
    by_cases hT : p ∈ T N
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
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] using hr'

theorem pair_eq (N : ℕ) : pairs N = ∑ p ∈ V20.survivors N, pairAt N p := by
  unfold pairs BQ16.diag BQ16.cross pairAt more
  rw [sum_comm (s:=range 10),mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [Nat.cast_sum,mul_sum]
  rfl

theorem combined (hn : threshold ≤ N) :
    pairs N + ((T N).card:ℝ) ≤ J12a.bandCount N 0 + 3 * refund N +
      9 * Quartic70.fourth N + ((tailT N).card:ℝ) := by
  have h := sum_le_sum fun p hp ↦ row_bound hn hp
  have hs : T N ⊆ V20.survivors N := (filter_subset _ _).trans inter_subset_left
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',← pair_eq,BM13.count] at h
  exact h

theorem quadratic_chen (hn : threshold ≤ N) (he : Even N) :
    0.73790228 * H N + 2/3 * A78N17.plus00 N < (D12 N:ℝ) := by
  have ht := Shift89.bounded hn he (D89N04.region_count_grid hn)
  have hm := D89N01.joint_lower hn he
  change _ < 2 * ((V20.survivors N).card:ℝ) - M N at hm
  have h := transfer hn
  unfold debit at h
  linarith only [ht,hm,h,tail_bound hn he,combined hn,net hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

#print axioms combined
#print axioms quadratic_chen

/-- The true difference between the measured quadratic and the row budget. -/
def unused (N : ℕ) := J12a.bandCount N 0 + 3 * refund N + 9 * Quartic70.fourth N +
  ((tailT N).card:ℝ) - pairs N - ((T N).card:ℝ)

theorem unused_nonneg (hn : threshold ≤ N) : 0 ≤ unused N := by
  unfold unused
  linarith only [combined hn]

/-- A signed first-moment correction. The remaining triple bill uses
two copies of the full support and one copy of the shortened support. -/
def signedM (N : ℕ) := M N + (J12a.bandCount N 0 - pairs N) / 3 + 3 * Quartic70.fourth N

theorem signed_transfer (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card:ℝ) + unused N / 3 ≤
      2 * (D12 N:ℝ) + signedM N + (2*((T N).card:ℝ) + (tailT N).card)/3 +
      2 * H N / 10^107 := by
  have h := transfer hn
  unfold debit at h
  unfold signedM unused
  linarith only [h]

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    0.7379022822201 * H N + (unused N + 4 * A78N17.plus00 N)/6 +
      3.010888361191605 * (H N / log N) < (D12 N:ℝ) := by
  have ht := Shift89.bounded hn he (D89N04.region_count_grid hn)
  have hm := D89N01.joint hn he
  change _ < 2 * ((V20.survivors N).card:ℝ) - M N at hm
  have h := signed_transfer hn
  unfold signedM at h
  linarith only [ht,hm,h,tail_bound hn he,net hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem unconditional (hn : threshold ≤ N) (he : Even N) :
    0.7379022822201 * H N < (D12 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [sharp hn he,unused_nonneg hn,A78N17.plus_nonneg N,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem log_cut :
    log ((1-0.476957110116899562)/0.476957110116899562) ≤ 0.092236897178984733 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476957110116899562) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000404067 * H N < (D 0.9118891 N:ℝ) := by
  have h := unconditional hn he
  rw [P01.split 0.9118891,Nat.cast_add] at h
  have ht := Fine89.excluded hn he (b:=0.9118891) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) log_cut
  linarith only [h,ht,P13.hpos (above hn)]

theorem one_plus_1p9118891 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.9118891 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms signed_transfer
#print axioms sharp
#print axioms unconditional
#print axioms count
#print axioms one_plus_1p9118891

/-- Downward correction to the upper envelope of M. -/
def firstReturn (N : ℕ) :=
  1.53283808539652 * BE11.base N + 5.04e-13 * H N - M N

theorem firstReturn_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ firstReturn N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  exact sub_nonneg.mpr ((C89N02.transfer hn he).trans
    (add_le_add (mul_le_mul_of_nonneg_right (C89N02.grid hn) hb) le_rfl))

theorem firstReturn_eq (N : ℕ) :
    firstReturn N =
      (1.53283808539652 - ∑ q ∈ C89N02.marks N, C89N02.term N q) * BE11.base N +
      5.04e-13 * H N + ∑ q ∈ C89N02.marks N,
        (C89N02.term N q * BE11.base N - S14.count N q) := by
  have hm : M N = ∑ q ∈ C89N02.marks N, S14.count N q := C89N02.count_eq N
  rw [firstReturn,hm,sum_sub_distrib,← sum_mul]
  ring

theorem true_remainder (hn : threshold ≤ N) (he : Even N) :
    0.7379022822201 * H N + (unused N + 4 * A78N17.plus00 N + 3 * firstReturn N)/6 +
      3.010888361191605 * (H N / log N) < (D12 N:ℝ) := by
  have ht := Shift89.bounded hn he (D89N04.region_count_grid hn)
  have h := signed_transfer hn
  have hr := D89N01.root hn he
  have hp := P13.hpos (above hn)
  unfold signedM at h
  unfold firstReturn
  unfold BE11.base at hr ⊢
  linarith only [ht,hr,h,tail_bound hn he,net hn he,D89N01.Density.base_tight hn he,
    (B89N19.moments hn he).2,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms firstReturn_nn
#print axioms firstReturn_eq
#print axioms true_remainder
end Quadratic
end Article169.A90N08
