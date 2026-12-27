import Fine90
import Ledger90

/-! The first eleven bands cannot have occupancy (4,7).
The product of distinct marked primes still divides the complement
when the latter is not squarefree. This lowers the fourth moment cost. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.B90N16
open Finset Real Sift Charge55 Anchor57
open A90N18 (Y marksAt M core wing)
open A90N08 (pairAt more pair_eq)
open BQ16 (countAt)
open Clip90 (saved)
open Tail90 (tailT)
open V04 (size)
open private Article169.Anchor90.occupancy from Anchor90
open private Article169.Next75A18.limits from Next75A18
variable {N p : ℕ}

theorem budget (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    87*(start N p).card + 105*more N p ≤ 1000 := by
  let F := fun i ↦ (J12a.band N i).filter fun q ↦ q ∣ N-p
  let S := (range 11).biUnion F
  have hd : Set.PairwiseDisjoint (↑(range 11)) F := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun q hi hj ↦ hij ?_
    exact (mem_filter.mp (mem_filter.mp hi).1).2.symm.trans
      (mem_filter.mp (mem_filter.mp hj).1).2
  have hpos := zero_lt_one.trans (mem_filter.mp hp).2.1
  have hs : S ⊆ (N-p).primeFactors := by
    intro q hq
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
    obtain ⟨hq,hdiv⟩ := mem_filter.mp hi
    exact Nat.mem_primeFactors.mpr
      ⟨(Prime55.facts hn (mem_filter.mp hq).1).1,hdiv,hpos.ne'⟩
  have hq (q : ℕ) (h : q ∈ S) : 0 < q := (Nat.prime_of_mem_primeFactors (hs h)).pos
  have h1 : (∏ r ∈ S, r) ∣ N-p :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd (N-p))
  have hsum : ∑ q ∈ S, size N q ≤ 1 := by
    unfold size
    rw [← sum_div,div_le_iff₀ (by linarith only [Grid80.tall hn] : 0 < log N),one_mul,
      ← Real.log_prod (fun r hr => (Nat.cast_pos (α:=ℝ) |>.mpr (hq r hr)).ne')]
    apply log_le_log (prod_pos fun r hr => Nat.cast_pos.mpr (hq r hr))
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr ((Nat.le_of_dvd hpos h1).trans (Nat.sub_le N p))
  have h0 : 0.087 * ((start N p).card:ℝ) ≤ ∑ q ∈ F 0, size N q := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q h => ?_
    have hl := (Article169.Next75A18.limits hn (by decide : 0 < 16) (mem_filter.mp h).1).1
    norm_num [Range52.edge,Tables.edges,List.getD] at hl
    linarith
  have h2 : 0.105 * (more N p:ℝ) ≤ ∑ i ∈ range 10, ∑ q ∈ F (i+1), size N q := by
    rw [more,Nat.cast_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    change 0.105 * ((F (i+1)).card:ℝ) ≤ _
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q h => ?_
    have hi := mem_range.mp hi
    have hl := (Article169.Next75A18.limits hn (by omega : i+1 < 16) (mem_filter.mp h).1).1
    interval_cases i <;> norm_num [Range52.edge,Tables.edges,List.getD] at hl <;> linarith only [hl]
  unfold S at hsum
  rw [sum_biUnion hd,show 11 = 10+1 by rfl,sum_range_succ'] at hsum
  have h : 87*((start N p).card:ℝ) + 105*(more N p:ℝ) ≤ 1000 := by
    linarith only [hsum,h0,h2]
  exact_mod_cast h

private theorem table : ∀ a ∈ range 12, ∀ b ∈ range 12, 87*a+105*b ≤ 1000 →
    2*a.choose 2 + a*b + (if a+b = 1 ∧ a ≠ 0 then 1 else 0) ≤
      a + 3*(a+b-2) + 8*a.choose 4 := by decide +kernel

theorem row_bound (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 8 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  obtain ⟨h1,h2⟩ := Article169.Anchor90.occupancy hn hp
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) (budget hn hp)
  have hr : 2*(start N p).card.choose 2 + (start N p).card * more N p +
      (if p ∈ wing N Y then 1 else 0) ≤
      (start N p).card + 3 * Anchor90.excess N p + 8 * (start N p).card.choose 4 +
      (if p ∈ tailT N then 1 else 0) := by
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
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] using hr'

theorem combined (hn : threshold ≤ N) :
    A90N08.pairs N + ((wing N Y).card:ℝ) ≤ J12a.bandCount N 0 + 3 * saved N Y +
      8 * Quartic70.fourth N + ((tailT N).card:ℝ) := by
  have h := sum_le_sum fun p hp ↦ row_bound hn hp
  unfold Anchor90.excess at h
  unfold saved
  have hs : wing N Y ⊆ V20.survivors N := (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',← pair_eq,BM13.count] at h
  exact h


theorem weighted (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3 ≤
      2 * (D12 N:ℝ) + (2 * ((wing N Y).card:ℝ) + (tailT N).card)/3 +
      2 * ((core N Y).card:ℝ) + 8/3 * Quartic70.fourth N + 2 * H N / 10^107 := by
  linarith only [Clip90.chen_cut hn Y,Clip90.split N Y,combined hn]

/- The first retained point is the midpoint of cell 2064.
The count from that point to the next mesh boundary has only half the width. -/
open private Article169.E90N01.scale from E90N01
open C86N05 (strip)
open A88N05 (region abovePrimes partners)
open private Article169.E90N01.ys Article169.E90N01.row Article169.E90N01.row_nonneg
  Article169.E90N01.count from E90N01
open private Article169.E90N01.node Article169.E90N01.X Article169.E90N01.price
  Article169.E90N01.cell_bound Article169.E90N01.price_sum from E90N01
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15
open private Article169.A76N10.cut from A76N10
local notation "node" => Article169.E90N01.node
local notation "price" => Article169.E90N01.price
local notation "row" => Article169.E90N01.row
local notation "ys" => Article169.E90N01.ys
open private Article169.E90N01.scale_nn Article169.E90N01.row_bound
  Article169.E90N01.G Article169.E90N01.major Article169.E90N01.G_bounds
  Article169.E90N01.line Article169.E90N01.J Article169.E90N01.J_bounds
  Article169.E90N01.value Article169.E90N01.center Article169.E90N01.Z
  Article169.E90N01.mass from E90N01
open private Article169.Tail90.tail_sum from Tail90
local notation "G" => Article169.E90N01.G
local notation "sc" => Article169.E90N01.scale
local notation "W" => C86N05.W

private theorem first_cell : price 2064 = 529761604749 := by decide +kernel

lemma half_cell (hn : threshold ≤ N) :
    (∑ r ∈ strip N 0.105 (node 2065), row N r) ≤ sc N * (264880807424.5/10^16) := by
  have hz : Article169.E90N01.center 2064 = 0.105 := by
    norm_num [Article169.E90N01.center,Article169.E90N01.Z]
  have hG := Article169.E90N01.value (by decide : 2064 < 27100)
  rw [hz,first_cell] at hG
  have hg := Article169.E90N01.G_bounds (by norm_num : (0.087:ℝ) ≤ 0.105) (by norm_num)
  have hj := (Article169.E90N01.J_bounds (by norm_num : (0.087:ℝ) ≤ 0.105) (by norm_num)).1
  have step : node 2065 = 0.105 + 1/229800 := by
    norm_num [Article169.E90N01.node,Article169.E90N01.X]
  have hm := Article169.E90N01.mass hn (S:=strip N 0.105 (node 2065))
    (a:=0.105) (b:=node 2065) (by norm_num) (by linarith) (Subset.refl _)
  have hq : (∑ r ∈ strip N 0.105 (node 2065), W N r) * (G 0.105 + 0.00000007)
        ≤ 264880807424.5/10^16 := by
    refine (mul_le_mul_of_nonneg_right hm (by linarith only [hg.1])).trans ?_
    rw [step,A88N10.eps]
    push_cast at hG
    linarith only [hG,hg.2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (Article169.E90N01.scale_nn N))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp hr
  have ha : 0.087 ≤ size N r := by linarith
  have hb : size N r ≤ 371/1149 := by linarith
  refine (Article169.E90N01.row_bound hn hr ha hb).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (A88N10.W_nn _ _))
      (Article169.E90N01.scale_nn N))
  refine (Article169.E90N01.major (by norm_num : (0.087:ℝ) ≤ 0.105)
    (by norm_num) ha hb (by linarith) (by linarith)).trans ?_
  unfold Article169.E90N01.line
  linarith only [mul_nonneg hj (sub_nonneg.mpr hl)]

def tailS (N : ℕ) :=
  ((strip N 0.105 (371/1149)).sigma (ys N)).image C86N05.mulPair

theorem tail_embedding (hn : threshold ≤ N) :
    tailT N ⊆ A88N05.outputs (Move90.restrict (tailS N) N) (Move90.high N) N := by
  intro p hp
  obtain ⟨htp,hzero⟩ := mem_filter.mp hp
  obtain ⟨hw, hw1⟩ := mem_filter.mp htp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,_,hc,_,hl⟩ := A90N18.factors hn A90N18.Y_safe hw
  have hb := hl hw1
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hv := (mem_inter.mp (mem_filter.mp hw).1).1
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
  apply Move90.enter hn hp' pr ps pt (by linarith only [hr']) hc hst eq
  have hst' := Shift89.below hn pr ps hst hle
  exact mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨hr,hr',hb.le⟩,
    mem_filter.mpr ⟨hs,hc,show size N s ≤ (1-size N r)/2 by linarith only [hst']⟩⟩,rfl⟩

private theorem right_sum :
    (∑ i ∈ range 25035, (price (2065+i):ℝ)) = 5378293866500123 := by
  have h := Article169.Tail90.tail_sum
  rw [show 25036 = 25035+1 by rfl,sum_range_succ',Nat.add_zero,first_cell] at h
  simp only [show ∀ i : ℕ, 2064+(i+1) = 2065+i from fun i => by omega] at h
  push_cast at h
  linarith only [h]

theorem tail_grid (hn : threshold ≤ N) :
    ((region (tailS N) (abovePrimes N (371/1149)) N).card : ℝ) ≤
      0.53785589500964260589500910475 * ((N:ℝ) / log N) := by
  have heq : (region (tailS N) (abovePrimes N (371/1149)) N).card =
      ∑ m ∈ tailS N, (partners (abovePrimes N (371/1149)) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ tailS N, Article169.E90N01.count N m) ≤ _
  refine (sum_image_le_of_nonneg (f := Article169.E90N01.count N)
    (fun _ _ ↦ Nat.cast_nonneg _)).trans ?_
  rw [sum_sigma]
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  have h := Article169.A88N15.cover (Article169.E90N01.row_nonneg N)
    (fun i ↦ node (2065+i)) (strip N) hsub 25035 (by decide)
  rw [show node (2065+25035) = 371/1149 by norm_num [Article169.E90N01.node,Article169.E90N01.X]] at h
  refine (A88N10.cut_sum N (Article169.E90N01.row N)
    (by norm_num [Article169.E90N01.node,Article169.E90N01.X] : (0.105:ℝ) ≤ node 2065)
    (by norm_num [Article169.E90N01.node,Article169.E90N01.X] : node 2065 ≤ 371/1149)
    (fun r _ => Article169.E90N01.row_nonneg N r)).trans ?_
  have h' := sum_le_sum (s := range 25035) fun i hi ↦
    Article169.E90N01.cell_bound hn (i:=2065+i) (by have := mem_range.mp hi; omega)
  rw [← mul_sum,← sum_div,sum_add_distrib,right_sum,sum_const,card_range,nsmul_eq_mul] at h'
  refine (add_le_add (half_cell hn) (h.trans h')).trans_eq ?_
  unfold Article169.E90N01.scale
  norm_num
  ring

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) ≤ (8.000033196 * 0.53785589500964260589500910475 + 1/10^99) * H N :=
  Move90.cap hn he (tail_embedding hn) (tail_grid hn)


#print axioms half_cell
#print axioms tail_bound
theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76229643158478689359 * H N + 2/3 * A78N17.plus00 N < (D12 N:ℝ) := by
  linarith only [A90N18.joint_lower hn he,weighted hn,A90N08.net hn he,
    New90.wing_cap hn he,New90.core_cap hn he,tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76229643158478689359 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N]


#print axioms budget
#print axioms signed
#print axioms chen
theorem log_cut :
    log ((1-0.476196450404551845283)/0.476196450404551845283) ≤ 0.09528622865064257038 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476196450404551845283) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000343925800004 * H N < (D 0.90911268312773951 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.90911268312773951, Nat.cast_add] at h
  have h' := Fine89.excluded hn he (b:=0.90911268312773951) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.90911268312773951 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p90911268312773951 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90911268312773951 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p90911268312773951

/-- Only the squarefree original rows pay for the two-prime count. -/
def fresh (N : ℕ) := (Base57.clean N).filter fun p => Two (N-p)
open Clip90 (debit)
theorem clean_fresh (N : ℕ) (y : ℝ) :
    2 * ((Base57.clean N).card : ℝ) ≤
      2 * ((fresh N).card : ℝ) + debit N y + ((wing N y).card : ℝ) + 2 * ((core N y).card : ℝ) := by
  let f (p : ℕ) := min (marksAt N p y) 2
  have h : (∑ _p ∈ Base57.clean N, (2 : ℝ)) ≤
      ∑ p ∈ Base57.clean N, (2 * (if Two (N-p) then (1 : ℝ) else 0) +
        (f p : ℝ) + (if p ∈ wing N y then (1 : ℝ) else 0) +
        2 * (if p ∈ core N y then (1 : ℝ) else 0)) := by
    refine sum_le_sum fun p hp => ?_
    by_cases htwo : Two (N-p)
    · rw [ite_eq_left htwo,mul_one]
      exact ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right htwo,mul_zero,zero_add]
    by_cases hf : f p < 2
    · have ht : p ∈ A90N18.tail N y := mem_filter.mpr ⟨hp, htwo, by unfold f at hf; omega⟩
      rcases (show f p = 0 ∨ f p = 1 by omega) with h0|h1
      · rw [ite_eq_left (show p ∈ core N y from mem_filter.mpr ⟨ht,by unfold f at h0; omega⟩),mul_one]
        exact le_add_of_nonneg_left (by positivity)
      rw [ite_eq_left (show p ∈ wing N y from mem_filter.mpr ⟨ht,by unfold f at h1; omega⟩),h1]
      exact le_trans (by norm_num : (2:ℝ) ≤ ((1:ℕ):ℝ) + 1) (le_add_of_nonneg_right (by positivity))
    have hl : (2:ℝ) ≤ f p := by exact_mod_cast le_of_not_gt hf
    exact (hl.trans (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  have hw : (Base57.clean N).filter (fun p => p ∈ wing N y) = wing N y :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (Subset.trans (filter_subset _ _) (filter_subset _ _)))
  have hk : (Base57.clean N).filter (fun p => p ∈ core N y) = core N y :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (Subset.trans (filter_subset _ _) (filter_subset _ _)))
  rw [sum_const,nsmul_eq_mul,mul_comm _ (2 : ℝ),sum_add_distrib,sum_add_distrib,
      sum_add_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole,sum_boole,hw,hk] at h
  have hm : (∑ p ∈ Base57.clean N, (f p : ℝ)) ≤ debit N y :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _

  unfold fresh
  linarith only [h, hm]

theorem fresh_cut (hn : threshold ≤ N) (y : ℝ) :
    2 * ((V20.survivors N).card : ℝ) ≤
      2 * ((fresh N).card : ℝ) + debit N y + ((wing N y).card : ℝ) +
      2 * ((core N y).card : ℝ) + 2 * H N / 10^107 := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hrem : V20.survivors N \ Base57.clean N ⊆ Exceptions.removed N := by
    intro p hp
    obtain ⟨hv, hc⟩ := mem_sdiff.mp hp
    have hpr : p ∈ primes N := (mem_filter.mp (mem_filter.mp hv).1).1
    exact by_contra fun h => hc (mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨hpr, h⟩⟩)
  have herr : ((V20.survivors N \ Base57.clean N).card : ℝ) ≤ H N / 10^107 :=
    (Nat.cast_le.mpr (card_le_card hrem)).trans (Exceptions.removed_card hn)
  have hcard : ((V20.survivors N \ Base57.clean N).card : ℝ) +
      ((Base57.clean N).card : ℝ) = ((V20.survivors N).card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub

  linarith only [hcard,herr,clean_fresh N y]



theorem fresh_chen (hn : threshold ≤ N) (he : Even N) :
    0.76229643158478689359 * H N + 2/3 * A78N17.plus00 N +
      3.38155580302465 * (H N / log N) < ((fresh N).card:ℝ) := by
  linarith only [A90N18.joint hn he,fresh_cut hn Y,Clip90.split N Y,combined hn,
    A90N08.net hn he,New90.wing_cap hn he,New90.core_cap hn he,tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

#print axioms fresh_chen

/-- Reserve every two-factor row omitted by the clean lower bound.
Membership is tested once, including at a square or a short complement. -/
def spare (N : ℕ) := ((primes N).filter fun p => Two (N-p)) \ Base57.clean N

theorem two_split (N : ℕ) : (spare N).card + (fresh N).card = D12 N := by
  have sub : fresh N ⊆ (primes N).filter fun p => Two (N-p) := by
    intro p hp
    obtain ⟨hc,ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hc).2).1,ht⟩
  have e : spare N = ((primes N).filter fun p => Two (N-p)) \ fresh N := by
    ext p
    simp only [spare,fresh,mem_sdiff,mem_filter]
    tauto
  rw [e,card_sdiff_add_card_eq_card sub]
  rfl

theorem diagonal_sub (N : ℕ) : Q06.diagonal N ⊆ spare N := by
  intro p hp
  obtain ⟨hp,r,pr,eq⟩ := mem_filter.mp hp
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,Or.inr ⟨r,r,pr,pr,le_rfl,eq⟩⟩,?_⟩
  intro hc
  obtain ⟨hv,he⟩ := mem_inter.mp hc
  obtain ⟨_,_,_,_,hs⟩ := Exceptions.conditions he (mem_filter.mp hv).2
  have hunit : IsUnit r := hs r (by rw [eq])
  exact pr.ne_one (Nat.isUnit_iff.mp hunit)

theorem tiny_sub (N : ℕ) : ((Q18.u N).filter fun p => Two (N-p)) ⊆ spare N := by
  intro p hp
  obtain ⟨hu,ht⟩ := mem_filter.mp hp
  obtain ⟨hp,hs⟩ := mem_filter.mp hu
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,ht⟩,?_⟩
  intro hc
  obtain ⟨hv,he⟩ := mem_inter.mp hc
  exact hs.not_gt (Exceptions.conditions he (mem_filter.mp hv).2).2.2.2.1

theorem tail_disjoint (N : ℕ) (b : ℝ) :
    Disjoint (A90N18.tail N Y) ((primes N).filter fun p => Bad b (N-p)) ∧
    Disjoint (wing N Y) (core N Y) := by
  constructor
  · refine disjoint_left.mpr fun p ht hb => ?_
    obtain ⟨_,r,q,hr,hq,h,e,_⟩ := mem_filter.mp hb
    exact (mem_filter.mp ht).2.1 (Or.inr ⟨r,q,hr,hq,h,e⟩)
  exact disjoint_left.mpr fun p hw hc =>
    one_ne_zero ((mem_filter.mp hw).2.symm.trans (mem_filter.mp hc).2)

def bonus (N : ℕ) := ((spare N).card:ℝ) + 2/3 * A78N17.plus00 N +
    3.38155580302465 * (H N / log N)

theorem bonus_nn (hn : threshold ≤ N) : 0 ≤ bonus N :=
  add_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (A78N17.plus_nonneg N)))
    (mul_nonneg (by norm_num) (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg _)))

theorem reserve (hn : threshold ≤ N) (he : Even N) :
    0.76229643158478689359 * H N + bonus N < (D12 N:ℝ) := by
  rw [← two_split N,Nat.cast_add]
  unfold bonus
  linarith only [fresh_chen hn he]

theorem target_ledger (hn : threshold ≤ N) (he : Even N) :
    0.04894082941344456759 * H N + bonus N <
      (D b170 N:ℝ) + A90N09.Coupled.pairWave N 4 / 8 := by
  have h := reserve hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,Ledger90.wave hn he]

theorem log_refined :
    log ((1-0.47619635178103296452740)/0.47619635178103296452740) ≤
      0.09528662404084836055062 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.47619635178103296452740) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem refined (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580000076 * H N + bonus N +
      A90N09.refund N 0.47619635178103296452740 / 2 < (D 0.909112323673559704 N:ℝ) := by
  have h := reserve hn he
  rw [P01.split 0.909112323673559704,Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.909112323673559704) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) log_refined
  linarith only [h,h',P13.hpos (above hn)]

theorem one_plus_1p909112323673559704 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.909112323673559704 N := by
  rw [← Nero.e] at hn
  have h : 0.0000034392580000076 * H N < (D 0.909112323673559704 N:ℝ) := by
    linarith only [refined hn he,bonus_nn hn,A90N09.refund_nn hn 0.47619635178103296452740]
  exact Chen89.standard hn (by norm_num) h

#print axioms diagonal_sub
#print axioms tiny_sub
#print axioms tail_disjoint
#print axioms reserve
#print axioms target_ledger
#print axioms refined
#print axioms one_plus_1p909112323673559704

end Article169.B90N16
