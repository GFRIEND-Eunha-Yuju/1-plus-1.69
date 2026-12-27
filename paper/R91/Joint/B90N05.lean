import A90N06
import Close90

/-! Refine the anchor count using the logarithmic size of the non-anchor marks. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.B90N05
open Finset Real Sift Charge55 Anchor57
open A90N18 (Y marksAt M core wing)
open A90N08 (pairAt more pair_eq)
open Clip90 (saved)
open Tail90 (tailT)
open V04 (size)
open private Article169.Anchor90.occupancy from Anchor90
open private Article169.A76N10.cut from A76N10
variable {N p : ℕ}

lemma outside (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) {q : ℕ}
    (hq : q ∈ (N-p).primeFactors) (ho : q ∉ start N p) : 0.105 ≤ size N q := by
  by_contra! hu
  have ha := (mem_filter.mp hp).2.2 q hq
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
  apply ho
  refine mem_filter.mpr ⟨?_,hd⟩
  rw [BD11.band_eq hn (by decide : 0 < 16)]
  rw [show Range52.edge 0 = ordinary by norm_num [Range52.edge,Tables.edges,List.getD,ordinary],
    show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]]
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_ceil.mpr ((Article169.A76N10.cut hn pr).mpr hu)),pr⟩,?_⟩,
    F11.not_dvd_of_hit (mem_filter.mp hp).1 pr hd⟩
  intro h
  exact ha.not_gt ((Article169.A76N10.cut hn pr).mp
    (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp h).1)))

theorem capacity (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    87*(start N p).card + 105*more N p ≤ 1000 := by
  let F := (N-p).primeFactors
  let A := start N p
  have ht : p < N := by have := (mem_filter.mp hp).2.1; omega
  have hsub : A ⊆ F := fun _ h ↦ BM19.start_subset ht h
  have h1 : (A.card:ℝ)*0.087 ≤ ∑ q ∈ A, size N q := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q h ↦ le_trans (by norm_num : (0.087:ℝ) ≤ 100/1149)
      ((mem_filter.mp hp).2.2 q (hsub h))
  have h2 : ((F \ A).card:ℝ)*0.105 ≤ ∑ q ∈ F \ A, size N q := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q h ↦ outside hn hp (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have hx := add_le_add h2 h1
  rw [sum_sdiff hsub] at hx
  have hcard : A.card + more N p ≤ F.card :=
    (Article169.Anchor90.occupancy hn hp).1.trans (card_le_card (filter_subset _ _))
  have hm : more N p ≤ (F \ A).card := by
    have := card_sdiff_add_card_eq_card hsub
    omega
  have hb : (87:ℝ)*A.card + 105*more N p ≤ 1000 := by
    have hsum : ∑ q ∈ F, size N q ≤ 1 := BG02.sum_size (above hn) (Nat.sub_le N p)
    linarith only [hx,hsum,Nat.cast_le (α:=ℝ) |>.mpr hm]
  exact_mod_cast hb

private theorem table : ∀ a ∈ range 12, ∀ b ∈ range 12, a+b ≤ 11 → 87*a+105*b ≤ 1000 →
    2*a.choose 2 + a*b + (if a+b = 1 ∧ a ≠ 0 then 1 else 0) ≤
      a + 3*(a+b-2) + 8*a.choose 4 := by decide +kernel

theorem row_bound (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 8 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  obtain ⟨h1,h2⟩ := Article169.Anchor90.occupancy hn hp
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) h2 (capacity hn hp)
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
      2 * ((core N Y).card:ℝ) + (8/3) * Quartic70.fourth N + 2 * H N / 10^107 := by
  linarith only [Clip90.chen_cut hn Y,Clip90.split N Y,combined hn]

theorem capacity_signed (hn : threshold ≤ N) (he : Even N) :
    0.762261113997513871331 * H N + 2/3 * A78N17.plus00 N < (D12 N:ℝ) := by
  linarith only [A90N18.joint_lower hn he,weighted hn,A90N08.net hn he,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem capacity_chen (hn : threshold ≤ N) (he : Even N) :
    0.762261113997513871331 * H N < (D12 N:ℝ) := by
  linarith only [capacity_signed hn he,A78N17.plus_nonneg N]


#print axioms capacity
#print axioms combined
#print axioms weighted
#print axioms capacity_signed
#print axioms capacity_chen


/-- Apply the high-precision Page account before charging the pair error. -/
theorem wide_error (hn : threshold ≤ N) (he : Even N) :
    A80N17.wideErr N ≤ 0.000001690000000000001 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  rcases a.spec with h|⟨h,_⟩
  · have ht : totalErr N ≤ 1.011e-61 * H N := by
      simpa [totalErr,Bias79.error,Bias79.rest,Bias79.bias,h] using ha
    linarith only [A80N17.joint_error hn he,A77N10.partition N,A77N10.window_nonneg N,
      R70A12.marked_le N,hp,ht,h1,h3]
  have hh : Bias79.hard N (modulus a.B) a.Y ≤ Bias79.error N (modulus a.B) a.Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  linarith only [Mixed84.joint_error h hn he,hh,ha,h1,h3,hp]

theorem anchor_mass (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 0 ≤ 0.18853178635339 * BE11.base N + 5.04e-13 * H N := by
  have sub : J12a.band N 0 ⊆ C89N02.marks N := by
    intro q hq
    have h := (mem_filter.mp hq).1
    have pr := (Prime55.facts hn h).1
    obtain ⟨hl,hu⟩ := I17.late_range hn (mem_filter.mp h).1
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hlt : (q:ℝ) < N := (Prime55.facts hn h).2.2.2.trans_le
      ((rpow_le_rpow_of_exponent_le hN (by norm_num : (0.2945:ℝ) ≤ 1)).trans_eq (rpow_one _))
    exact V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hlt),pr⟩,
      (mem_filter.mp h).2,hl,hu.trans (by norm_num)⟩
  have herr : (∑ q ∈ J12a.band N 0, Charge55.excess N (R70A12.wide N) q) ≤ 5.04e-13 * H N :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ abs_nonneg _)).trans (C89N02.fullBV hn he)
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hm : (∑ q ∈ J12a.band N 0, C89N02.term N q) ≤ 0.18853178635339 := by
    refine (A90N06.band_mass hn (by decide : 0 < 16)).trans ?_
    norm_num [A90N06.budget,List.getD]
  rw [Band55.count_band]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hm hb) herr)
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun q hq ↦ C89N02.upper_test hn he (Prime55.facts hn (mem_filter.mp hq).1).1

/-- Charge the extra one third of the anchor band against the same base
as the full first moment. Only the positive residual needs a lower density. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    5.95227793703672724838 * H N + 5.95227793703 * (H N / log N) <
      2 * ((V20.survivors N).card:ℝ) - M N Y - J12a.bandCount N 0 / 3 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := A90N18.joint_product hn he A90N18.Y_lt.le
  have hg := mul_le_mul_of_nonneg_right (A90N18.grid hn) hb
  have hm := anchor_mass hn he
  unfold BE11.base at hg h hm
  have hp := P13.hpos (above hn)
  linarith only [h,hg,hm,D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.762448723101592495 * H N + 2/3 * A78N17.plus00 N +
      2.976138968515 * (H N / log N) < (D12 N:ℝ) := by
  linarith only [joint hn he,weighted hn,A90N08.pair_price hn he,wide_error hn he,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.762448723101592495 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms wide_error
#print axioms anchor_mass
#print axioms joint
#print axioms signed
#print axioms chen

/- Short rows have two independent credits. A successful complement pays
back its clipped mark charge. A solitary anchor outside the wing also
has no quadratic partner, leaving a further third of one unit. -/
open Clip90 (debit)

def paid (N : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ Base57.clean N, if Two (N-p) then ((min (marksAt N p y) 2 : ℕ):ℝ) else 0

theorem paid_nn (N : ℕ) (y : ℝ) : 0 ≤ paid N y :=
  sum_nonneg fun _ _ ↦ ite_nonneg (Nat.cast_nonneg _) le_rfl

theorem clean_refined (N : ℕ) (y : ℝ) :
    2 * ((Base57.clean N).card : ℝ) + paid N y ≤
      2 * (D12 N : ℝ) + debit N y + ((wing N y).card : ℝ) + 2 * ((core N y).card : ℝ) := by
  let f (p : ℕ) := min (marksAt N p y) 2
  have h : (∑ p ∈ Base57.clean N, ((2 : ℝ) + (if Two (N-p) then (f p : ℝ) else 0))) ≤
      ∑ p ∈ Base57.clean N, (2 * (if Two (N-p) then (1 : ℝ) else 0) +
        (f p : ℝ) + (if p ∈ wing N y then (1 : ℝ) else 0) +
        2 * (if p ∈ core N y then (1 : ℝ) else 0)) := by
    refine sum_le_sum fun p hp => ?_
    by_cases htwo : Two (N-p)
    · simp only [ite_eq_left htwo,mul_one]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    simp only [ite_eq_right htwo,mul_zero,zero_add,add_zero]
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
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ (2 : ℝ),sum_add_distrib,sum_add_distrib,
      sum_add_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole,sum_boole,hw,hk] at h
  have hd : (((Base57.clean N).filter fun p => Two (N-p)).card : ℝ) ≤ (D12 N : ℝ) := by
    apply Nat.cast_le.mpr
    refine card_le_card ?_
    intro p hp
    obtain ⟨hc, ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hc).2).1, ht⟩
  have hm : (∑ p ∈ Base57.clean N, (f p : ℝ)) ≤ debit N y :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _

  change 2 * ((Base57.clean N).card:ℝ) + paid N y ≤ _ at h
  linarith only [h, hd, hm]

theorem chen_cut (hn : threshold ≤ N) (y : ℝ) :
    2 * ((V20.survivors N).card : ℝ) + paid N y ≤
      2 * (D12 N : ℝ) + debit N y + ((wing N y).card : ℝ) +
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

  linarith only [hcard,herr,clean_refined N y]



def lone (N : ℕ) :=
  (V20.survivors N).filter fun p ↦
    marksAt N p Y ≤ 2 ∧ (start N p).card = 1 ∧ more N p = 0 ∧ p ∉ wing N Y

def omitted (N p : ℕ) :=
  Anchor90.excess N p - ((start N p).card + more N p - 2)

def extra (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, (omitted N p : ℝ)

theorem row_short (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) +
      (if p ∈ lone N then (1:ℝ) else 0) + 3*(omitted N p:ℝ) ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 8 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  obtain ⟨h1,h2⟩ := Article169.Anchor90.occupancy hn hp
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) h2 (capacity hn hp)
  have hr : 2*(start N p).card.choose 2 + (start N p).card * more N p +
      (if p ∈ wing N Y then 1 else 0) + (if p ∈ lone N then 1 else 0) + 3*omitted N p ≤
      (start N p).card + 3 * Anchor90.excess N p + 8 * (start N p).card.choose 4 +
      (if p ∈ tailT N then 1 else 0) := by
    have hi : p ∈ tailT N ↔ p ∈ wing N Y ∧ (start N p).card = 0 := mem_filter
    have hx : p ∈ wing N Y → marksAt N p Y = 1 := fun h ↦ (mem_filter.mp h).2
    unfold omitted Anchor90.excess
    by_cases hT : p ∈ wing N Y
    · have hm := hx hT
      rw [ite_eq_right (show p ∉ lone N from fun h ↦ (mem_filter.mp h).2.2.2.2 hT)]
      by_cases hz : (start N p).card = 0
      · rw [ite_eq_left hT,ite_eq_left (hi.mpr ⟨hT,hz⟩)]
        split_ifs at ht <;> omega
      · rw [ite_eq_left hT,ite_eq_right (fun h ↦ hz (hi.mp h).2)]
        split_ifs at ht <;> omega
    rw [ite_eq_right hT,ite_eq_right (fun h ↦ hT (hi.mp h).1)]
    by_cases hh : p ∈ lone N
    · obtain ⟨_,hk,heq,hm,_⟩ := mem_filter.mp hh
      rw [ite_eq_left hh]
      split_ifs at ht <;> omega
    rw [ite_eq_right hh]
    split_ifs at ht <;> omega
  unfold pairAt
  have hr' := (Nat.cast_le (α:=ℝ)).mpr hr
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] using hr'

theorem combined_short (hn : threshold ≤ N) :
    A90N08.pairs N + ((wing N Y).card:ℝ) + (lone N).card + 3 * extra N ≤
      J12a.bandCount N 0 + 3 * saved N Y + 8 * Quartic70.fourth N + ((tailT N).card:ℝ) := by
  have h := sum_le_sum fun p hp ↦ row_short hn hp
  unfold Anchor90.excess at h
  unfold saved extra
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  have ht : lone N ⊆ V20.survivors N := filter_subset _ _
  simp only [sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',inter_eq_right.mpr ht,← pair_eq,BM13.count] at h
  exact h

def unspent (N : ℕ) : ℝ :=
  New90.surplus N / 3 +
  ((8.000033196 * 0.002210369061007841 + 1/10^99) * H N - ((core N Y).card:ℝ)) / 3 +
  ((8.000033196 * 0.5378823830901850823830896472 + 1/10^99) * H N - ((tailT N).card:ℝ)) / 6

theorem unspent_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ unspent N := by
  unfold unspent
  linarith only [New90.surplus_nn hn he,New90.core_cap hn he,Tail90.tail_bound hn he]

def credit (N : ℕ) : ℝ :=
  unspent N + (paid N Y + extra N)/2 + ((lone N).card:ℝ)/6 + 2/3 * A78N17.plus00 N +
    2.976138968515 * (H N / log N)

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N := by
  have hu := unspent_nn hn he
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hx : 0 ≤ extra N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have ha := paid_nn N Y
  have hb := A78N17.plus_nonneg N
  unfold credit
  positivity

theorem short_chen (hn : threshold ≤ N) (he : Even N) :
    0.762448723101592495 * H N + credit N < (D12 N:ℝ) := by
  unfold credit unspent New90.surplus
  linarith only [joint hn he,chen_cut hn Y,Clip90.split N Y,combined_short hn,
    A90N08.pair_price hn he,wide_error hn he,New90.wing_cap hn he,New90.core_cap hn he,
    Tail90.tail_bound hn he,(B89N19.moments hn he).2,P13.hpos (above hn)]

open A90N09.Coupled (pairWave)

theorem bridge (hn : threshold ≤ N) (he : Even N) :
    0.049093120930250169 * H N + credit N < (D b170 N:ℝ) + pairWave N 4 / 8 := by
  have h := short_chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,Ledger90.wave hn he]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.392717453378001352 * H N + 8 * credit N < pairWave N 4 := by
  linarith only [hd,bridge hn he]

#print axioms chen_cut
#print axioms combined_short
#print axioms short_chen
#print axioms unspent_nn
#print axioms credit_nn
#print axioms bridge
#print axioms obstruction

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (hw : pairWave N 4 ≤ 0.392717453378001352 * H N + 8 * credit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  lt_of_not_ge fun hd ↦ (obstruction hn he hd).not_ge hw

theorem log_cut :
    log ((1-0.476191603459591559624)/0.476191603459591559624) ≤ 0.09530566048044861959 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476191603459591559624) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count_credit (hn : threshold ≤ N) (he : Even N) :
    0.00000343925800353 * H N + credit N + A90N09.refund N 0.476191603459591559624 / 2 <
      (D 0.909095017576444 N:ℝ) := by
  have h := short_chen hn he
  rw [P01.split 0.909095017576444, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.909095017576444) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00000343925800353 * H N < (D 0.909095017576444 N:ℝ) := by
  linarith only [count_credit hn he,credit_nn hn he,A90N09.refund_nn hn 0.476191603459591559624]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.909095017576444 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p909095017576444 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.909095017576444 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

theorem log_positive :
    log ((1-0.476191496226468669519)/0.476191496226468669519) ≤ 0.09530609038769863562 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476191496226468669519) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count_pos (hn : threshold ≤ N) (he : Even N) :
    0.0000000000000034 * H N < (D 0.909094626749989 N:ℝ) := by
  have h := short_chen hn he
  rw [P01.split 0.909094626749989, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.909094626749989) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_positive
  linarith only [h,h',P13.hpos (above hn),credit_nn hn he,A90N09.refund_nn hn 0.476191496226468669519]

theorem one_plus_1p909094626749989 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.909094626749989 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count_pos hn he)

#print axioms sufficient
#print axioms count_credit
#print axioms count
#print axioms explicit_count
#print axioms count_pos
#print axioms one_plus_1p909095017576444
#print axioms one_plus_1p909094626749989

/-- Either signed wave control or a sufficiently large refund on the
switched prime support suffices. Both keep the short-row credits. -/
def Remaining (N : ℕ) : Prop :=
  pairWave N 4 ≤ 0.392717453378001352 * H N + 8 * credit N ∨
  2.090977124841776809 * H N ≤ credit N + A90N09.refund N A90N09.edge / 2 ∨
  Close90.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with hw|hr|ho
  · exact sufficient hn he hw
  · have hh := short_chen hn he
    rw [P01.split b170,Nat.cast_add] at hh
    linarith only [hh,hr,A90N09.bad_bound hn he]
  · exact Close90.point hn he ho

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := point hn he h
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩

#print axioms point
#print axioms printed
#print axioms public_point
end Article169.B90N05
