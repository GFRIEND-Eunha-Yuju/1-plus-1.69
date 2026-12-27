import Close90

/-! The off-diagonal and early corrections act on different terms.
Within either term only the best available bound is used. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.B90N13
open Finset Real
open A90N13 (badRows leftover earned)
open A90N09 (edge)
open A90N09.Coupled (pairWave)
open Close86 (gap)
open A88N04 (three)
open C86N04 (four)
open Reduce88 (survivor)
open Cut87 (bill)
variable {N p : ℕ}

def offReturn (N : ℕ) :=
  max (A90N13.refund N - 0.000011413735832696 * H N)
      (((leftover N).card:ℝ) + max (A90N09.refund N edge / 2)
        (2.140066806514026978 * H N - pairWave N 4 / 8))

theorem off_bound (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + offReturn N ≤ 2.853422408685369304 * H N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (A90N13.bad_split N)
  rw [Nat.cast_add] at h
  rw [offReturn,add_max,max_le_iff,add_max,add_max,max_le_iff]
  refine ⟨?_,?_,?_⟩
  · linarith only [A90N13.refund_bound hn he]
  · linarith only [h,A90N09.bad_bound hn he]
  linarith only [h,Ledger90.wave hn he]

theorem dominates (hn : threshold ≤ N) : A90N09.saved N ≤ offReturn N := by
  have h₁ : B89N05.waste N / 2 - 0.000463288578798 * H N ≤ A90N13.refund N :=
    le_max_left _ _
  have h₂ := Nat.cast_nonneg (α:=ℝ) (leftover N).card
  unfold A90N09.saved offReturn
  refine max_le (le_trans ?_ (le_max_right _ _))
    (max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _)))
  · exact (le_max_left _ _).trans (le_add_of_nonneg_left h₂)
  · linarith only [h₁,B89N05.paid_composites hn]
  exact (le_max_right _ _).trans (le_add_of_nonneg_left h₂)

def early (N : ℕ) := max (A90N12.bonus N)
  (0.07874751774870250659 * H N + A90N14.credit N - 0.178 * A86N11.countPairs N)

theorem early_bound (hn : threshold ≤ N) (he : Even N) :
    0.310539382408463471 * H N + A88N14.unusedError N + early N <
      Close87.left N + 0.178 * gap N := by
  rw [early,add_max,max_lt_iff]
  refine ⟨A90N12.sharp hn he,?_⟩
  unfold A90N14.credit
  linarith only [A90N14.direct hn he]

def due (N : ℕ) :=
  earned N + (500/89) * (early N - Tight89.extra N) + offReturn N

theorem due_ge (hn : threshold ≤ N) (he : Even N) :
    A90N09.saved N + 2 * A78N17.plus00 N ≤ due N := by
  have h : 0 ≤ early N := (A90N12.bonus_nn hn he).trans (le_max_left _ _)
  unfold due earned
  linarith only [A90N13.bonus_ge hn he,A90N13.side_nn N,dominates hn,h]

theorem total (hn : threshold ≤ N) (he : Even N) :
    0.249250352107703052888 * H N + 0.178 * due N <
      bill N (three N) + bill N (four N) + 0.178 * gap N := by
  have h := A90N13.reserve hn he
  unfold Bill88.reserve at h
  unfold due
  linarith only [h,A90N14.joint hn he,early_bound hn he,off_bound hn he]

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.550446928181556134 * H N + due N + A90N13.prefixRefund N <
      ((survivor N).card:ℝ) + gap N ∧
    0.983476725324174454 * H N + due N < ((three N).card:ℝ) + gap N ∧
    1.315848514397783403 * H N + due N + (500/89)*B89N04.changeBack N <
      ((survivor N).card:ℝ) + A90N14.removedMarks N / 2 + gap N := by
  have hs : three N ⊆ Panel87.remaining N := filter_subset _ _
  have ht : survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset hs
  have h := A90N14.cut hn he
  unfold A90N14.prefixCredit at h
  unfold A90N13.prefixRefund
  have hp := P13.hpos (above hn)
  refine ⟨?_,?_,?_⟩
  · linarith only [hp,total hn he,h,A88N04.quartic hn he,Reduce88.subset_price hn ht]
  · linarith only [hp,total hn he,A88N04.quartic hn he,Reduce88.subset_price hn hs]
  linarith only [hp,total hn he,A90N14.small_cuts hn he,Reduce88.subset_price hn ht]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.550446928181556134 * H N + due N + A90N13.prefixRefund N <
      ((survivor N).card:ℝ) ∧
    0.983476725324174454 * H N + due N < ((three N).card:ℝ) ∧
    0.761955553866234371331 * H N + 2/3 * A78N17.plus00 N < ((badRows N).card:ℝ) := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  obtain ⟨hs,ht,_⟩ := density hn he
  exact ⟨hs.trans_le (add_le_of_nonpos_right hg),ht.trans_le (add_le_of_nonpos_right hg),
    (Close90.obstruction hn he hd).1⟩

#print axioms off_bound
#print axioms due_ge
#print axioms total
#print axioms density
#print axioms forced

open Sift Charge55 Anchor57
open V04 (size)
open A90N18 (Y marksAt M core wing)
open A90N08 (pairAt pairs more pair_eq)
open Clip90 (saved)
open Tail90 (tailT)
open Anchor90 (excess)
open private Article169.Anchor90.occupancy from Anchor90
open private Article169.A76N10.cut from A76N10

/-- The crude eleven-mark test allowed four anchors and seven further
marks. Their product would exceed N. Work on distinct prime divisors
so that the argument also applies outside the squarefree subset. -/
theorem capacity (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    87 * (start N p).card + 105 * more N p ≤ 1000 := by
  have hpool := (mem_filter.mp hp).1
  have hr := (mem_filter.mp hp).2
  have hlt : p < N := by have := hr.1; omega
  have hs : start N p ⊆ (N-p).primeFactors := BM19.start_subset hlt
  have h1 : (∑ _q ∈ start N p, (0.087:ℝ)) ≤ ∑ q ∈ start N p, size N q :=
    sum_le_sum fun q hq => le_trans (by norm_num : (0.087:ℝ) ≤ 100/1149) (hr.2 q (hs hq))
  have h2 : (∑ _q ∈ (N-p).primeFactors \ start N p, (0.105:ℝ)) ≤
      ∑ q ∈ (N-p).primeFactors \ start N p, size N q := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq,hnot⟩ := mem_sdiff.mp hq
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    by_contra! hu
    apply hnot
    refine mem_filter.mpr ⟨?_,hd⟩
    rw [BD11.band_eq hn (by decide : 0 < 16)]
    rw [show Range52.edge 0 = ordinary by norm_num [Range52.edge,Tables.edges,List.getD,ordinary],
      show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]]
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_ceil.mpr ((Article169.A76N10.cut hn pr).mpr hu)),pr⟩,?_⟩,
      F11.not_dvd_of_hit hpool pr hd⟩
    intro h
    exact (hr.2 q hq).not_gt ((Article169.A76N10.cut hn pr).mp
      (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp h).1)))
  have hc : (start N p).card + more N p ≤ (N-p).primeFactors.card :=
    (Article169.Anchor90.occupancy hn hp).1.trans (card_le_card (filter_subset _ _))
  have hm : (more N p:ℝ) ≤ ((N-p).primeFactors \ start N p).card := by
    have he := card_sdiff_add_card_eq_card hs
    exact_mod_cast (show more N p ≤ ((N-p).primeFactors \ start N p).card by omega)
  have ht := sum_sdiff (f:=size N) hs
  rw [sum_const,nsmul_eq_mul] at h1 h2
  exact_mod_cast (show 87 * ((start N p).card:ℝ) + 105 * (more N p:ℝ) ≤ 1000 by
    linarith only [h1,h2,ht,hm,BG02.sum_size (above hn) (Nat.sub_le N p)])


private theorem table : ∀ a ∈ range 12, ∀ b ∈ range 12, 87*a + 105*b ≤ 1000 →
    2*a.choose 2 + a*b + (if a+b = 1 ∧ a ≠ 0 then 1 else 0) ≤
      a + 3*(a+b-2) + 8*a.choose 4 := by decide +kernel

theorem row_bound (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 8 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  obtain ⟨h1,h2⟩ := Article169.Anchor90.occupancy hn hp
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) (capacity hn hp)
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

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.762261113997513871331 * H N + 2/3 * A78N17.plus00 N < (D12 N:ℝ) := by
  linarith only [A90N18.joint_lower hn he,weighted hn,A90N08.net hn he,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]


theorem log_cut :
    log ((1-0.476197452954323)/0.476197452954323) ≤ 0.09528220934243724 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476197452954323) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.000003439258015 * H N + 2/3 * A78N17.plus00 N +
      A90N09.refund N 0.476197452954323 / 2 < (D 0.90911633713915 N:ℝ) := by
  have h := signed hn he
  rw [P01.split 0.90911633713915,Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.90911633713915) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem one_plus_1p90911633713915 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90911633713915 N := by
  rw [← Nero.e] at hn
  have h : 0.000003439258015 * H N < (D 0.90911633713915 N:ℝ) := by
    linarith only [count hn he,A78N17.plus_nonneg N,A90N09.refund_nn hn 0.476197452954323]
  exact Chen89.standard hn (by norm_num) h

theorem bad_forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.762257674739513871331 * H N + 2/3 * A78N17.plus00 N < ((badRows N).card:ℝ) ∧
    0.391216580545372362648 * H N + 16/3 * A78N17.plus00 N < pairWave N 4 := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  change _ < (B b170 N:ℝ) ∧ _
  constructor <;> linarith only [h,hd,Ledger90.wave hn he]

#print axioms capacity
#print axioms signed
#print axioms count
#print axioms one_plus_1p90911633713915
#print axioms bad_forced

/-- The side population is a separate set of prime rows. It can be
included at its actual price, never at the full unit price. -/
theorem exception_disjoint (hn : threshold ≤ N) :
    Disjoint (three N) (B89N19.exception N) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hb := (mem_filter.mp hq).2.1
  rcases (Panel87.shape hn (mem_filter.mp hp).1).2.2 with h|h <;> have := h.1 <;> omega

theorem exception_payment (hn : threshold ≤ N) (he : Even N) :
    0.01620872803 * H N + 0.178 * offReturn N + 0.356 * A78N17.plus00 N ≤
      0.178 * due N + 0.0935 * (B89N19.exception N).card := by
  have hs : 0 ≤ B89N19.stagePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hb : 0 ≤ early N := (A90N12.bonus_nn hn he).trans (le_max_left _ _)
  unfold due earned A90N13.sideReturn A90N13.bonus B89N13.units
  linarith only [B89N19.stage_floor hn he,B89N19.shortfall_le N,hs,hc,
    Nat.cast_nonneg (α:=ℝ) (B89N13.light N).card,A78N17.plus_nonneg N,
    hb,A88N14.unused_nn N,A88N14.saved_nn hn he,A79N13.anchorErr_nonneg N,
    Nat.cast_nonneg (α:=ℝ) (Band59.short N).card,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem extended_density (hn : threshold ≤ N) (he : Even N) :
    0.641507198013016808 * H N + offReturn N + 2 * A78N17.plus00 N + A90N13.prefixRefund N +
        (0.0845/0.178) * (B89N19.exception N).card <
      ((survivor N ∪ B89N19.exception N).card:ℝ) + gap N ∧
    1.074536995155635128 * H N + offReturn N + 2 * A78N17.plus00 N + (0.0845/0.178) * (B89N19.exception N).card <
      ((three N ∪ B89N19.exception N).card:ℝ) + gap N := by
  rw [card_union_of_disjoint (B89N19.disjoint hn),card_union_of_disjoint (exception_disjoint hn),
    Nat.cast_add,Nat.cast_add]
  obtain ⟨hs,ht,_⟩ := density hn he
  constructor <;> linarith only [hs,ht,exception_payment hn he,P13.hpos (above hn)]


theorem half_four (hn : threshold ≤ N) (he : Even N) :
    bill N (four N) ≤ 0.089 * (four N).card + 0.010173497 * H N := by
  refine le_trans ?_ (add_le_add (le_refl _) (B89N04.half_cost hn he))
  rw [bill,B89N04.tailCost,mul_comm (0.089:ℝ),← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  linarith only [le_max_right (0:ℝ) (A85N11.adjusted N p - 0.089)]

/-- Keep the exact number of distinct off-diagonal primes, paying only
half rate for quartics and the actual shortfall rate for free exceptions. -/
theorem weighted_kernel (hn : threshold ≤ N) (he : Even N) :
    4.287611077998307803 * H N + 2 * A78N17.plus00 N <
      ((A90N13.fullKernel N).card:ℝ) + ((four N).card:ℝ)/2 +
        (0.0935/0.178) * (B89N19.exception N).card + gap N := by
  rw [(A90N13.kernel_card N).2,Nat.cast_add]
  have hs : three N ⊆ Panel87.remaining N := filter_subset _ _
  have h := A90N13.reserve hn he
  unfold Bill88.reserve at h
  have hx := exception_payment hn he
  unfold due at hx
  linarith only [h,hx,A90N14.joint hn he,early_bound hn he,half_four hn he,
    Reduce88.subset_price hn hs,P13.hpos (above hn)]

#print axioms extended_density
#print axioms weighted_kernel

end Article169.B90N13
