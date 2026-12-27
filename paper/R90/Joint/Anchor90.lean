import Tail90
import A90N08
/-! Two-mark correction at the moving cut. Only two-thirds of the
wing uses the full region. One third uses the tail after the anchor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Anchor90
open Finset Real Sift Charge55 Anchor57
open A90N18 (Y marksAt M core wing)
open A90N08 (pairAt pairs more pair_eq)
open BQ16 (countAt)
open Clip90 (saved)
open Tail90 (tailT)
open private Article169.BN16.length_le from Route58.N16
variable {N p : ℕ}

def excess (N p : ℕ) := (marksAt N p Y - 2 : ℕ)
private theorem occupancy (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (start N p).card + more N p ≤ marksAt N p Y ∧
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
      ⟨pr,hdiv,(zero_lt_one.trans (mem_filter.mp hp).2.1).ne'⟩,hu.trans (by norm_num [Y])⟩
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

theorem row_bound (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) ≤
      ((start N p).card:ℝ) + 3 * excess N p + 9 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  obtain ⟨h1,h2⟩ := occupancy hn hp
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) h2
  have hr : 2*(start N p).card.choose 2 + (start N p).card * more N p +
      (if p ∈ wing N Y then 1 else 0) ≤
      (start N p).card + 3 * excess N p + 9 * (start N p).card.choose 4 +
      (if p ∈ tailT N then 1 else 0) := by
    have hi : p ∈ tailT N ↔ p ∈ wing N Y ∧ (start N p).card = 0 := mem_filter
    have hx : p ∈ wing N Y → marksAt N p Y = 1 := fun h ↦ (mem_filter.mp h).2
    unfold excess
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
      9 * Quartic70.fourth N + ((tailT N).card:ℝ) := by
  have h := sum_le_sum fun p hp ↦ row_bound hn hp
  unfold excess at h
  unfold saved
  have hs : wing N Y ⊆ V20.survivors N := (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',← pair_eq,BM13.count] at h
  exact h


theorem weighted (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3 ≤
      2 * (D12 N:ℝ) + (2 * ((wing N Y).card:ℝ) + (tailT N).card)/3 +
      2 * ((core N Y).card:ℝ) + 3 * Quartic70.fourth N + 2 * H N / 10^107 := by
  linarith only [Clip90.chen_cut hn Y,Clip90.split N Y,combined hn]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.761958993124234371331 * H N + 2/3 * A78N17.plus00 N < (D12 N:ℝ) := by
  linarith only [A90N18.joint_lower hn he,weighted hn,A90N08.net hn he,
    New90.wing_cap hn he,New90.core_cap hn he,Tail90.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.761958993124234371331 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N]

#print axioms combined
#print axioms weighted
#print axioms signed
#print axioms chen
end Article169.Anchor90
