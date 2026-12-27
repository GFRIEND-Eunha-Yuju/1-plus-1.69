import A90N08
import A90N18
/-! Truncation at two, performed before changing the marking limit.
The early marks provide a certified positive lower bound for the excess. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Clip90
open Finset Real Sift Charge55 Anchor57
open private Article169.R70A15.budget from R70A15
open A90N18 (marksAt M core tail wing Y)
variable {N p : ℕ} {y : ℝ}

def debit (N : ℕ) (y : ℝ) :=
  ∑ p ∈ V20.survivors N, ((min (marksAt N p y) 2 : ℕ) : ℝ)

def saved (N : ℕ) (y : ℝ) :=
  ∑ p ∈ V20.survivors N, ((marksAt N p y - 2 : ℕ) : ℝ)

theorem split (N : ℕ) (y : ℝ) : debit N y + saved N y = M N y := by
  unfold debit saved M
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← Nat.cast_add]
  congr 1
  omega

theorem early (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) (hy : 0.105 ≤ y) :
    (start N p).card ≤ marksAt N p y := by
  have hz := (zero_lt_one.trans (mem_filter.mp hp).2.1).ne'
  refine card_le_card fun q h => ?_
  have pr := (Prime55.facts hn (mem_filter.mp (mem_filter.mp h).1).1).1
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,(mem_filter.mp h).2,hz⟩,
    (BM19.start_size h).2.trans_le hy⟩

private theorem test : ∀ k ∈ range 12, k.choose 3 ≤ k-2 + 2*k.choose 4 := by
  decide +kernel

theorem rebate (hn : threshold ≤ N) (he : Even N) (hy : 0.105 ≤ y) :
    0.003874406760003 * H N ≤ saved N y := by
  have hu : Base58.triples N ≤ saved N y + 2 * Quartic70.fourth N := by
    simp only [Base58.triples,saved,Quartic70.fourth,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hb := Article169.R70A15.budget hp
    have hc := early hn hp hy
    have h := test (start N p).card (mem_range.mpr (by omega))
    have hx : (start N p).card.choose 3 ≤ (marksAt N p y - 2) + 2*(start N p).card.choose 4 := by
      omega
    exact_mod_cast hx
  linarith only [hu,A90N08.pure hn he,(B89N19.moments hn he).2]

theorem clean (N : ℕ) (y : ℝ) :
    2 * ((Base57.clean N).card : ℝ) ≤
      2 * (D12 N : ℝ) + debit N y + ((wing N y).card : ℝ) + 2 * ((core N y).card : ℝ) := by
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
  have hd : (((Base57.clean N).filter fun p => Two (N-p)).card : ℝ) ≤ (D12 N : ℝ) := by
    apply Nat.cast_le.mpr
    refine card_le_card ?_
    intro p hp
    obtain ⟨hc, ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hc).2).1, ht⟩
  have hm : (∑ p ∈ Base57.clean N, (f p : ℝ)) ≤ debit N y :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => Nat.cast_nonneg _

  linarith only [h, hd, hm]

theorem chen_cut (hn : threshold ≤ N) (y : ℝ) :
    2 * ((V20.survivors N).card : ℝ) ≤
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

  linarith only [hcard,herr,clean N y]


theorem joint (hn : threshold ≤ N) (he : Even N) :
    2 * ((V20.survivors N).card : ℝ) + 0.00387440676000299 * H N <
      2 * (D12 N : ℝ) + M N Y + ((wing N Y).card : ℝ) + 2 * ((core N Y).card : ℝ) := by
  have h := rebate hn he (y:=Y) (by norm_num [Y])
  linarith only [h,split N Y,chen_cut hn Y,P13.hpos (above hn)]

#print axioms early
#print axioms rebate
#print axioms chen_cut
#print axioms joint
end Article169.Clip90
