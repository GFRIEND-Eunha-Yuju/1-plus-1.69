import Ledger77

/-! At label one the overlap is at most 0.003. Use the measured
within-label and cross-label pairs to separate the single hits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.First77
open Finset Charge55 BQ16 Ledger77
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A76N18.pairCost Article169.A76N18.base_nn
  Article169.A76N18.diag_upper Article169.A76N18.cross_upper from A76N18
open private Article169.Exchange77.single from Exchange77
variable {N p : ℕ}

def first (N : ℕ) := (A76N18.rows N 1).filter fun p ↦ Base60.b N p = 1
def owed (N : ℕ) := B76N18.single N ∩ A76N18.rows N 1

theorem split (N : ℕ) :
    ((A76N18.rows N 1).card:ℝ) ≤ (first N).card + diag N 1 + cross N 1 2 := by
  have hf : first N ⊆ V20.survivors N := (filter_subset _ _).trans (filter_subset _ _)
  have hr : A76N18.rows N 1 ⊆ V20.survivors N := filter_subset _ _
  have h (p : ℕ) (hp : p ∈ V20.survivors N) :
      (if p ∈ A76N18.rows N 1 then (1:ℝ) else 0) ≤
        (if p ∈ first N then (1:ℝ) else 0) + ((countAt N p 1).choose 2:ℝ) +
          (countAt N p 1:ℝ) * countAt N p 2 := by
    by_cases hx : p ∈ A76N18.rows N 1
    · rw [ite_eq_left hx]
      by_cases hu : Base60.b N p = 1
      · rw [ite_eq_left (show p ∈ first N from mem_filter.mpr ⟨hx,hu⟩)]
        exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
      rw [ite_eq_right (show p ∉ first N from fun h ↦ hu (mem_filter.mp h).2)]
      have hx' : 0 < countAt N p 1 := (mem_filter.mp hx).2.2.2
      rw [Article169.BQ16.side_eq hp] at hu
      by_cases hy : countAt N p 2 = 0
      · have hi : 1 ≤ (countAt N p 1).choose 2 := Nat.choose_pos (by omega)
        rw [hy,Nat.cast_zero,mul_zero,add_zero,zero_add]
        exact_mod_cast hi
      have ht : 1 ≤ countAt N p 1 * countAt N p 2 := Nat.mul_pos hx' (Nat.pos_of_ne_zero hy)
      exact le_trans (by exact_mod_cast ht) (le_add_of_nonneg_left (by positivity))
    rw [ite_eq_right hx]
    split <;> positivity
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,filter_mem_eq_inter,
    filter_mem_eq_inter,inter_eq_right.mpr hr,inter_eq_right.mpr hf] at hs
  exact hs

local notation "pc" => Article169.A76N18.pairCost

theorem pair (hn : threshold ≤ N) (he : Even N) :
    diag N 1 + cross N 1 2 ≤ 0.377138060555427 * H N + 6 * totalErr N := by
  have hu : 12.902353 * (pc 1 1 / 2 + pc 1 2) ≤ (0.377138060555427:ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hc
  linarith only [Article169.A76N18.diag_upper hn he (by decide : 1 < 3),
    Article169.A76N18.cross_upper hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide),
    mul_le_mul_of_nonneg_right hc (Article169.A76N18.base_nn N he),
    (show BE11.base N ≤ 12.902353 * H N from Integrated56.product hn he)]

private theorem clean_split (hn : threshold ≤ N) :
    first N ⊆ (lowerSide N ∪ owed N) ∪ (V20.survivors N \ Base57.clean N) := by
  intro p hp
  obtain ⟨hx,hu⟩ := mem_filter.mp hp
  obtain ⟨hv,h0,h1⟩ := (A76N18.rows_one N p).mp hx
  by_cases hc : p ∈ Base57.clean N
  · refine mem_union_left _ ?_
    have ht : p ∈ A76N18.clean N := mem_inter.mpr ⟨mem_filter.mpr
      ⟨hv,(mem_filter.mp hx).2.1,hu.ge,hu.le.trans (by decide)⟩,hc⟩
    rcases lt_or_ge (N-p).primeFactorsList.length 3 with hl|hl
    · have hs : p ∈ A76N18.short N := mem_filter.mpr ⟨ht,hl⟩
      refine mem_union_left _ (mem_filter.mpr ⟨hs,?_⟩)
      have hh : V20.low N (N-p) = [1] := by
        obtain ⟨r,q,hr,hq,he,_,_,ha,hb,_⟩ := A76N18.structure_short hn hs
        rw [(Article169.Exchange77.single hr hq he ha (by linarith only [hb])).1] at h1 ⊢
        have hm := List.count_pos_iff.mp h1
        simp only [List.mem_singleton] at hm
        rw [hm]
      have hv' := F06.W_single (mem_filter.mp hv).2 hh
      have he := Exchange77.side hn hs
      rw [V17.positive,hv'] at he
      split at he
      · assumption
      · norm_num [V20.debit,V20.debits,List.getD] at he
    exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hl⟩,hu⟩,hx⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨hv,hc⟩)

theorem lower (hn : threshold ≤ N) (he : Even N) :
    0.793843752186162 * H N - 15.6 * totalErr N - (owed N).card <
      ((lowerSide N).card:ℝ) := by
  have h : (first N).card ≤ (lowerSide N).card + (owed N).card +
      (V20.survivors N \ Base57.clean N).card :=
    (card_le_card (clean_split hn)).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl))
  have hc := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_add,Nat.cast_add] at hc
  linarith only [hc,pair hn he,split N,A76N18.first hn he,BN09.exceptional_card hn,P13.hpos (above hn)]

#print axioms lower
end Article169.First77
