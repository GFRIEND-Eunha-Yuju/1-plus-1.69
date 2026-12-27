import Exchange77

/-! Reimburse the unused part of the cap separately on each of the
three short bands. Exceptional complements are removed only once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 25000000
open scoped Classical
namespace Article169.Ledger77
open Finset Sift Tables Charge55 Exchange77
open private Article169.Clip76.paid from Union76
open private Article169.A76N18.fits from A76N18
variable {N p : ℕ}

def lowerSide (N : ℕ) := (A76N18.short N).filter fun p ↦ Base57.score N p < 0.003

def refund (N : ℕ) : ℝ :=
  14.8301887 * (Band59.short N).card + 13.245283 * (A76N18.short N).card +
    0.7924528 * (lowerSide N).card

private def high (N : ℕ) := (Base57.clean N).filter fun p ↦ Sector.high (N-p) N
private def good (N : ℕ) := (primes N).filter fun p ↦ Fits b170 (N-p)
private def rest (N : ℕ) := V20.survivors N \ Base57.clean N

private theorem apart (N : ℕ) : Disjoint (Band59.short N) (A76N18.short N) := by
  refine disjoint_left.mpr fun p hp hq ↦ ?_
  have h1 : (Anchor57.start N p).card = 1 := (mem_filter.mp (mem_filter.mp hp).1).2
  have h0 : (Anchor57.start N p).card = 0 :=
    (mem_filter.mp (mem_inter.mp (mem_filter.mp hq).1).1).2.1
  omega

private theorem row (hn : threshold ≤ N) (hp : p ∈ pool N) :
    V17.positive N (N-p) +
      14.8301887 * (if p ∈ Band59.short N then (1:ℝ) else 0) +
      13.245283 * (if p ∈ A76N18.short N then (1:ℝ) else 0) +
      0.7924528 * (if p ∈ lowerSide N then (1:ℝ) else 0) ≤
    (if p ∈ Angle.live N then V17.positive N (N-p) else 0) +
      18 * (if p ∈ good N then (1:ℝ) else 0) +
      18 * (if p ∈ high N then (1:ℝ) else 0) +
      10^7 * (if p ∈ rest N then (1:ℝ) else 0) := by
  have hv : 0 ≤ V17.positive N (N-p) := le_max_right _ _
  have h1 : 0 ≤ (if p ∈ Angle.live N then V17.positive N (N-p) else 0) := by split <;> simp [hv]
  have h2 : 0 ≤ (if p ∈ good N then (1:ℝ) else 0) := by split <;> norm_num
  have h3 : 0 ≤ (if p ∈ high N then (1:ℝ) else 0) := by split <;> norm_num
  have h4 : 0 ≤ (if p ∈ rest N then (1:ℝ) else 0) := by split <;> norm_num
  by_cases ha : p ∈ Band59.short N
  · have hg : p ∈ good N := Article169.Clip76.paid hn ha
    have hb := disjoint_left.mp (apart N) ha
    have hl : p ∉ lowerSide N := fun h ↦ hb (mem_filter.mp h).1
    rw [ite_eq_left ha,ite_eq_right hb,ite_eq_right hl,ite_eq_left hg]
    linarith only [h1,h3,h4,anchor hn ha]
  rw [ite_eq_right ha]
  by_cases hb : p ∈ A76N18.short N
  · have hg : p ∈ good N := Article169.A76N18.fits hn hb (by norm_num [A76N18.index,b170])
    rw [ite_eq_left hb,ite_eq_left hg]
    have ht := side hn hb
    by_cases hz : Base57.score N p < 0.003
    · have hl : p ∈ lowerSide N := mem_filter.mpr ⟨hb,hz⟩
      rw [ite_eq_left hl]
      rw [ite_eq_left hz] at ht
      linarith only [h1,h3,h4,ht]
    have hl : p ∉ lowerSide N := fun h ↦ hz (mem_filter.mp h).2
    rw [ite_eq_right hl]
    rw [ite_eq_right hz] at ht
    linarith only [h1,h3,h4,ht]
  have hl : p ∉ lowerSide N := fun h ↦ hb (mem_filter.mp h).1
  rw [ite_eq_right hb,ite_eq_right hl]
  by_cases hr : rough N (N-p)
  · have hs : p ∈ V20.survivors N := mem_filter.mpr ⟨hp,hr⟩
    by_cases hc : p ∈ Base57.clean N
    · by_cases ht : Two (N-p)
      · have hw : V17.positive N (N-p) ≤ 18 := max_le (cap N _ ht) (by norm_num)
        by_cases hf : Fits b170 (N-p)
        · have hg : p ∈ good N := mem_filter.mpr ⟨(mem_filter.mp hp).1,hf⟩
          rw [ite_eq_left hg]
          linarith only [hw,h1,h3,h4]
        have hh : p ∈ high N := mem_filter.mpr ⟨hc,BG05.obstruction hn hc ht hf⟩
        rw [ite_eq_left hh]
        linarith only [hw,h1,h2,h4]
      have ha' : p ∈ Angle.live N := mem_filter.mpr ⟨(mem_inter.mp hc).2,hr,ht⟩
      rw [ite_eq_left ha']
      linarith only [h2,h3,h4]
    have ht : p ∈ rest N := mem_sdiff.mpr ⟨hs,hc⟩
    have hw : V17.positive N (N-p) ≤ 10^7 := max_le
      (le_trans (le_abs_self _) (Joint.abs_weight (tower_facts.2.1.trans hn)
        (mem_filter.mp hp).1)) (by norm_num)
    rw [ite_eq_left ht]
    linarith only [hw,h1,h2,h3]
  have hw : V17.positive N (N-p) = 0 := by simp [V17.positive,W,hr]
  linarith only [hw,h1,h2,h3,h4]

private theorem count {s : Finset ℕ} (hs : s ⊆ pool N) :
    (∑ p ∈ pool N, if p ∈ s then (1:ℝ) else 0) = s.card := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_one]

private theorem upper (s : Finset ℕ) :
    (∑ p ∈ pool N, if p ∈ s then (1:ℝ) else 0) ≤ s.card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (fun _ hp ↦ (mem_filter.mp hp).2))

theorem account (hn : threshold ≤ N) :
    Budget64.S N + refund N - Pool76.bill N - 2 * (H N / 10^143) ≤
      18 * (D b170 N : ℝ) := by
  have ha : Band59.short N ⊆ pool N := fun _ hp ↦
    (mem_filter.mp (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1
  have hb : A76N18.short N ⊆ pool N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1).1).1
  have hc : lowerSide N ⊆ pool N := (filter_subset _ _).trans hb
  have h := sum_le_sum (fun _ hp ↦ row hn hp)
  simp only [sum_add_distrib,← mul_sum,count ha,count hb,count hc] at h
  have hl : (∑ p ∈ pool N, if p ∈ Angle.live N then V17.positive N (N-p) else 0) ≤
      ∑ p ∈ Angle.live N, V17.positive N (N-p) := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
      (fun _ _ _ ↦ le_max_right _ _)
  have hh := (upper (N:=N) (high N)).trans (Nat.cast_le.mpr (BG05.high_count N))
  have hg : (∑ p ∈ pool N, if p ∈ good N then (1:ℝ) else 0) ≤ (D b170 N:ℝ) := upper _
  have hr := (upper (N:=N) (rest N)).trans (BN09.exceptional_card hn)
  unfold refund Pool76.bill Sharp54.bill
  linarith only [h,hl,hh,hg,hr,A76N20.clipped_identity N,V17.total_eq hn]

#print axioms account
end Article169.Ledger77
