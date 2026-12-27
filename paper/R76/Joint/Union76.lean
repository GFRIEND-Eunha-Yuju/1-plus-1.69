import Positive76
import A76N18

/-! Three sources of representations. The first band is disjoint from
positive scores. Bands 1 and 2 overlap them at cost at most 0.018. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Clip76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open private Article169.A76N18.fits from A76N18
open private Article169.BG09.sum_cap from Route57.G09

def burden (N : ℕ) : ℝ := (OffDiagonal.count N:ℝ) + (500/89) * due N

theorem disjoint (hn : threshold ≤ N) : Disjoint (Band59.short N) (candidates N) := by
  refine disjoint_left.mpr fun p hs hc ↦ ?_
  obtain ⟨r,q,hr,hq,he,_,_,hu,_⟩ := Band59.structure_short hn hs
  have hm : r ∈ (N-p).primeFactors := by
    rw [he]
    exact Nat.mem_primeFactors.mpr ⟨hr,dvd_mul_right _ _,(Nat.mul_pos hr.pos hq.pos).ne'⟩
  linarith only [hu,BG19.factor_floor (mem_filter.mp hc).2.2 hm]

private theorem paid (hn : threshold ≤ N) (hs : p ∈ Band59.short N) :
    p ∈ (primes N).filter fun q ↦ Fits b170 (N-q) := by
  have hv := (mem_sdiff.mp (mem_inter.mp (mem_filter.mp (mem_filter.mp hs).1).1).2).1
  obtain ⟨r,q,hpr,hpq,he,hrq,hi⟩ := Band59.strict hn hs
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hpq.one_le
  exact mem_filter.mpr ⟨hv,Or.inr ⟨r,q,hpr,hpq,hrq.le,by omega,
    hi.le.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [Band59.index,b170]))⟩⟩

theorem combine (hn : threshold ≤ N) :
    mass N + ((Band59.short N).card:ℝ) + (80/89) * (A76N18.short N).card ≤
      (D b170 N:ℝ) + burden N := by
  let s := Band59.short N
  let t := A76N18.short N
  let a := candidates N \ t
  let z := a.filter fun p ↦ p ∈ trios N
  let u := a \ z
  let g := (primes N).filter fun p ↦ Fits b170 (N-p)
  let v := (Base57.clean N).filter fun p ↦ Sector.high (N-p) N
  have st : Disjoint s t := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h1 : (start N p).card = 1 := (mem_filter.mp (mem_filter.mp hp).1).2
    have h0 : (start N p).card = 0 :=
      (mem_filter.mp (mem_inter.mp (mem_filter.mp hq).1).1).2.1
    omega
  have ds : Disjoint (s ∪ t) u := by
    refine disjoint_left.mpr fun p hp hu ↦ ?_
    obtain ⟨hh,ht⟩ := mem_sdiff.mp (mem_sdiff.mp hu).1
    exact (mem_union.mp hp).elim (fun h ↦ disjoint_left.mp (disjoint hn) h hh) ht
  have inc : (s ∪ t) ∪ u ⊆ g ∪ v := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_union_left _ (paid hn h)
      · exact mem_union_left _ (Article169.A76N18.fits hn h (by norm_num [A76N18.index,b170]))
    obtain ⟨ha,hout⟩ := mem_sdiff.mp h
    obtain ⟨hc,hl,_⟩ := mem_filter.mp (mem_sdiff.mp ha).1
    obtain ⟨hs,hr⟩ := mem_inter.mp hc
    by_cases hf : Fits b170 (N-p)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,hf⟩)
    by_cases ht : Two (N-p)
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,BG05.obstruction hn hc ht hf⟩)
    have hlive : p ∈ Angle.live N := mem_filter.mpr ⟨hr,(mem_filter.mp hs).2,ht⟩
    exact (hout (mem_filter.mpr ⟨ha,mem_filter.mpr
      ⟨hlive,hl.antisymm (Pricing.live_rank hn hlive).1⟩⟩)).elim
  have hcard : (s.card:ℝ) + t.card + u.card ≤ (D b170 N:ℝ) + OffDiagonal.count N := by
    have h : ((s ∪ t) ∪ u).card ≤ D b170 N + OffDiagonal.count N :=
      (card_le_card inc).trans ((card_union_le g v).trans (Nat.add_le_add le_rfl (BG05.high_count N)))
    rw [card_union_of_disjoint ds,card_union_of_disjoint st] at h
    exact_mod_cast h
  have ht : (∑ p ∈ candidates N ∩ t, score N p) ≤ 0.018 * t.card := by
    have hs : ∀ p ∈ candidates N ∩ t, score N p ≤ 0.018 := by
      intro p hp
      obtain ⟨_,_,_,_,_,_,_,hu,_,he⟩ := A76N18.structure_short hn (mem_inter.mp hp).2
      linarith only [he,hu]
    refine le_trans (sum_le_sum hs) ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inter_subset_right)) (by norm_num)
  have hz : (∑ p ∈ z, score N p) ≤ due N :=
    (sum_le_sum fun _ _ ↦ le_max_left _ _).trans
      (sum_le_sum_of_subset_of_nonneg (show z ⊆ trios N from fun _ hp ↦ (mem_filter.mp hp).2)
        fun _ _ _ ↦ le_max_right _ _)
  have hu := Article169.BG09.sum_cap N u
  have ha : (∑ p ∈ candidates N, score N p) =
      (∑ p ∈ u, score N p) + (∑ p ∈ z, score N p) + ∑ p ∈ candidates N ∩ t, score N p := by
    rw [show u = a \ z from rfl,sum_sdiff_eq_sub (show z ⊆ a from filter_subset _ _),
      sub_add_cancel,show a = candidates N \ (candidates N ∩ t) from by
        ext x; simp only [a,mem_sdiff,mem_inter]; tauto,
      sum_sdiff_eq_sub inter_subset_left,sub_add_cancel]
  change mass N + (s.card:ℝ) + (80/89) * t.card ≤ _
  unfold mass burden
  rw [div_eq_mul_inv,show (0.178:ℝ)⁻¹ = 500/89 by norm_num]
  linarith only [ha,hu,hz,ht,hcard]

theorem alone (hn : threshold ≤ N) :
    mass N + ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) + burden N := by
  linarith only [combine hn,Nat.cast_nonneg (α := ℝ) (A76N18.short N).card]

#print axioms combine
end Article169.Clip76
