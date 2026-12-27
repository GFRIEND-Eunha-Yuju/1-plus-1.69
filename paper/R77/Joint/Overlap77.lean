import First77

/-! Refine the overlap calculation in Union76.lean. A short pair whose
first label is one incurs at most 0.003 rather than the global 0.018.
We keep the whole excess above these two lower bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Overlap77
open Finset Sift Base57 BQ16 Anchor57 Charge55 Ledger77 Clip76
variable {N p : ℕ}
open private Article169.A76N18.fits from A76N18
open private Article169.BG09.sum_cap from Route57.G09
open private Article169.Clip76.paid from Union76

def overlap (N : ℕ) := ∑ p ∈ A76N18.short N, max (score N p) 0

def residue (N : ℕ) : ℝ :=
  0.018 * ((A76N18.short N).card:ℝ) - 0.015 * (lowerSide N).card - overlap N

theorem nonnegative (hn : threshold ≤ N) : 0 ≤ residue N := by
  have h : ∀ p ∈ A76N18.short N,
      max (score N p) 0 + 0.015 * (if score N p < 0.003 then (1:ℝ) else 0) ≤ 0.018 := by
    intro p hp
    obtain ⟨_,_,_,_,_,_,_,hu,_,he⟩ := A76N18.structure_short hn hp
    split <;> rw [max_def] <;> split <;> linarith
  have hs := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul] at hs
  unfold residue overlap lowerSide
  linarith only [hs]

theorem raw (hn : threshold ≤ N) :
    Clip76.mass N + ((Band59.short N).card:ℝ) + ((A76N18.short N).card:ℝ) - (500/89) * overlap N ≤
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
    exact (mem_union.mp hp).elim (fun h ↦ disjoint_left.mp (Clip76.disjoint hn) h hh) ht
  have inc : (s ∪ t) ∪ u ⊆ g ∪ v := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_union_left _ (Article169.Clip76.paid hn h)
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
  have ht : (∑ p ∈ candidates N ∩ t, score N p) ≤ overlap N :=
    (sum_le_sum fun _ _ ↦ le_max_left _ _).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ ↦ le_max_right _ _))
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
  change Clip76.mass N + (s.card:ℝ) + (t.card:ℝ) - (500/89) * overlap N ≤ _
  unfold Clip76.mass burden
  rw [div_eq_mul_inv,show (0.178:ℝ)⁻¹ = 500/89 by norm_num]
  linarith only [ha,hu,hz,ht,hcard]


theorem combine (hn : threshold ≤ N) :
    Clip76.mass N + ((Band59.short N).card:ℝ) + (80/89) * (A76N18.short N).card +
      (15/178) * (lowerSide N).card + (500/89) * residue N ≤
      (D b170 N:ℝ) + burden N := by
  unfold residue
  linarith only [raw hn]

#print axioms combine
end Article169.Overlap77
