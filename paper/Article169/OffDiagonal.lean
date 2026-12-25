import Article169.Q06
import Article169.Q13
import Article169.Q15
import Article169.Q16

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.OffDiagonal
open Sector

def outer (N : ℕ) := (primes N).filter fun r : ℕ =>
    0.41175 * Real.log N < Real.log r

def count (N : ℕ) : ℕ := ∑ r ∈ outer N, (Q16.Q N r).card

theorem bound (N : ℕ) : highB N ≤ count N + (Q06.diagonal N).card := by
  let s := (Q02.pairs N).filter (fun x => x.1 < x.2)
  let f (x : ℕ × ℕ) := N - x.1 * x.2
  have h : ((primes N).filter fun p => high (N-p) N) ⊆ s.image f ∪ Q06.diagonal N := by
    intro p hp
    obtain ⟨hp',r,q,hr,hq,hle,he,hb,hl⟩ := Finset.mem_filter.mp hp
    rcases hle.eq_or_lt with h|h
    · subst q
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp',r,hr,he⟩)
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp').1
    have hpos := (Finset.mem_filter.mp hp').2.pos
    have hrq : r*q < N := by omega
    have hr' : r ∈ primes N := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.le_mul_of_pos_right r hq.pos) hrq), hr⟩
    have hq' : q ∈ primes N := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.le_mul_of_pos_left q hr.pos) hrq), hq⟩
    have eq : N - r*q = p := by omega
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(r,q),?_,eq⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hr',hq'⟩, h.le,hrq,eq.symm ▸ (Finset.mem_filter.mp hp').2,hb,hl⟩,h⟩
  have hc : s.card = count N := Q16.offDiag_card N
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans hc.le) _))

theorem sandwich {N : ℕ} (hn : threshold ≤ N) :
    count N ≤ highB N ∧ (B b170 N:ℝ) ≤ count N + H N/10^99 := by
  constructor
  · rw [Q02.exact_pairs]
    unfold count outer
    rw [← Q16.offDiag_card]
    exact Finset.card_filter_le _ _
  · have h : (highB N:ℝ) ≤ (count N:ℝ) + (Q06.diagonal N).card := by
      exact_mod_cast bound N
    linarith only [reduction hn,h,Q06.bound hn,P13.hpos (above hn)]

theorem excluded {N : ℕ} (hn : threshold ≤ N) {e : ℝ}
    (hc : (count N:ℝ) ≤ (badCost+e)*H N) : Tables.Excluded N (e+1/10^99) := by
  unfold Tables.Excluded
  linarith only [hc,(sandwich hn).2]

end Article169.OffDiagonal
