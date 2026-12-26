import Route57.Base57

/-! Clean candidates at the exact exponent b170. Squarefreeness excludes
the diagonal in the high sector, so no square-root error is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.BG05
open Finset Base57

variable {N : ℕ}

/-- A clean complement with at most two prime factors that fails the
target ratio must have its smaller factor in the high sector. -/
theorem obstruction (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Base57.clean N)
    (h : Two (N-p)) (hf : ¬ Fits b170 (N-p)) : Sector.high (N-p) N := by
  obtain ⟨hs,hc⟩ := mem_inter.mp hp
  by_contra hout
  have hcore : p ∈ Thin.core N :=
    mem_filter.mpr ⟨hc, (mem_filter.mp hs).2, hout⟩
  exact hf ((CoreFits.two_iff hn hcore).mp h)

/-- Clean high complements are represented by strictly ordered prime pairs. -/
theorem high_count (N : ℕ) :
    ((Base57.clean N).filter fun p => Sector.high (N-p) N).card ≤ OffDiagonal.count N := by
  let s := (Q02.pairs N).filter fun x => x.1 < x.2
  have hs : s.card = OffDiagonal.count N := Q16.offDiag_card N
  let f := fun x : ℕ × ℕ => N - x.1 * x.2
  refine le_trans ?_ (show (s.image f).card ≤ OffDiagonal.count N from card_image_le.trans hs.le)
  apply card_le_card
  intro p hp
  obtain ⟨hp,r,q,hr,hq,hle,he,hbad,hlog⟩ := mem_filter.mp hp
  obtain ⟨hsur,hc⟩ := mem_inter.mp hp
  obtain ⟨hpp,hpN,_,_,hsq⟩ := Exceptions.conditions hc (mem_filter.mp hsur).2
  rw [he] at hsq
  have hne := (Nat.coprime_primes hr hq).mp (Nat.coprime_of_squarefree_mul hsq)
  have hprod : r*q < N := he.symm.trans_lt (Nat.sub_lt (hpp.pos.trans hpN) hpp.pos)
  have hqn := (Nat.le_mul_of_pos_left q hr.pos).trans_lt hprod
  have hback : N - r*q = p := by rw [← he, Nat.sub_sub_self hpN.le]
  have hpair : (r,q) ∈ Q02.pairs N := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩, hle,hprod,?_,hbad,hlog⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (hle.trans_lt hqn), hr⟩
    · exact mem_filter.mpr ⟨mem_range.mpr hqn, hq⟩
    · exact hback.symm ▸ hpp
  exact mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨hpair,hle.lt_of_ne hne⟩,hback⟩

/-- Only positive-score trios can contribute to the third class. -/
theorem split_nat (hn : threshold ≤ N) :
    (candidates N).card ≤ D b170 N + OffDiagonal.count N +
      ((trios N).filter fun p => 0 < score N p).card := by
  let good := (primes N).filter fun p => Fits b170 (N-p)
  let high := (Base57.clean N).filter fun p => Sector.high (N-p) N
  let three := (trios N).filter fun p => 0 < score N p
  have sub : candidates N ⊆ (good ∪ high) ∪ three := by
    intro p hp
    obtain ⟨hclean,hlen,hpos⟩ := mem_filter.mp hp
    obtain ⟨hs,hc⟩ := mem_inter.mp hclean
    by_cases hf : Fits b170 (N-p)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hf⟩))
    by_cases ht : Two (N-p)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨hclean,obstruction hn hclean ht hf⟩))
    have hl : p ∈ Angle.live N := mem_filter.mpr ⟨hc,(mem_filter.mp hs).2,ht⟩
    have h3 := hlen.antisymm (Pricing.live_rank hn hl).1
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,h3⟩,hpos⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le good high).trans
      (Nat.add_le_add le_rfl (high_count N))) le_rfl))

theorem split_exact (hn : threshold ≤ N) :
    ((candidates N).card : ℝ) ≤ (D b170 N : ℝ) + (OffDiagonal.count N : ℝ) +
      ((trios N).card : ℝ) := by
  exact_mod_cast (split_nat hn).trans (Nat.add_le_add le_rfl (card_filter_le _ _))

theorem split (hn : threshold ≤ N) :
    ((Base57.candidates N).card : ℝ) ≤ (D b170 N : ℝ) + (OffDiagonal.count N : ℝ) +
      ((Base57.trios N).card : ℝ) + H N / 10^100 :=
  (split_exact hn).trans (le_add_of_nonneg_right (div_nonneg (P13.hpos (above hn)).le
    (by positivity)))

end Article169.BG05
