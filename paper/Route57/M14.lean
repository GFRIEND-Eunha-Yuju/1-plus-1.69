import Route57.Anchor57

/-! Each selected prime pays for every other selected prime. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.BM14
open Finset Base57 Anchor57

variable {N p q r : ℕ}

/-- The right endpoint of the first band gives a uniform minimum debit. -/
theorem pay_lower (hn : threshold ≤ N) (hq : q ∈ start N p) :
    0.1895 ≤ pay N q := by
  obtain ⟨h,hl⟩ := mem_filter.mp (mem_filter.mp hq).1
  have hu := (Range52.band_of_level (by decide) hl
    (I17.late_range hn (mem_filter.mp h).1).1).2
  have hb : Range52.edge (0+1) = 0.105 := by norm_num [Range52.edge, Tables.edges, List.getD]
  apply le_trans _ (le_max_right _ _)
  unfold y
  linarith only [hu,hb]

/-- The side debit includes the other selected primes without repetition. -/
theorem side_lower (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hr : r ∈ start N p) :
    ((start N p).card - 1 : ℝ) * 0.1895 ≤ side N p r := by
  have hs : (start N p).erase r ⊆ (N-p).primeFactors.erase r := by
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    obtain ⟨hb,hd⟩ := mem_filter.mp hq
    have hpr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
    have hpos := (mem_filter.mp (mem_filter.mp hp).1).2.1
    exact mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩⟩
  calc
    _ = ∑ _ ∈ (start N p).erase r, (0.1895 : ℝ) := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hr,
        Nat.cast_sub (card_pos.mpr ⟨r,hr⟩), Nat.cast_one]
    _ ≤ ∑ q ∈ (start N p).erase r, pay N q :=
      sum_le_sum fun _ hq => pay_lower hn (mem_of_mem_erase hq)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => le_max_left _ _

/-- A quadratic bound in the number of selected primes. -/
theorem quadratic (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    weight N p ≤ (start N p).card * (0.265 - ((start N p).card - 1 : ℝ) * 0.1895) := by
  unfold weight
  refine (sum_le_sum fun r hr => sub_le_sub_left (side_lower hn hp hr) (0.265 : ℝ)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]

theorem nonpos (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ V20.survivors N)
    (h : 3 ≤ (start N p).card) : weight N p ≤ 0 := by
  have hc : (3:ℝ) ≤ (start N p).card := by exact_mod_cast h
  exact (quadratic hn hp).trans (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg _) (by linarith only [hc]))

theorem multi (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ V20.survivors N)
    (h : 2 ≤ (start N p).card) : weight N p ≤ 0.151 := by
  by_cases ht : 3 ≤ (start N p).card
  · exact (nonpos hn hp ht).trans (by norm_num)
  refine (quadratic hn hp).trans ?_
  rw [show (start N p).card = 2 by omega]
  norm_num

theorem upper (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ V20.survivors N) :
    Anchor57.weight N p ≤ 0.265 := by
  by_cases h : 2 ≤ (start N p).card
  · exact (multi hn hp h).trans (by norm_num)
  refine (quadratic hn hp).trans ?_
  rcases (show (start N p).card = 0 ∨ (start N p).card = 1 by omega) with hc|hc <;>
    rw [hc] <;> norm_num

end Article169.BM14
