import Article169.Thin

/-! Exact angular costs by rank and singleton mark. -/

set_option autoImplicit false
open scoped Classical
namespace Article169.F07
open Finset Thin

variable {N p r : ℕ}

/-- The three possible pairs of indices are mutually exclusive. -/
theorem cost_partition (h : ∀ p ∈ angles N,
    (rank N p = 3 ∧ smallCount N p = 0) ∨ (rank N p = 3 ∧ smallCount N p = 1) ∨
    (rank N p = 4 ∧ smallCount N p = 1)) :
    cost N = term N 3 0 + term N 3 1 + term N 4 1 := by
  simp only [cost, term, piece, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  rcases h p hp with ⟨hr, hc⟩ | ⟨hr, hc⟩ | ⟨hr, hc⟩ <;> simp [hr, hc]

private theorem angle_weight (hp : p ∈ angles N) :
    Tables.W N (N - p) = 18 + U04.correction N p := by
  have hr : Tables.rough N (N - p) := (mem_filter.mp (mem_filter.mp hp).1).2.1
  rw [Tables.W, ite_eq_left hr]
  exact U04.combined_eq N p

/-- An empty low-mark list incurs no debit, independently of rank. -/
theorem term_zero (N r : ℕ) :
    term N r 0 = 18 * ((piece N r 0).card : ℝ) := by
  rw [term, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨ha, _, hc⟩ := mem_filter.mp hp
  have he : V20.low N (N - p) = [] := List.length_eq_zero_iff.mp hc
  rw [angle_weight ha, V20.correction_nil he, add_zero]

theorem term_3_0 (N : ℕ) : term N 3 0 = 18 * ((piece N 3 0).card : ℝ) :=
  term_zero N 3

/-- Each singleton piece splits into sixteen disjoint bands with the ledger weights. -/
theorem term_single (N r : ℕ) :
    term N r 1 = ∑ i ∈ range 16, (18 - V20.debit i) *
      (((piece N r 1).filter fun p ↦ V20.low N (N - p) = [i]).card : ℝ) := by
  calc
    _ = ∑ p ∈ piece N r 1, ∑ i ∈ range 16,
        if V20.low N (N - p) = [i] then 18 - V20.debit i else 0 := by
      refine sum_congr rfl fun p hp ↦ ?_
      obtain ⟨ha, _, hc⟩ := mem_filter.mp hp
      obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp (show (V20.low N (N - p)).length = 1 from hc)
      have hm : i ∈ V20.low N (N - p) := by simp [hi]
      have hlt : i < 16 := of_decide_eq_true (List.mem_filter.mp hm).2
      rw [angle_weight ha, V20.correction_single hi]
      simp [hi, hlt, sub_eq_add_neg]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem angles_subset_few (N : ℕ) : angles N ⊆ few N := by
  intro p hp
  obtain ⟨hl, hc⟩ := mem_filter.mp hp
  obtain ⟨hclean, hr, htwo⟩ := mem_filter.mp hl
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hclean, hr, ?_⟩, hc⟩
  rintro ⟨a, b, ha, hb, hab, he, _⟩
  exact htwo (Or.inr ⟨a, b, ha, hb, hab, he⟩)

private theorem not_two (hr : 3 ≤ rank N p) : ¬ Two (N - p) := by
  suffices ∀ m : ℕ, Two m → m.primeFactorsList.length ≤ 2 from
    fun h ↦ (not_lt_of_ge (this _ h)) hr
  rintro m (hp | ⟨a, b, ha, hb, _, rfl⟩)
  · simp [Nat.primeFactorsList_prime hp]
  · rw [(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb]

/-- Above rank two the angular condition is automatic inside each singleton cell. -/
theorem piece_cell (N : ℕ) (hr : 3 ≤ r) (i : ℕ) :
    ((piece N r 1).filter fun p ↦ V20.low N (N - p) = [i]) =
      (cell N i).filter fun p ↦ rank N p = r := by
  ext p
  constructor
  · intro hp
    obtain ⟨ht, hi⟩ := mem_filter.mp hp
    obtain ⟨ha, he, _⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨angles_subset_few N ha, hi⟩, he⟩
  · intro hp
    obtain ⟨hcell, he⟩ := mem_filter.mp hp
    obtain ⟨hf, hi⟩ := mem_filter.mp hcell
    obtain ⟨hcore, hc⟩ := mem_filter.mp hf
    obtain ⟨hclean, hrough, _⟩ := mem_filter.mp hcore
    have hl : p ∈ Angle.live N :=
      mem_filter.mpr ⟨hclean, hrough, not_two (he.symm ▸ hr)⟩
    have h1 : smallCount N p = 1 := by simp [smallCount, hi]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hl, hc⟩, he, h1⟩, hi⟩

theorem term_single_cells (N : ℕ) (hr : 3 ≤ r) :
    term N r 1 = ∑ i ∈ range 16, (18 - V20.debit i) *
      (((cell N i).filter fun p ↦ rank N p = r).card : ℝ) := by
  simp only [term_single, piece_cell N hr]

theorem term_3_1 (N : ℕ) :
    term N 3 1 = ∑ i ∈ range 16, (18 - V20.debit i) *
      (((cell N i).filter fun p ↦ rank N p = 3).card : ℝ) :=
  term_single_cells N le_rfl

theorem term_4_1 (N : ℕ) :
    term N 4 1 = ∑ i ∈ range 16, (18 - V20.debit i) *
      (((cell N i).filter fun p ↦ rank N p = 4).card : ℝ) :=
  term_single_cells N (by decide)

/-- Combine the two singleton ranks at their common weight in each band. -/
theorem cost_cells (h : ∀ p ∈ angles N,
    (rank N p = 3 ∧ smallCount N p = 0) ∨ (rank N p = 3 ∧ smallCount N p = 1) ∨
    (rank N p = 4 ∧ smallCount N p = 1)) :
    cost N = 18 * ((piece N 3 0).card : ℝ) +
      ∑ i ∈ range 16, (18 - V20.debit i) *
        ((((cell N i).filter fun p ↦ rank N p = 3).card : ℝ) +
         (((cell N i).filter fun p ↦ rank N p = 4).card : ℝ)) := by
  rw [cost_partition h, term_3_0, term_3_1, term_4_1, add_assoc, ← sum_add_distrib]
  simp only [mul_add]

end Article169.F07
