import Route55.Duo55

/-! Ordinary keys for unordered pairs of primes from the first three bands. -/
set_option autoImplicit false
open scoped Classical
namespace Article169.BD08
open Finset Tables Sift Core53

variable {N : ℕ}

private theorem early_facts (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ Duo55.early N) :
    p ∈ primes N ∧ ordinary ≤ V04.size N p ∧ N.Coprime p := by
  obtain ⟨hl, hnd⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨hpr, hlo, hhi⟩ := F18.mem_late.mp hl
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hu : Thin.highStart N ≤ N := by
    rw [Thin.highStart, Cut.z, Nat.ceil_le]
    exact (Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num : (0.2945 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (hhi.trans_le hu), hpr⟩, ?_,
    (hpr.coprime_iff_not_dvd.mpr hnd).symm⟩
  rw [V04.size, le_div_iff₀ (Real.log_pos hN), ← Real.log_rpow (zero_lt_one.trans hN)]
  exact Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _) (Nat.ceil_le.mp hlo)

private theorem ordered_pair {k : List ℕ} (hlen : k.length = 2)
    (hs : k.Pairwise (· ≤ ·)) (hl : ∀ i ∈ k, i < 3) :
    k.headD 0 < 100 ∧ k ∈ [[0,0],[0,1],[0,2],[1,1],[1,2],[2,2]] := by
  match k with
  | [a,b] =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hab := (List.pairwise_cons.mp hs).1 b (by simp)
    constructor
    · exact (show a < 100 by omega)
    · simp
      omega
  | [] | [_] | _::_::_::_ => simp at hlen

/-- Sorting the two ordinary labels gives an eligible key, including equal labels. -/
theorem fits (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ Duo55.duo N) :
    ∃ k : List ℕ, t ∈ Scheme53.eligible N k ∧
      k ∈ [[0,0],[0,1],[0,2],[1,1],[1,2],[2,2]] := by
  obtain ⟨hs, hcard⟩ := mem_powersetCard.mp ht
  let k := labels (level N) t
  have hlen : k.length = 2 := by simp [k, labels, hcard]
  have hsort : k.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hl : ∀ i ∈ k, i < 3 := by
    intro i hi
    simp only [k, labels, List.mem_insertionSort, List.mem_map, mem_toList] at hi
    obtain ⟨p, hp, rfl⟩ := hi
    exact (mem_filter.mp (hs hp)).2
  obtain ⟨hhead, hk⟩ := ordered_pair hlen hsort hl
  have he : tag N k = level N := by
    funext p
    exact ite_eq_right (not_le_of_gt hhead)
  refine ⟨k, ?_, hk⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩, ?_⟩
  · intro p hp
    exact mem_filter.mpr ⟨(early_facts hn (hs hp)).1,
      ((mem_filter.mp (hs hp)).2).trans (by decide : 3 < 16)⟩
  · exact congrArg (fun f => labels f t) he
  · exact fun p hp => (early_facts hn (hs hp)).2.1
  · exact Nat.coprime_prod_right_iff.mpr fun p hp => (early_facts hn (hs hp)).2.2

/-- Every early pair belongs to the domain of the eligible modulus map. -/
theorem fits_some (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ Duo55.duo N) :
    ∃ k : List ℕ, t ∈ Scheme53.eligible N k := by
  obtain ⟨k, hk, _⟩ := fits hn ht
  exact ⟨k, hk⟩

end Article169.BD08
