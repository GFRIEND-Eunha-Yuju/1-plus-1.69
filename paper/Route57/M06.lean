import Route57.Anchor57
import Route55.D08

/-! The anchor and its distinct partner form an ordinary two-mark key. -/
set_option autoImplicit false
open scoped Classical
namespace Article169.BM06
open Finset Tables Sift Core53

variable {N : ℕ}

private theorem facts (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ G19.late N) :
    p ∈ primes N ∧ ordinary ≤ V04.size N p ∧ N.Coprime p := by
  obtain ⟨hl, hnd⟩ := mem_filter.mp hp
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

/-- Sorting retains both labels, including the pair of zero labels. -/
theorem eligible (hn : threshold ≤ N) {i : ℕ} (hi : i < 16) :
    Anchor57.bag N i ⊆ Scheme53.eligible N [0,i] := by
  intro t ht
  obtain ⟨⟨p,q⟩, h, rfl⟩ := mem_image.mp ht
  obtain ⟨hm, hpq⟩ := mem_filter.mp h
  obtain ⟨hp, hq⟩ := mem_product.mp hm
  obtain ⟨hp', hp0⟩ := mem_filter.mp hp
  obtain ⟨hq', hqi⟩ := mem_filter.mp hq
  change p ≠ q at hpq
  change level N p = 0 at hp0
  change level N q = i at hqi
  have hall (a : ℕ) (ha : a ∈ ({p,q} : Finset ℕ)) : a ∈ G19.late N ∧ level N a < 16 := by
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨hp', hp0.trans_lt (by decide)⟩
    · exact ⟨hq', hqi.trans_lt hi⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩, ?_⟩
  · exact fun a ha => mem_filter.mpr ⟨(facts hn (hall a ha).1).1, (hall a ha).2⟩
  · have hl : ({p,q} : Finset ℕ).toList.Perm [p,q] := by
      refine (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [hpq])).mpr ?_
      intro x
      simp
    have he : tag N [0,i] = level N := by funext a; simp [tag]
    rw [he]
    refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (by simp) ?_
    exact (List.perm_insertionSort (· ≤ ·) _).trans (by
      simpa only [List.map_cons, List.map_nil, hp0, hqi] using hl.map (level N))
  · exact fun a ha => (facts hn (hall a ha).1).2.1
  · exact Nat.coprime_prod_right_iff.mpr fun a ha => (facts hn (hall a ha).1).2.2

end Article169.BM06
