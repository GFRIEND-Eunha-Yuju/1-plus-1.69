import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.Q20

theorem card_large_square_le_sum (N k : ℕ) :
    ((Finset.Icc 1 N).filter (fun m => ∃ r : ℕ, k < r ∧ r ^ 2 ∣ m)).card ≤
      ∑ i ∈ Finset.Ico k N, N / (i + 1) ^ 2 := by
  let multiples (i : ℕ) :=
    (Finset.Icc 1 (N / (i + 1) ^ 2)).image (fun j => (i + 1) ^ 2 * j)
  refine le_trans (Finset.card_le_card (t := (Finset.Ico k N).biUnion multiples) ?_)
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  · intro m hm
    obtain ⟨hm, r, hr, hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    have hrN : r ≤ N :=
      (Nat.le_of_dvd hm1 (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hd)).trans hmN
    obtain _ | i := r
    · omega
    obtain ⟨j, rfl⟩ := hd
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra! hj
      have : j = 0 := by omega
      simp [this] at hm1
    · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [Nat.mul_comm])
  · intro i _
    unfold multiples
    exact Finset.card_image_le.trans (by simp [Nat.card_Icc])

theorem sum_large_square_le (N k : ℕ) (hk : 0 < k) :
    ((∑ i ∈ Finset.Ico k N, N / (i + 1) ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / k := by
  by_cases h : k ≤ N
  · let f (i : ℕ) : ℝ := -((N : ℝ) / i)
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ i ∈ Finset.Ico k N, (f (i + 1) - f i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi0 : 0 < i := hk.trans_le (Finset.mem_Ico.mp hi).1
        refine Nat.cast_div_le.trans ?_
        simp only [f, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        field_simp
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      _ = f N - f k := Finset.sum_Ico_sub f h
      _ ≤ (N : ℝ) / k := by
        simp only [f, sub_neg_eq_add]
        exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))
  · rw [Finset.Ico_eq_empty_of_le (by omega : N ≤ k), Finset.sum_empty, Nat.cast_zero]
    positivity

theorem card_large_square_le (N k : ℕ) (hk : 0 < k) :
    (((Finset.Icc 1 N).filter (fun m => ∃ r : ℕ, k < r ∧ r ^ 2 ∣ m)).card : ℝ) ≤
      (N : ℝ) / k := by
  exact (Nat.cast_le.mpr (card_large_square_le_sum N k)).trans (sum_large_square_le N k hk)

end Article169.Q20
