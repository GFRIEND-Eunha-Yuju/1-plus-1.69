import Article169.Basic

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.P02

theorem D_iff {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (N : ℕ) :
    0 < D b N ↔ LL b N := by
  unfold D
  rw [Finset.card_pos]
  simp only [Finset.Nonempty, primes, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨p, ⟨hpN, hp⟩, hfit⟩
    have hN : N = p + (N - p) := (Nat.add_sub_of_le hpN.le).symm
    rcases hfit with hq | ⟨r, q, hr, hq, _, heq, hbound⟩
    · refine ⟨p, 1, N - p, hp, Or.inl rfl, hq, by simpa only [one_mul] using hN, ?_⟩
      rw [Nat.cast_one]
      exact Real.one_le_rpow (by exact_mod_cast hq.one_le) hb
    · exact ⟨p, r, q, hp, Or.inr hr, hq, hN.trans (congrArg (p + ·) heq), hbound⟩
  · rintro ⟨p, r, q, hp, hr, hq, rfl, hbound⟩
    have hrpos : 0 < r := hr.elim (fun h => h.symm ▸ Nat.one_pos) (fun h => h.pos)
    refine ⟨p, ⟨Nat.lt_add_of_pos_right (Nat.mul_pos hrpos hq.pos), hp⟩, ?_⟩
    rw [Nat.add_sub_cancel_left]
    rcases hr with rfl | hr
    · exact Or.inl (by simpa only [one_mul] using hq)
    · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_le
      have hrq : (r : ℝ) ≤ q := calc
        (r : ℝ) ≤ (q : ℝ) ^ b := hbound
        _ ≤ (q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 hb1
        _ = q := Real.rpow_one _
      exact Or.inr ⟨r, q, hr, hq, by exact_mod_cast hrq, rfl, hbound⟩

theorem D_mono {a b : ℝ} (h : a ≤ b) (N : ℕ) : D a N ≤ D b N := by
  unfold D
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hmem, hfit⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
  rcases hfit with hprime | ⟨r, q, hr, hq, hrq, heq, hbound⟩
  · exact Or.inl hprime
  · exact Or.inr ⟨r, q, hr, hq, hrq, heq,
      hbound.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.one_le) h)⟩

end Article169.P02
