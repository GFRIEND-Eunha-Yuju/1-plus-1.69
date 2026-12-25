import Article169.Truncation

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace Article169.Q18

def u (N : ℕ) : Finset ℕ :=
  (primes N).filter (fun p => ((N - p : ℕ) : ℝ) ≤ Sector.tiny N)

theorem card_u_le {N : ℕ} (hn : threshold ≤ N) :
    ((u N).card : ℝ) ≤ H N / 10^150 := by
  have hsub : u N ⊆ Finset.Ico (N - ⌊Sector.tiny N⌋₊) N := by
    intro p hp
    obtain ⟨hprime, hcut⟩ := Finset.mem_filter.mp hp
    have hd : N - p ≤ ⌊Sector.tiny N⌋₊ := Nat.le_floor hcut
    refine Finset.mem_Ico.mpr ⟨?_, Finset.mem_range.mp (Finset.mem_filter.mp hprime).1⟩
    omega
  have hc : (u N).card ≤ ⌊Sector.tiny N⌋₊ := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Nat.card_Ico]
    omega
  have hzero : 0 ≤ Sector.tiny N := by
    unfold Sector.tiny
    positivity
  exact (Nat.cast_le.mpr hc).trans ((Nat.floor_le hzero).trans (Sector.tiny_bound hn))

theorem abs_sum_u_le {N : ℕ} (hn : threshold ≤ N) (F : ℕ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hF : ∀ p ∈ u N, |F p| ≤ M) :
    |∑ p ∈ u N, F p| ≤ M * (H N / 10^150) := by
  refine (Finset.abs_sum_le_sum_abs F (u N)).trans ?_
  refine ((u N).sum_le_card_nsmul (fun p => |F p|) M hF).trans ?_
  rw [nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (card_u_le hn) hM

end Article169.Q18
