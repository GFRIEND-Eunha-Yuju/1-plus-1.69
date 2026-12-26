import Article169.Cut

/-! A uniform upper bound for the sifted pool at an arbitrary cutoff and level. -/
noncomputable section
set_option autoImplicit false

namespace Article169.R54
open Real

variable {N z D : ℕ} {C : ℝ}

/-- Convert the Selberg mass estimate to the normalization H. -/
theorem main_term (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hm : (log N)^2 ≤ C * CN N * Selberg.G N z D) :
    (N : ℝ) / Selberg.G N z D ≤ C * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  rw [H, ← mul_div_assoc, div_le_div_iff₀ (Selberg.G_pos he hd _) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)]

/-- The cutoff and the squared norm each cost at most one error allowance. -/
theorem base_upper (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hz : (z : ℝ) ≤ H N / 10^100)
    (hm : (log N)^2 ≤ C * CN N * Selberg.G N z D)
    (hept : Selberg.norm N D z ^ 2 ≤ H N / 10^100) :
    ((K05.base N z).card : ℝ) ≤ (C + 2 / 10^100) * H N := by
  refine (K05.base_le N z (Selberg.plan he hd z)).trans ?_
  refine (add_le_add hz ((K06.test_le he hd z).trans
    (add_le_add (main_term hn he hd hm) hept))).trans ?_
  exact le_of_eq (by ring)

end Article169.R54
