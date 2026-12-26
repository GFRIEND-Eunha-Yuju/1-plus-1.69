import Route54.T11
import Route53.S17

/-! Transfer the ordinary density bound to the shifted sieve cutoff. -/
namespace Article169.Ux02
open Real Sift

variable {N : ℕ}

/-- The comparison loss is at most one part in a thousand. -/
theorem density_994 (hn : threshold ≤ N) (he : Even N) :
    9.94 * CN N / log N ≤ Q11.density (small N shifted) := by
  have h := T11.density hn he
  have hc : Q11.density (small N ordinary) * (100 / 1149) ≤
      (1 + Mertens52.eps) * (Q11.density (small N shifted) * (21 / 200)) :=
    S17.density_compare hn (a := ordinary) (c := shifted)
      (by norm_num [ordinary]) (by norm_num [ordinary, shifted])
  have hs := (positive_density he shifted).le
  have hl := mul_le_mul_of_nonneg_right Mertens52.eps_bounds.2 hs
  rw [mul_div_assoc] at h ⊢
  linarith only [h, hc, hs, hl]

/-- The shifted density bound used by the signed estimate. -/
theorem density (hn : threshold ≤ N) (he : Even N) :
    9.8 * CN N / log N ≤ Q11.density (small N shifted) := by
  have h := density_994 hn he
  rw [mul_div_assoc] at h ⊢
  linarith only [h, positive_density he shifted]

end Article169.Ux02
