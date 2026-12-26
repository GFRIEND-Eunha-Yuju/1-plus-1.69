import Article169.M50

/-! Insertion recurrence for the unnormalized centered moments. -/

namespace Article169.M51
open Article169.M50 Finset Real Y05 Y15

/-- Pair each old subset with its extension by the new element.
Both terms use the center of the enlarged set. -/
theorem M_insert (N : ℕ) {s : Finset ℕ} {p : ℕ} (j : ℕ) (hp : p ∉ s) :
    M N (insert p s) j =
      ∑ u ∈ s.powerset, g (a N) u *
        ((y N s u - t N p * a N p) ^ j +
          (a N p / (1 - a N p)) * (y N s u + t N p * (1 - a N p)) ^ j) := by
  rw [M, sum_powerset_insert hp, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have hpu : p ∉ u := fun h => hp (mem_powerset.mp hu h)
  have h₀ : y N (insert p s) u = y N s u - t N p * a N p := by
    unfold y mu
    rw [sum_insert hp]
    ring
  have h₁ : y N (insert p s) (insert p u) = y N s u + t N p * (1 - a N p) := by
    unfold y mu
    rw [sum_insert hpu, sum_insert hp]
    ring
  have hg : g (a N) (insert p u) = a N p / (1 - a N p) * g (a N) u :=
    prod_insert hpu
  rw [h₀, h₁, hg, mul_add]
  ac_rfl

end Article169.M51
