import Route53.Core53
import PreGen52

set_option autoImplicit false
open scoped Classical

namespace Article169.S07
open Core53 Finset

/-- Subtraction from N reindexes the restricted progression without multiplicities. -/
theorem pieces_count (N d : ℕ) (c : ℝ) :
    V04.restricted N c (fun _ => 1) d =
      GoldbachBelowTwo.Sieve.sieveCount (pieces N d) (fun _ => 1) (Sift.small N c) := by
  have hle (p : ℕ) (hp : p ∈ Sift.pool N) : p ≤ N :=
    (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1).le
  have hinj : Set.InjOn (fun p : ℕ => N - p) ↑((Sift.pool N).filter fun p => d ∣ N - p) := by
    intro p hp q hq he
    have hpN := hle p (mem_filter.mp hp).1
    have hqN := hle q (mem_filter.mp hq).1
    change N - p = N - q at he
    omega
  rw [V04.restricted, Sift.ap, GoldbachBelowTwo.Sieve.sieveCount, pieces,
    sum_filter, sum_image hinj, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  simp only [Sift.indicator, mul_one, Q10.dvd_sub_iff_modEq (hle p hp)]

end Article169.S07
