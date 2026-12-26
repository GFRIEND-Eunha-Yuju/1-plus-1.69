import Q19
import Q03
import Q04
import Q06
import Q11
import Q12

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
open Finset

namespace Article169.R62Q17
open Article169.Base60 Article169.Base61 Article169.BQ19
open Article169.Anchor57 Article169.Base59

/-- The three Base61 aggregates before coercion to ℝ. -/
def crossQ (N : ℕ) : Rat :=
  ∑ p ∈ V20.survivors N, (a N p : Rat) * (c N p : Rat)

def tripleQ (N : ℕ) : Rat :=
  ∑ p ∈ V20.survivors N, ((a N p).choose 2 : Rat) * (c N p : Rat)

def sidesQ (N : ℕ) : Rat :=
  ∑ p ∈ V20.survivors N, (a N p : Rat) * ((c N p).choose 2 : Rat)

/-- The joint LP coordinate is the actual finite combination of the
cross and triple counts. -/
def jointQ (N : ℕ) : Rat := crossQ N + 2 * tripleQ N

theorem crossQ_cast (N : ℕ) :
    (crossQ N : ℝ) = Base61.cross N := by
  unfold crossQ Base61.cross
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]

theorem tripleQ_cast (N : ℕ) :
    (tripleQ N : ℝ) = Base61.triple N := by
  unfold tripleQ Base61.triple
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]

theorem sidesQ_cast (N : ℕ) :
    (sidesQ N : ℝ) = Base61.sides N := by
  unfold sidesQ Base61.sides
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]

theorem jointQ_cast (N : ℕ) :
    (jointQ N : ℝ) = Base61.cross N + 2 * Base61.triple N := by
  unfold jointQ
  rw [Rat.cast_add, Rat.cast_mul, crossQ_cast, tripleQ_cast]
  norm_num

theorem crossQ_nonneg (N : ℕ) : 0 ≤ crossQ N := by
  unfold crossQ
  apply Finset.sum_nonneg
  intro p hp
  positivity

theorem tripleQ_nonneg (N : ℕ) : 0 ≤ tripleQ N := by
  unfold tripleQ
  apply Finset.sum_nonneg
  intro p hp
  positivity

theorem sidesQ_nonneg (N : ℕ) : 0 ≤ sidesQ N := by
  unfold sidesQ
  apply Finset.sum_nonneg
  intro p hp
  positivity

/-- Actual coupling inequality for the three Base61 aggregates. -/
theorem actual_couplingQ (N : ℕ) :
    0 ≤ jointQ N - 2 * tripleQ N + 3 * sidesQ N := by
  have hc := crossQ_nonneg N
  have ht := tripleQ_nonneg N
  have hs := sidesQ_nonneg N
  unfold jointQ
  linarith

theorem actual_coupling_real (N : ℕ) :
    0 ≤ Base61.cross N + 2 * Base61.triple N -
      2 * Base61.triple N + 3 * Base61.sides N := by
  have h := actual_couplingQ N
  rw [← jointQ_cast N, ← tripleQ_cast N, ← sidesQ_cast N]
  exact_mod_cast h

/-- Apply Q19's exact rational correlated row to the actual Base61
aggregates. The isolation row is proved by actual_couplingQ. The
remaining rows are explicit analytic inputs and remain visible here. -/
theorem correlated_lp_of_actual
    {N : ℕ} {E G C D M L : Rat}
    (hJ : jointQ N ≤ jCap)
    (hA : aFloor ≤ tripleQ N)
    (hT : sidesQ N ≤ tCap)
    (hE : eFloor ≤ E)
    (hG : gFloor < G)
    (hSplit : E + M ≤ D)
    (hQ09 : 0 ≤ K * 0 - G - D - C + delta * L)
    (hQ15 : 0 < C - cFloor - Y * jointQ N) :
    M < coupledCap + delta * L := by
  apply finite_lp_correlated (J := jointQ N) (A := tripleQ N)
    (T := sidesQ N) (U := 0)
    hJ hA hT ?_ hE hG hSplit hQ09 hQ15
  have hc := actual_couplingQ N
  linarith

/-- The same bridge after coercion to the real-valued Base61 quantities. -/
theorem correlated_lp_of_actual_real
    {N : ℕ} {E G C D M L : Rat}
    (hJ : jointQ N ≤ jCap)
    (hA : aFloor ≤ tripleQ N)
    (hT : sidesQ N ≤ tCap)
    (hE : eFloor ≤ E)
    (hG : gFloor < G)
    (hSplit : E + M ≤ D)
    (hQ09 : 0 ≤ K * 0 - G - D - C + delta * L)
    (hQ15 : 0 < C - cFloor - Y * jointQ N) :
    (M : ℝ) < (coupledCap : ℝ) + (delta : ℝ) * (L : ℝ) := by
  exact_mod_cast correlated_lp_of_actual hJ hA hT hE hG hSplit hQ09 hQ15

end Article169.R62Q17
