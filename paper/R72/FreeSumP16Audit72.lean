import Article169.P04
import Article169.P16
import Article169.Cells

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical

namespace Article169.FreeSumP16Audit72

def unitWeight : ℕ → ℝ := fun _ => 1

theorem unitWeight_bounds {N : ℕ} :
    ∀ p ∈ primes N, 0 ≤ unitWeight p ∧ unitWeight p ≤ 1 := by
  intro p hp
  simp [unitWeight]

/-- The P16 tail estimate is an upper bound on the price expression. -/
theorem p16_large_price {L : ℝ} (hL : 4600 ≤ L) :
    P16.price 0.501 L < 0.01381284074 := by
  have h := P16.large hL
  have heq : (0.0420627 - 0.02824985926 : ℝ) = 0.01381284074 := by
    norm_num
  rw [heq] at h
  exact h

/-- P04 turns a lower bound on freeSum and an upper bound on wedgeSum
into a lower bound on the counted representations. -/
theorem prices_free_lower
    {N : ℕ} {M lo hi : ℝ}
    (h : Prices N unitWeight M lo hi) :
    lo * (M * H N) ≤ freeSum N unitWeight :=
  h.1

theorem prices_wedge_upper
    {N : ℕ} {M lo hi : ℝ}
    (h : Prices N unitWeight M lo hi) :
    wedgeSum bAll N unitWeight ≤ hi * (M * H N) :=
  h.2

/-- The P16 interface is still only a price upper bound. -/
theorem p16_does_not_close_prices_interface_shape
    {N : ℕ} {M lo hi : ℝ} :
    (Prices N unitWeight M lo hi) =
      (lo * (M * H N) ≤ freeSum N unitWeight ∧
        wedgeSum bAll N unitWeight ≤ hi * (M * H N)) := by
  rfl

theorem d_lower_of_free_and_wedge
    {N : ℕ} (_hN : 4 ≤ N) {c u : ℝ}
    (hfree : c * H N ≤ freeSum N unitWeight)
    (hwedge : wedgeSum bAll N unitWeight ≤ u * H N) :
    (c - u) * H N ≤ (D bAll N : ℝ) := by
  have hp := P04.weighted bAll N unitWeight 1 (by norm_num) (unitWeight_bounds (N := N))
  linarith

/-- The exact freeSum coefficient needed if the P16 tail price
is used to seek the 63.746435269887 ledger coefficient. -/
theorem required_free_sum_coefficient :
    (63.746435269887 + 0.01381284074 : ℝ) = 63.760248110627 := by
  norm_num

/-- This is the strongest direct transfer that the present P16 price
interface would give after supplying the missing freeSum lower bound. -/
theorem d_lower_from_target_free_sum
    {N : ℕ} (hN : 4 ≤ N)
    (hfree : 63.760248110627 * H N ≤ freeSum N unitWeight)
    (hwedge : wedgeSum bAll N unitWeight ≤ 0.01381284074 * H N) :
    63.746435269887 * H N ≤ (D bAll N : ℝ) := by
  have h := d_lower_of_free_and_wedge (N := N) (c := 63.760248110627)
      (u := 0.01381284074) hN hfree hwedge
  have heq : (63.760248110627 - 0.01381284074 : ℝ) = 63.746435269887 := by
    norm_num
  rw [heq] at h
  exact h

/-- P16 supplies a price inequality only. It does not supply either
the freeSum lower bound or the wedgeSum bound needed by the transfer. -/
def MissingFreeSumInput : Prop :=
  ∀ N : ℕ, 4 ≤ N →
    63.760248110627 * H N ≤ freeSum N unitWeight

#print axioms unitWeight_bounds
#print axioms prices_free_lower
#print axioms prices_wedge_upper
#print axioms p16_does_not_close_prices_interface_shape
#print axioms p16_large_price
#print axioms d_lower_of_free_and_wedge
#print axioms required_free_sum_coefficient
#print axioms d_lower_from_target_free_sum

end Article169.FreeSumP16Audit72
