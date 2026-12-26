import Route52.Seven52
import Route52.J07a

/-! Only five ranks and nineteen nonzero tariff slots need estimates.
Their common allowance need not be paid on the other ranks. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.Transfer52
open Finset Tables Angle Pricing Joint Seven52
variable {N : ℕ}

/-- A common additive error d on each of the twenty-four active groups. -/
def Active (N : ℕ) (d : ℝ) : Prop :=
  (∀ i : ℕ, 3 ≤ i → i < 8 → reduced N (charge N) i ≤ (p i + d) * H N) ∧
  (∀ i : ℕ, i < 19 → (∑ q ∈ live N, charge N i (N-q)) ≤ (a i + d) * H N)

theorem groups (hn : threshold ≤ N) {d : ℝ} (hd : 0 ≤ d) (ha : Active N d) :
    Groups N (25/16*d) := by
  refine (J07a.groups_iff N _).mpr ⟨mul_nonneg (by positivity) (P13.hpos (above hn)).le, ?_⟩
  rw [← mul_assoc,show (16:ℝ)/25*(25/16) = 1 by norm_num,one_mul]
  exact ha

theorem original {d : ℝ} (h : Pricing.AngularBounds N d) : Active N (d/2) :=
  ⟨fun i hi hu => h.1 i hi (by omega),fun i hi => h.2 i (by omega)⟩

theorem transfer (hn : threshold ≤ N) {er d eb c : ℝ}
    (hr : Pooled N er) (hd : 0 ≤ d) (ha : Active N d) (hu : Upper N eb)
    (hf : c + er + 4/3*d + eb + 181/(18*10^100) ≤ 3439258/10^12 + 1/25000) :
    c * H N + (J07a.credit N + V17.saving N) / 18 < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  refine lt_of_lt_of_le (add_lt_add_left ?_ _) (J07a.groups_bound hn hr (groups hn hd ha) hu)
  apply mul_lt_mul_of_pos_right _ hp
  linarith only [hf,margin.1]

/-- The same two 10⁻⁵ price tolerances and at most 330 ticks of row error.
No fourth-mark upgrade is needed at [6,7] in this implication. -/
theorem seven_improved (hn : threshold ≤ N) (hr : Seven52.Input .loose N)
    (ha : Active N (5/10^6)) (hu : Upper N (1/10^5)) :
    (5086591:ℝ)/10^12 * H N + (J07a.credit N + V17.saving N) / 18 < (D b170 N:ℝ) :=
  transfer hn (Seven52.pooled .loose hn hr) (by norm_num) ha hu (by norm_num [feeR])

theorem count (hn : threshold ≤ N) (hr : Seven52.Input .loose N)
    (ha : Pricing.AngularBounds N (1/10^5)) (hu : Upper N (1/10^5)) :
    (5086591:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have h := original ha
  rw [show (1:ℝ)/10^5/2 = 5/10^6 by norm_num] at h
  linarith only [seven_improved hn hr h hu,J07a.credit_nonneg N,V17.saving_nonneg N]

theorem article (h : ∀ N, Even N → threshold ≤ N →
    Seven52.Input .loose N ∧ Active N (5/10^6) ∧ Upper N (1/10^5)) : Statement312 := by
  intro N he hn
  obtain ⟨hr,ha,hu⟩ := h N he hn
  linarith only [seven_improved hn hr ha hu,J07a.credit_nonneg N,V17.saving_nonneg N,
    P13.hpos (above hn)]

end Article169.Transfer52
