import Article169.Assembly51
import Article169.I11

/-! At a common level the two main terms have a strictly positive difference.
Switching to admissible moduli incurs an explicit change of denominators.
That change is retained with its sign. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
open scoped Classical
namespace Article169.Reserve51
open Finset Real Separated Diagonal51
variable {N : ℕ}

def unitMass (N D : ℕ) := Weighted.x N / Z13.G (G19.support N D)
def common (N : ℕ) := unitMass N (radius N) *
  (G19.coefficient N (Band.tariff N) - 18 * deficit N (radius N))
def change (N : ℕ) := ∑ q ∈ G19.late N, Band.tariff N q * Z13.a q *
  (unitMass N (adaptive N q) - unitMass N (radius N))

theorem mass_pos (hn : threshold ≤ N) (he : Even N) :
    0 < unitMass N (radius N) := by
  have h : 4 ≤ N := tower_facts.2.1.trans hn
  refine div_pos ?_ (I16.G_pos he (I05.radius_pos hn))
  unfold Weighted.x
  exact_mod_cast (show (0:ℕ) < N-2 by omega)

theorem margin (hn : threshold ≤ N) :
    4.06915 < G19.coefficient N (Band.tariff N) := by
  simpa only [G19.coefficient, Z13.a, mul_one_div] using
    G10.tariff_gap hn (s := G19.late N) (filter_subset _ _)

theorem deficit_le (hn : threshold ≤ N) (he : Even N) :
    deficit N (radius N) ≤ 0.19401 :=
  I11.deficit_bound hn he (I11.radius_scale hn).1 (I11.radius_scale hn).2

theorem early (hn : threshold ≤ N) (he : Even N) :
    14.50782 * unitMass N (radius N) ≤ earlyForm N (radius N) (w N) (density N) := by
  unfold w
  rw [I08.earlyForm_eq he (I05.radius_pos hn), mul_div_assoc]
  change _ ≤ 18 * unitMass N (radius N) * _
  linarith only [mul_le_mul_of_nonneg_right (deficit_le hn he) (mass_pos hn he).le]

theorem common_lower (hn : threshold ≤ N) (he : Even N) :
    0.57697 * unitMass N (radius N) < common N := by
  rw [common, mul_comm (unitMass _ _)]
  apply mul_lt_mul_of_pos_right _ (mass_pos hn he)
  linarith only [margin hn, deficit_le hn he]

theorem positive (hn : threshold ≤ N) (he : Even N) : 0 < common N :=
  (mul_pos (by norm_num) (mass_pos hn he)).trans (common_lower hn he)

theorem correction (N : ℕ) : mainTerm N + change N = common N := by
  unfold mainTerm change common G19.coefficient unitMass
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  have h : (∑ q ∈ G19.late N, Band.tariff N q * Z13.a q *
      (Weighted.x N / Z13.G (G19.support N (adaptive N q)))) =
      (∑ q ∈ G19.late N, Band.tariff N q * Z13.a q * Weighted.x N /
        Z13.G (G19.support N (adaptive N q))) :=
    sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm
  rw [h]
  have h' : (∑ q ∈ G19.late N, Band.tariff N q * Z13.a q *
      (Weighted.x N / Z13.G (G19.support N (radius N)))) =
      (∑ q ∈ G19.late N, Weighted.x N / Z13.G (G19.support N (radius N)) *
        (Band.tariff N q * Z13.a q)) := sum_congr rfl fun _ _ => mul_comm _ _
  rw [h']
  ring

theorem adaptive_lower (hn : threshold ≤ N) (he : Even N) :
    0.57697 * unitMass N (radius N) - change N < mainTerm N := by
  linarith only [correction N,common_lower hn he]

theorem net_lower (hn : threshold ≤ N) (he : Even N) :
    0.57697 * unitMass N (radius N) + rebate N -
      (change N + log N * Assembly51.switched N) < Assembly51.net N := by
  unfold Assembly51.net
  linarith only [adaptive_lower hn he]

end Article169.Reserve51
