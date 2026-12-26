import Article169.Distribution51
import Article169.Concentration
import Article169.I13
import Article169.I14
import Article169.I16
import Article169.M67
import Article169.R57

/-! The switched upper sums and the adaptive lower sum in one inequality. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000
open scoped Classical
namespace Article169.Assembly51
open Finset Real Thin Sift Joint Diagonal51 Separated
variable {N : ℕ}

def triple0 (N : ℕ) := ∑ r ∈ G14.outer N, ∑ q ∈ G14.middle N r,
  18 * G18.main N r q ⌊(N : ℝ)^(1/6 : ℝ) / (1 + log N)^3⌋₊
def triple1 (N : ℕ) := ∑ r ∈ latePrimes N, ∑ q ∈ G18.rows N r (highStart N),
  Band.value N r * G18.main N r q ⌊(N:ℝ)^(0.147:ℝ)⌋₊
def quad1 (N : ℕ) := ∑ r ∈ G15.first N, ∑ q ∈ G15.second N r, ∑ s ∈ G15.third N r q,
  Band.value N r * I14.main N r q s ⌊(N : ℝ)^(0.1472499999995 : ℝ)⌋₊
def switched (N : ℕ) := triple0 N + triple1 N + quad1 N

theorem angle (hn : threshold ≤ N) (he : Even N) :
    cost N ≤ switched N + (2/10^100 + 1/10^150) * H N := by
  unfold switched triple0 triple1 quad1
  rw [Savings.three hn]
  linarith only [I13.fixed_level hn he, G18.fixed_level hn he, I14.fixed_level hn he]

theorem early (hn : threshold ≤ N) (he : Even N) :
    4.716 * Weighted.x N / Z13.G (G19.support N (radius N)) ≤
      earlyForm N (radius N) (w N) (density N) := by
  unfold w
  rw [I08.earlyForm_eq he (I05.radius_pos hn)]
  have hg := I16.G_pos he (I05.radius_pos hn)
  have hx : 0 ≤ Weighted.x N := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hg.le
  linarith only [mul_le_mul_of_nonneg_right (I16.deficit_radius hn he) hx]

theorem initial_positive (hn : threshold ≤ N) (he : Even N) :
    0 < earlyForm N (radius N) (w N) (density N) := by
  have hg := I16.G_pos he (I05.radius_pos hn)
  have hx : 0 < Weighted.x N := by
    have h : 4 ≤ N := tower_facts.2.1.trans hn
    unfold Weighted.x
    exact_mod_cast (show (0:ℕ) < N-2 by omega)
  exact lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hx) hg) (early hn he)

theorem original (hn : threshold ≤ N) :
    |(sumAP N (small N ordinary) (combined N) + gain N) -
      (18 * ((Cut.dead N).card:ℝ) + Five.total N + (Thin.main N - cost N))| ≤
        2 * H N / 10^143 := by
  rw [Joint.on_pool, R57.pool_split hn, abs_sub_comm]
  convert Savings.transfer hn using 2
  ring

theorem floor_original (hn : threshold ≤ N) (he : Even N) :
    -43756 * H N ≤ sumAP N (small N ordinary) (combined N) := by
  linarith only [M67.pooled_lower N, Concentration.survivors hn he, P13.hpos (above hn)]

theorem of_budget (hn : threshold ≤ N) {e : ℝ}
    (hb : (R - 18*e) * H N + gain N + 2 * H N / 10^143 ≤
      18 * ((Cut.dead N).card:ℝ) + Five.total N) : Joint.Pooled N e := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  linarith only [hb,(abs_le.mp (original hn)).1,F06.main_sub_cost_nonneg N]

def net (N : ℕ) := mainTerm N + rebate N - log N * switched N
def tolerance (N : ℕ) :=
  2 * H N / 10^140 + log N * ((2/10^100 + 37/10^150) * H N)

theorem finite (hn : threshold ≤ N) (he : Even N) :
    net N + Diagonal51.error N - (tolerance N - H N / 10^140) ≤
      log N * (Thin.main N - cost N) := by
  have hl : 0 ≤ log N := by linarith only [K15.huge hn]
  unfold net tolerance
  linarith only [Diagonal51.balance hn he,mul_le_mul_of_nonneg_left (angle hn he) hl]

theorem of_distribution (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    net N - tolerance N ≤ log N * (Thin.main N - cost N) := by
  linarith only [finite hn he,(abs_le.mp (Distribution51.signed_error hn he hb)).1]

theorem count_lower (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    net N - tolerance N ≤ log N * (18 * (D b170 N:ℝ)) := by
  have hl : 0 ≤ log N := by linarith only [K15.huge hn]
  exact (of_distribution hn he hb).trans (mul_le_mul_of_nonneg_left (CoreFits.interval hn).2 hl)

end Article169.Assembly51
