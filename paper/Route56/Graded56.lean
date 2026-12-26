import Route55.Positive55
import Route55.D18

/-! Pair costs in units of ten millionths. Symmetry keeps the cost independent of orientation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Graded56
open Finset Tables Sift Duo55

def tariff : List ℕ → ℤ
  | [0,0] => 106415096
  | [0,1] | [1,0] => 40521458
  | [0,2] | [2,0] => 39663339
  | [1,1] => 115169109
  | [1,2] | [2,1] => 5660375
  | [2,2] => 25686268
  | _ => 0

def value (s : List ℕ) : ℤ :=
  180000000 - (s.map Duo55.fee).sum - ((s.sublistsLen 2).map tariff).sum

def rate (N : ℕ) (t : Finset ℕ) : ℝ :=
  (tariff (Core53.labels (Tables.level N) t) : ℝ) / 10^7
def weighted (N : ℕ) : ℝ :=
  ∑ t ∈ duo N, rate N t * V04.restricted N ordinary (fun _ => 1) (modulus t)

theorem bounds (x : List ℕ) : 0 ≤ tariff x ∧ tariff x ≤ 120000000 := by
  unfold tariff
  split <;> norm_num

theorem rate_bounds (N : ℕ) (t : Finset ℕ) : 0 ≤ rate N t ∧ rate N t ≤ 12 := by
  have h := bounds (Core53.labels (Tables.level N) t)
  have h0 : (0:ℝ) ≤ tariff (Core53.labels (Tables.level N) t) := by exact_mod_cast h.1
  have h1 : (tariff (Core53.labels (Tables.level N) t) : ℝ) ≤ 120000000 := by exact_mod_cast h.2
  unfold rate
  constructor <;> linarith only [h0,h1]

theorem dominates (x : List ℕ) : BD18.debitPair true x ≤ tariff x := by
  unfold tariff BD18.debitPair
  split <;> simp_all
  split <;> simp_all

theorem short (s : List ℕ) (hl : s.length ≤ 8) (hs : ∀ i ∈ s, i < 16) :
    value s ≤ Tables.units s := by
  refine le_trans ?_ (BD18.graded_lower true s hl hs)
  unfold value BD18.graded
  exact sub_le_sub_left (List.sum_le_sum fun i _ => dominates i) _

end Article169.Graded56
