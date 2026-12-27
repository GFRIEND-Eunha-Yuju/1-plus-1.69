import QuarticEnvelope74
import R70A13
import R71A04
import R71A12
import R71A13
import R71A14
import R71A15
import R66A14

/-!
# Short representations with the rank charges retained

The mixed and triple lower bounds apply to the same first band.
The low-multiplicity credit remains in the sum throughout.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.RankBalance74
open Finset Filter Sift Charge55 Base59
variable {N : ℕ}

/-- Keep the two rank charges and the low-multiplicity credit separate
from the progression error. -/
def ranks (N : ℕ) : ℝ :=
  R66A11.rankWeight N 3 + R66A11.rankWeight N 4 - R71A15.lowSpill N

def cost (N : ℕ) : ℝ := ranks N + 34.7307399 * totalErr N

theorem spill (hn : threshold ≤ N) (he : Even N) :
    0.0153782505986044122510435 * H N - 23.9307399 * totalErr N + R71A15.lowSpill N <
      Finish67.spill N := by
  linarith only [R71A15.mixed_with_low hn, R70A15.outside_le_spill hn,
    R71A12.mixed_lower hn he, R71A13.triples hn he, QuarticEnvelope74.bound hn he,
    P13.hpos (above hn)]

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.6239976472622834122510435 * H N - cost N < ((Band59.short N).card : ℝ) := by
  have hs := R70A13.short_raw hn he
  unfold Finish67.charge at hs
  unfold cost ranks
  linarith only [hs, spill hn he, R71A13.triples hn he]

theorem actual (hn : threshold ≤ N) (he : Even N) :
    0.6239976472622834122510435 * H N - cost N < (D b170 N : ℝ) := by
  exact (short hn he).trans_le
    (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index, b170])))

/-- This form leaves no numerical cutoff implicit, but it still carries
the actual rank and progression charges. -/
theorem count_of_cost (hn : threshold ≤ N) (he : Even N)
    (h : cost N ≤ 0.6239942080042834122510435 * H N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  linarith only [actual hn he, h]

theorem count_of_ranks (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : ranks N ≤ 0.623994208004283412251043 * H N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  apply count_of_cost hn he
  unfold cost
  linarith only [h, Band55.small_error hn hb, P13.hpos (above hn)]

/-- A positive allowance for the two ranks after the low credit, for the
short-count input used by the shifted-window test. -/
theorem short_margin (hn : threshold ≤ N) (he : Even N)
    (h : cost N ≤ 0.0077966291512834122510435 * H N) :
    0.616201018111 * H N < ((Band59.short N).card : ℝ) := by
  linarith only [short hn he, h]

theorem shifted (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : cost N ≤ 0.0077966291512834122510435 * H N) :
    Shift59.shiftedNet N 0.2945 < 0.73315721247 * H N := by
  linarith only [R66A14.signed_cap hn he hb, short_margin hn he h, P13.hpos (above hn)]

theorem overlap (hn : threshold ≤ N) (he : Even N) :
    0.6239976472622834122510435 * H N - 34.7307399 * totalErr N -
      R70A04.independent N + (589 / 1698 : ℝ) * R70A04.lowHits N +
      R71A04.surplusSum N + R71A15.lowSpill N < (D b170 N : ℝ) := by
  have ho := R71A04.overlap_charge hn
  unfold Finish67.charge R71A04.overlapCharge at ho
  have ha := actual hn he
  unfold cost ranks at ha
  linarith only [ho, ha]

theorem statement_of_cost
    (h : ∀ N : ℕ, Even N → threshold ≤ N → cost N ≤ 0.6239942080042834122510435 * H N) :
    Statement312 := fun N he hn ↦ count_of_cost hn he (h N he hn)

theorem eventual_of_ranks
    (h : ∀ᶠ N : ℕ in atTop, Even N → ranks N ≤ 0.623994208004283412251043 * H N) :
    ∀ᶠ N : ℕ in atTop, Even N → (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold, h] with N hb hn hr he
  exact count_of_ranks hn he hb (hr he)

#print axioms spill
#print axioms short
#print axioms actual
#print axioms count_of_cost
#print axioms count_of_ranks
#print axioms short_margin
#print axioms shifted
#print axioms overlap
#print axioms statement_of_cost
#print axioms eventual_of_ranks
end Article169.RankBalance74
