import TailEnvelope74
import RankBalance74

/-!
# Coupling the two signed sums to the actual representation count

This uses the same Coupled69.cost as R70A06.balance. The short count pays
the triple charge exactly. Neither of the costs below is assumed small in
the lower bounds themselves.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.CountEnvelope74
open Finset Sift Charge55 Base59
variable {N : ℕ}

/-- The number of short representations contributes directly to D. -/
theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.604119482316445 * H N + 0.6 * Base58.triples N -
      9 * totalErr N - Finish67.charge N < (D b170 N : ℝ) := by
  exact (R70A13.short_raw hn he).trans_le
    (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index, b170])))

def room (N : ℕ) : ℝ :=
  48.266499873372568533 * H N + 0.044993710394892 * (H N / Real.log N) +
    3108.957812339997492 * totalErr N + 1.9018867799994 * R70A12.markedErr N

/-- Compare the numerators pointwise against the original R70A06 bound. -/
theorem gain (hn : threshold ≤ N) :
    48.26421745181925 * H N + 0.044993710394892 * (H N / Real.log N) +
      0.13961884792452 * totalErr N +
      0.00228242155331853 * H N + 3108.8181934920729 * totalErr N < room N := by
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold room
  linarith only [P13.hpos (above hn), Band55.total_nonneg N, hm]

/-- A strictly stronger constant with the original denominator and cost.
No prefix uniformity is used in this estimate. -/
theorem balance (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (room N - Coupled69.cost N) / 27.2389292 <
      (D b170 N:ℝ) := by
  have h := (max_le_iff.mp (TailEnvelope74.joined hn he)).1
  unfold TailEnvelope74.bound66 at h
  have hp := P13.hpos (above hn)
  have hq : H N / Real.log N ≤ H N / 10^20 :=
    div_le_div_of_nonneg_left hp.le (by positivity) (by linarith only [K15.huge hn])
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by norm_num : (0:ℝ) < 27.2389292)]
  unfold room Coupled69.cost Peak66.pending Sharp54.bill
  linarith only [h, short_raw hn he, Sharp54.account hn, hp, hq]

/-- Using the second estimate cancels triples at the smaller multiplier.
The fourth moment remains explicit. -/
def secondCost (N : ℕ) : ℝ :=
  0.6 * Sharp54.bill N + 11.840306 * Finish67.charge N +
    6.85765074 * Quartic70.fourth N + 301.232929200002508 * totalErr N -
    1.9018867799994 * R70A12.markedErr N

theorem balance70 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (45.458715700995540589 * H N + 34.05502011454812 * (H N / Real.log N) -
        secondCost N) / 22.640306 < (D b170 N:ℝ) := by
  have h := (max_le_iff.mp (TailEnvelope74.joined hn he)).2
  unfold TailEnvelope74.bound70 at h
  have hp := P13.hpos (above hn)
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by norm_num : (0:ℝ) < 22.640306)]
  unfold secondCost Sharp54.bill
  linarith only [h, short_raw hn he, Sharp54.account hn, hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

/-- Every disjunct is an outstanding pointwise upper estimate. -/
def Paid (N : ℕ) : Prop :=
  Coupled69.cost N ≤ room N ∨
  secondCost N ≤ 45.458715700995540589 * H N + 34.05502011454812 * (H N / Real.log N) ∨
  RankBalance74.cost N ≤ 0.6239942080042834122510435 * H N

theorem count (hn : threshold ≤ N) (he : Even N) (h : Paid N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  rcases h with h | h | h
  · refine lt_of_le_of_lt ?_ (balance hn he)
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h) (by norm_num))
  · refine lt_of_le_of_lt ?_ (balance70 hn he)
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h) (by norm_num))
  · exact RankBalance74.count_of_cost hn he h

theorem statement (h : ∀ N : ℕ, Even N → threshold ≤ N → Paid N) : Statement312 :=
  fun N he hn ↦ count hn he (h N he hn)

/-- Pointwise version. Only the cost condition for this N is used. -/
theorem integer (hn : E 7 14000 ≤ N) (he : Even N) (h : Paid N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 := by
  have hc := positive_count (above hn) (by norm_num : (0:ℝ) < 3439258/10^12)
    (count hn he h)
  obtain ⟨p,r,q,hp,hr,hq,hs,hb⟩ :=
    (P02.D_iff (by norm_num [b170]) (by norm_num [b170]) N).mp hc
  exact ⟨p,r,q,hp,hr,hq,hs,P17.pin170.mp hb⟩

#print axioms short_raw
#print axioms gain
#print axioms balance
#print axioms balance70
#print axioms count
#print axioms statement
#print axioms integer
end Article169.CountEnvelope74
