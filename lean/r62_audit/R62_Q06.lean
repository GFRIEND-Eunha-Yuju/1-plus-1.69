import Q07
import Route60.Direct60
import Route60.Window60
import Route59.Window59

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
open scoped Classical

namespace Article169.R62Q06

/-- The exact weighted actual-prime incidence term required by Q07. -/
def weightedActualPrimeRemainder (N : ℕ) : ℝ :=
  ∑ q ∈ Article169.BQ12.strip N,
    Article169.Base57.pay N q *
      ((Article169.Shift59.long N).filter (fun p => q ∣ N - p)).card

/-- The residual estimate which would close the Q07 branch. -/
def q07RemainderEstimate (N : ℕ) : Prop :=
  0.5775 * ((Article169.Shift59.long N).card : ℝ) -
      weightedActualPrimeRemainder N ≤
    0.73315721247 * Article169.H N

/-- Q07 already supplies the exact transpose from long-complement debits to
weighted actual-prime incidences. -/
theorem weightedActualPrimeRemainder_eq_longMidDebit (N : ℕ) :
    weightedActualPrimeRemainder N = Article169.Q07.longMidDebit N := by
  unfold weightedActualPrimeRemainder
  exact (Article169.Q07.longMidDebit_transpose N).symm

/-- The available transfer theorem from the weighted actual-prime estimate to
Q07's shifted-net estimate. -/
theorem shiftedNet_of_q07RemainderEstimate {N : ℕ}
    (h : q07RemainderEstimate N) :
    Article169.Shift59.shiftedNet N 0.2945 ≤
      0.73315721247 * Article169.H N := by
  apply Article169.Q07.shifted_upper_of_weighted_actual_prime_estimate
  simpa [q07RemainderEstimate, weightedActualPrimeRemainder] using h

/-- The remainder estimate can equivalently be stated with Q07's debit. -/
theorem q07RemainderEstimate_iff {N : ℕ} :
    q07RemainderEstimate N ↔
      0.5775 * ((Article169.Shift59.long N).card : ℝ) -
          Article169.Q07.longMidDebit N ≤
        0.73315721247 * Article169.H N := by
  unfold q07RemainderEstimate
  rw [weightedActualPrimeRemainder_eq_longMidDebit]

/-- The existing rest comparison has the opposite orientation from the
needed lower bound on the weighted actual-prime debit. -/
theorem available_rest_comparison (N : ℕ) :
    Article169.Q07.longMidDebit N ≤
      ∑ p ∈ Article169.Shift59.long N,
        ∑ q ∈ Article169.Base59.rest N p, Article169.Base57.pay N q :=
  Article169.Q07.longMidDebit_le_rest N

/-- The existing Direct estimate, recorded with its exact interface. -/
theorem available_direct_upper {N : ℕ}
    (hn : Article169.threshold ≤ N) (he : Even N)
    (hb : Article169.Prefix54.Uniform N) :
    Article169.Shift59.shiftedNet N 0.2945 <
      1.11971445122 * Article169.H N :=
  Article169.Direct60.upper hn he hb

/-- The existing Window59 charge estimate, recorded with its exact interface. -/
theorem available_window59_charge {N : ℕ}
    (hn : Article169.threshold ≤ N) (he : Even N)
    (hb : Article169.Prefix54.Uniform N) :
    0.5775 * ((Article169.Band59.short N).card : ℝ) +
        Article169.Shift59.shiftedNet N 0.2945 <
      1.19498178983 * Article169.H N :=
  Article169.Window59.charge hn he hb

/-- The existing Window60 upper estimate, recorded with its exact interface. -/
theorem available_window60_upper {N : ℕ}
    (hn : Article169.threshold ≤ N) (he : Even N)
    (hb : Article169.Prefix54.Uniform N) :
    Article169.Shift59.shiftedNet N 0.2945 +
        0.5595322 * ((Article169.Band59.short N).card : ℝ) <
      1.11971445122 * Article169.H N :=
  Article169.Window60.upper hn he hb

end Article169.R62Q06
