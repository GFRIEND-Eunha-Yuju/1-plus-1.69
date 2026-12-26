import Q08
import Q11

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical

namespace Article169.R62Q04

open Finset
open Article169.Base61
open Article169.Base57
open Article169.Base59
open Article169.Sift

variable {N : ℕ}

/-- The middle-strip incidence ledger is exactly the sum of the four
    level-wise singleton ledgers. -/
theorem hits_eq_solo_sum (N : ℕ) :
    hits N = ∑ i ∈ Ico 3 7, solo N i := by
  simpa [Base61.hits] using (BQ11.solo_eq N).symm

/-- The two Q11 incidence identities, recorded together for later
    accounting use. -/
theorem incidence_ledger (N : ℕ) :
    firstBlock N = cross N ∧
      hits N = ∑ i ∈ Ico 3 7, solo N i := by
  exact ⟨BQ11.firstBlock_eq_cross N, hits_eq_solo_sum N⟩

/-- Q08's middle-debit estimate after replacing the aggregate hit count
    by the exact Q11 incidence ledger. -/
theorem midDebit_incidence_bound (hn : threshold ≤ N) :
    midDebit N ≤
      0.207468 * (∑ i ∈ Ico 3 7, solo N i) := by
  have h := BQ08R61.midDebit_upper_numeric (N := N) hn
  rw [hits_eq_solo_sum N] at h
  exact h

/-- The raw bill ledger after charging the middle-strip debit. -/
theorem bill_plus_midDebit_raw (hn : threshold ≤ N) :
    Sharp54.bill N + midDebit N ≤
      Top.total N + 18 * (OffDiagonal.count N : ℝ) -
        J07a.credit N - V17.saving N +
        0.207468 * (∑ i ∈ Ico 3 7, solo N i) := by
  have hmid := midDebit_incidence_bound (N := N) hn
  unfold Sharp54.bill
  linarith

/-- A valid numerical fee-credit accounting inequality.  It combines the
    exact singleton-incidence ledger with the Q08 debit bound and the Q11
    off-diagonal fee-credit estimate. -/
theorem bill_plus_midDebit_le
    (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ U15.rows N, BG06.Uniform (N / r + 1)) :
    Sharp54.bill N + midDebit N ≤
      Top.total N +
        18 * (5.254490106 * H N + BQ12.second N / 100) -
        J07a.credit N - V17.saving N +
        0.207468 * (∑ i ∈ Ico 3 7, solo N i) := by
  have hraw := bill_plus_midDebit_raw (N := N) hn
  have hoff := BQ11.joint_fee_credit (N := N) hn he hb
  linarith

end Article169.R62Q04
