import A98N03
import A94N13
import B95N09

/-! Five angular ranks and a signed AP reserve from the pooled sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Article169.A98N14
open Finset Real Sift Charge55 Angle Tables Pricing
variable {N : ℕ}

def returned (N : ℕ) := 66.842115437247089287 * (H N / log N) +
  11.6595771 * A78N17.plus00 N + Rows94.retained N + J07a.credit N + V17.saving N +
  R70A11.refund N + A94N13.prices N (A94N13.slack N) +
  0.7924528 * (A94N13.lastErr N + A94N13.negative N)

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    65.495296342826135541 * H N + returned N - Rows93.ranks N < 18 * (D12 N:ℝ) := by
  have h := J07a.pooled_upper N
  change (Budget64.S N + J07a.credit N - loss N (W N)) / 18 - (B b170 N:ℝ) ≤ _ at h
  have ht := V17.total_bound hn
  rw [A94N13.total_eq,A94N13.fees] at ht
  unfold returned
  rw [P01.split b170,Nat.cast_add]
  linarith only [h,ht,A94N13.fees_with_refund hn he,Rows97.shifted_full hn he,P13.hpos (above hn)]

def credit (N : ℕ) := returned N + 18 * (((A95N02.far N).card:ℝ) + B95N09.refund N)
def gap (N : ℕ) :=
  (Rows93.ranks N - (14.13363107984548818 * H N + credit N)) / 18

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - gap N < (D b170 N:ℝ) := by
  have h := pooled hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold gap credit
  linarith only [h,B95N09.two_price hn he,P13.hpos (above hn)]

#print axioms pooled
#print axioms margin
end Article169.A98N14
