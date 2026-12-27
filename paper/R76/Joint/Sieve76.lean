import B76N06
import B76N10
import B76N17
import Pool76

/-! Finite and eventual budgets. The row allowance is unrelated to
the exponent of the target prime factor. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.Sieve76
open Finset Sift Base57 BQ16 Anchor57 Charge55
variable {N p : ℕ}

open Filter

theorem pooled_of_error (hn : threshold ≤ N) (he : Even N)
    (h : totalErr N ≤ 0.032405665750143059 * H N) : Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := B76N17.floor_bound hn he
  unfold Budget64.S at hs
  unfold R
  linarith only [hs,h,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    65.058996053481312873 * H N < Budget64.S N := by
  linarith only [B76N17.floor_bound hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.627077956466627847 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  have hs := lower hn he hb
  unfold Budget64.S at hs
  unfold R
  linarith only [hs,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    65.058996053481312873 * H N < Budget64.S N ∧
    Joint.Pooled N 1.627077956466627847 ∧ Budget64.rowFee N ≤ 1.627077956466627847 ∧
    Joint.Pooled N 1.699998 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨lower hn he hb,pooled hn he hb,(Budget64.exact_rows hn _).mp (pooled hn he hb),
    pooled_of_error hn he (by linarith only [Band55.small_error hn hb,P13.hpos (above hn)])⟩

def low (N : ℕ) : ℝ := Next75A10.low N + 18 * (OffDiagonal.count N:ℝ) -
    J07a.credit N - V17.saving N - B76N06.credits N - A76N20.negative N

def marked (N : ℕ) : ℝ := A76N10.marked N + 18 * (OffDiagonal.count N:ℝ) -
    J07a.credit N - V17.saving N - B76N06.credits N - A76N20.negative N - B76N10.refund N

theorem count (hn : threshold ≤ N) (he : Even N) :
    65.058996053481312873 * H N - 40.504052400000585040524 * totalErr N -
      Pool76.bill N < 18 * (D b170 N:ℝ) := by
  unfold Pool76.bill
  linarith only [B76N17.floor_bound hn he,A76N20.account hn,P13.hpos (above hn)]

theorem low_count (hn : threshold ≤ N) (he : Even N) :
    51.664720586711312873 * H N - 280.481560800000585040524 * totalErr N -
      low N < 18 * (D b170 N:ℝ) := by
  have h := count hn he
  have hh := B76N06.bill hn he
  unfold B76N06.low at hh
  unfold Pool76.bill at h
  unfold low
  linarith only [h,hh]

theorem marked_count (hn : threshold ≤ N) (he : Even N) :
    19.033738796711312873 * H N - 292.950788010000585040524 * totalErr N -
      marked N < 18 * (D b170 N:ℝ) := by
  have h := low_count hn he
  rw [low,A76N10.split_low] at h
  unfold marked
  linarith only [h,B76N10.empty_upper hn he]

#print axioms eventual
#print axioms marked_count
end Article169.Sieve76
