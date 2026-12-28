import A93N10
import B90N03

/-! An obstruction to reducing the switched upper bound while retaining the
entire original refund. The unspent payment is kept explicitly. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000
namespace Article169.A98N09
open A90N09 (edge refund)
variable {N : ℕ}

theorem gross_identity (hn : threshold ≤ N) :
    (B b170 N : ℝ) + refund N edge / 2 + (A93N10.hits N).card =
      (B90N09.mass N + B90N03.unused N) / 2 + A93N10.defect N := by
  have h : B90N09.mass N =
      B90N03.negative N + B90N03.falsePlus N + B90N09.primeMass N :=
    B90N03.rough_eq N
  unfold B90N03.unused
  linarith only [h, A93N10.bad_exact hn]

theorem gross_floor (hn : threshold ≤ N) (he : Even N) :
    1.97704949999999999999359 * H N + B90N03.unused N / 2 ≤
      (B b170 N : ℝ) + refund N edge / 2 := by
  have hd : 0 ≤ A93N10.defect N :=
    le_trans (by positivity) (A93N10.defect_bounds hn).1
  linarith only [gross_identity hn, B90N09.mass_lower hn he,
    (A93N10.hit_bound hn he).2, hd]

theorem refund_obstruction (hn : threshold ≤ N) (he : Even N) :
    0.76685464909613648126939 * H N <
      (B b170 N : ℝ) + refund N edge / 2 := by
  linarith only [gross_floor hn he, B90N03.unused_nn hn, P13.hpos (above hn)]

/-- Even after using the available log upper bound and retaining the
old error budget, any coefficient for this majorant must exceed 5.54. -/
theorem price_floor (hn : threshold ≤ N) (he : Even N) {C : ℝ}
    (hu : (B b170 N : ℝ) + refund N edge / 2 ≤
      (C * 0.356677801085671162198 + 1/10^37) * H N) : 5.54 < C := by
  by_contra! h
  have hp := P13.hpos (above hn)
  linarith only [gross_floor hn he, B90N03.unused_nn hn, hu, hp,
    mul_le_mul_of_nonneg_right h hp.le]

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

/-- At level exponent θ, on every band with s = θ/α ≤ 3,
the leading normalized linear sieve price is independent of α. -/
theorem plateau {s θ : ℝ} (hs : 0 < s) (hu : s ≤ 3)
    (ht : 0 < θ) (hle : θ ≤ 1/2) :
    8 ≤ 4 * (s * buchstabF cBuchstab s) / (cBuchstab * θ) := by
  have hc : 0 < cBuchstab := cBuchstab_pos
  rw [buchstabF_on_zero_three _ hs hu, mul_div_cancel₀ _ hs.ne',
    le_div_iff₀ (mul_pos hc ht)]
  linarith only [mul_le_mul_of_nonneg_left hle hc.le]

#print axioms gross_identity
#print axioms gross_floor
#print axioms refund_obstruction
#print axioms price_floor
#print axioms plateau
end Article169.A98N09
