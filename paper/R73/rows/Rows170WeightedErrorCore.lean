import RowsFast8From190

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo
open GoldbachBelowTwo.Lower170
open GoldbachBelowTwo.Lower170.Wire.Transfer
open GoldbachBelowTwo.Distribution
open GoldbachBelowTwo.Distribution.TransferEuler.Inputs
open GoldbachBelowTwo.Rows170

private lemma rows190_cast_mul_sum (L : List Rows170.Row) (c : ℝ) :
    (L.map (fun r => (r.amp : ℝ) * c)).sum =
      (((L.map Rows170.Row.amp).sum : ℚ) : ℝ) * c := by
  induction L with
  | nil => simp
  | cons r L ih =>
      simp only [List.map_cons, List.sum_cons, ih, Rat.cast_add, add_mul]

/-- Exact kernel-checked sum of the 190 shipped row amplitudes. -/
theorem rows190_amp_sum_exact :
    (Rows170.rows.map Rows170.Row.amp).sum =
      (1755773289 / 2500000 : ℚ) := by
  decide +kernel

/-- A direct consequence of the exact 190-row amplitude certificate. -/
theorem rows190_amp_sum_le_703 :
    (Rows170.rows.map Rows170.Row.amp).sum ≤ (703 : ℚ) := by
  rw [rows190_amp_sum_exact]
  norm_num

/-- The weighted error charge is bounded from pointwise row and rough bounds.
All quantities in this theorem are supplied by the caller. -/
theorem rows190_weighted_error_le
    {R : Rows170PremisesEv} {cap : ℝ}
    (hRough : R.eRough ≤ cap)
    (hRow : ∀ r ∈ Rows170.rows, R.err r.1 ≤ cap) :
    18 * R.eRough +
        (Rows170.rows.map (fun r => (r.amp : ℝ) * R.err r.1)).sum
      ≤ (18 + ((1755773289 / 2500000 : ℚ) : ℝ)) * cap := by
  have hsum :
      (Rows170.rows.map (fun r => (r.amp : ℝ) * R.err r.1)).sum
        ≤ (Rows170.rows.map (fun r => (r.amp : ℝ) * cap)).sum := by
    apply List.sum_le_sum
    intro r hr
    apply mul_le_mul_of_nonneg_left (hRow r hr)
    unfold Rows170.Row.amp
    positivity
  calc
    18 * R.eRough +
        (Rows170.rows.map (fun r => (r.amp : ℝ) * R.err r.1)).sum
        ≤ 18 * cap +
          (Rows170.rows.map (fun r => (r.amp : ℝ) * cap)).sum :=
      add_le_add (mul_le_mul_of_nonneg_left hRough (by norm_num)) hsum
    _ = (18 + ((1755773289 / 2500000 : ℚ) : ℝ)) * cap := by
      rw [rows190_cast_mul_sum, rows190_amp_sum_exact]
      ring


end GoldbachBelowTwo.Lower170.Wire
