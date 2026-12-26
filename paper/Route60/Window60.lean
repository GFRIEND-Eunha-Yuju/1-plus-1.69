import Route60.Direct60
import Route60.Q15

/-! An unconditional interval for the signed first-band expression,
with the remaining upper estimate explicitly separated. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 24576
open scoped Classical
namespace Article169.Window60
open Finset Filter Base59 Base60 Shift59 Band59
variable {N : ℕ}

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.73315919865 * H N < Base60.charge N := by
  exact BQ15.residual hn he hb

theorem upper (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    shiftedNet N 0.2945 + 0.5595322 * ((short N).card:ℝ) < 1.11971445122 * H N := by
  linarith only [Direct60.signed_cap hn he hb,Nat.cast_nonneg (α := ℝ) (short N).card]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.73315919865 * H N < 0.5775 * ((short N).card:ℝ) + shiftedNet N 0.2945 ∧
    shiftedNet N 0.2945 + 0.5595322 * ((short N).card:ℝ) < 1.11971445122 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨lower hn he hb,upper hn he hb⟩

theorem short_count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hf : shiftedNet N 0.2945 ≤ 0.73315721247 * H N) :
    (3439258:ℝ)/10^12 * H N < ((short N).card:ℝ) := by
  have hl := lower hn he hb
  unfold Base60.charge at hl
  linarith only [hl,hf,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hf : shiftedNet N 0.2945 ≤ 0.73315721247 * H N) {b : ℝ} (hle : index ≤ b) :
    (3439258:ℝ)/10^12 * H N < (D b N:ℝ) :=
  (short_count hn he hb hf).trans_le (Nat.cast_le.mpr (lower_count hn hle))

theorem obstruction (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.73315721247 * H N < shiftedNet N 0.2945 ∧ shiftedNet N 0.2945 < 1.11971445122 * H N := by
  refine ⟨lt_of_not_ge fun hf => ?_,Direct60.upper hn he hb⟩
  exact h.not_gt (count hn he hb hf (by norm_num [index,b170]))

end Article169.Window60
