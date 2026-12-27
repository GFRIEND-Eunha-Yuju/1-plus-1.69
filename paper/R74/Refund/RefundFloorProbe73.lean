import R64A01
import R71A13
import R71A14

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.RefundFloorProbe73
open Finset Filter Real Sift Duo55 Charge55
variable {N : ℕ}

theorem moment_four_eq (N : ℕ) :
    (R64A01.moment N 4 : ℝ) = Quartic70.fourth N := by
  simp [R64A01.moment, Quartic70.fourth]

theorem floor_four (hn : threshold ≤ N) :
    4 / 11 * Quartic70.fourth N ≤ Third58.refund N := by
  rw [← moment_four_eq]
  exact (le_max_left _ _).trans (R64A01.refund_floor hn)

theorem refund_le_four (N : ℕ) : Third58.refund N ≤ Quartic70.fourth N := by
  unfold Third58.refund Quartic70.fourth
  refine sum_le_sum fun p _ => ?_
  apply Nat.cast_le.mpr
  cases (Anchor57.start N p).card with
  | zero => decide
  | succ k =>
    rw [Nat.succ_sub_one, Nat.choose_succ_succ]
    omega

def HasFloor (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n → c * H n ≤ f n

theorem positive_refund_iff_fourth :
    HasFloor Third58.refund ↔ HasFloor Quartic70.fourth := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [h] with n hN he
    exact (hN he).trans (refund_le_four n)
  · rintro ⟨c, hc, h⟩
    refine ⟨4 / 11 * c, by positivity, ?_⟩
    filter_upwards [h, eventually_ge_atTop threshold] with n hN hn he
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hN he) (by norm_num : (0 : ℝ) ≤ 4 / 11)).trans
      (floor_four hn)

/-- An abstract histogram, matching the actual four low moments. -/
theorem third_cannot_force (hn : threshold ≤ N) (he : Even N)
    (hb : Prefix54.Uniform N) (c : ℝ) (hc : 0 < c) :
    ∃ w : Fin 4 → ℕ,
      (∀ k : ℕ, k ≤ 3 → (∑ i : Fin 4, w i * i.val.choose k) = R64A01.moment N k) ∧
      0.00749985724538 * H N < ((∑ i : Fin 4, w i * i.val.choose 3 : ℕ) : ℝ) ∧
      (∑ i : Fin 4, w i * i.val.choose 4) = 0 ∧
      ((∑ i : Fin 4, w i * (i.val - 1).choose 3 : ℕ) : ℝ) < c * H N := by
  obtain ⟨w, hw, hz⟩ := R64A01.countermodel hn he hb
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · rw [hw 3 (by decide), show (R64A01.moment N 3 : ℝ) = Base58.triples N by
      simp [R64A01.moment, Base58.triples]]
    linarith only [R71A13.triples hn he, Band55.small_error hn hb, P13.hpos (above hn)]
  · exact sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt i.isLt, mul_zero]
  · rw [hz, Nat.cast_zero]
    exact mul_pos hc (P13.hpos (above hn))

theorem refund_cap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Third58.refund N < 0.00195622544431 * H N := by
  linarith only [refund_le_four N, R71A14.bound_refined hn he, Band55.small_error hn hb,
    P13.hpos (above hn)]

theorem net_quartic (hn : threshold ≤ N) (he : Even N) :
    -(0.02898216993581 * H N) - 58 * totalErr N ≤
      5.3207547 * Third58.refund N - 16.7501726 * Quartic70.fourth N := by
  have he0 : 0 ≤ totalErr N := by unfold totalErr; positivity
  linarith only [floor_four hn, R71A14.bound_refined hn he, P13.hpos (above hn), he0]

#print axioms R64A01.refund_floor
#print axioms R71A13.triples
#print axioms moment_four_eq
#print axioms floor_four
#print axioms refund_le_four
#print axioms positive_refund_iff_fourth
#print axioms third_cannot_force
#print axioms refund_cap
#print axioms net_quartic
end Article169.RefundFloorProbe73

