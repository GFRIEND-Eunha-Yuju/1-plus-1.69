import EKZero051
import EKIterBridge051
import EKEnvelope051
import EKMajor051
import EKTransfer051
import EKRaw051
import EKSquare051

/-! The actual compact sequence has a common square bound after two transfers.
This closes the compact-test approximation without any spectral-table input. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open MeasureTheory Set Filter Topology
namespace GoldbachBelowTwo.Hydra051.EKLimit
open FoldPairs

theorem twiceTest_mass (b : ℝ) : ∃ B, tailTestsL2 (twiceTest b) B := by
  obtain ⟨C,hC,u⟩ := iter_uniform
  obtain ⟨D,_,env⟩ := expansion_envelope b C hC
  refine tailTests_of_envelope b (‖(Real.sinh b : ℂ) / 8‖ * D) (twiceTest b)
    (twiceTest_continuous b) ?_
  intro k x hx
  have h := env (zeroCut k) x hx (fun j hj =>
    u k (zeroCut k) (zeroCut_smooth k) (fun _ hy => zeroCut_pos k hy) j hj x hx)
  rw [twiceTest, transferred_eq b k hx, norm_mul, norm_mul,
      Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).trans_eq
    (by ring)

/-- The constant is chosen before all cutoffs and all real orders. -/
theorem tail_uniform : ∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ k : ℕ, ∀ t : ℝ, 1 < |t| →
    ‖negK (EKTest.u b k) t‖ ≤ C * ((1 + |t|) ^ 3)⁻¹ := by
  apply tail_of_l2_and_pairing kernel_l2
  intro b _
  obtain ⟨B, hb⟩ := twiceTest_mass b
  exact ⟨twiceTest b, B, hb, fun k t _ => twice_pairing b k t⟩

/-- No `ap` hypothesis and no analytic input: the very tests used in the trace. -/
theorem compact_approx : EKUnique.approx test negK := approx_of_tail tail_uniform
end GoldbachBelowTwo.Hydra051.EKLimit
