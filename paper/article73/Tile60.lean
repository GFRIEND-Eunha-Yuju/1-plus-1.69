import Radial60

/-! Unfold a shifted positive Fourier mode over the integer translates of a unit interval.
The tiling is a disjoint union, with no need for endpoint or conditional convergence rules. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open MeasureTheory Set Complex GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.Tile60
open Radial60

/-- Unconditional summation of the translated interval integrals, for any real shift. -/
theorem hasSum_tiles {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Integrable f) (d : ℝ) :
    HasSum (fun j : ℤ ↦ ∫ x in (0:ℝ)..1, f (x - d - j)) (∫ x, f x) := by
  have h := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc)
    (Set.pairwise_disjoint_Ioc_add_intCast (-d)) hf.integrableOn
  rw [iUnion_Ioc_add_intCast, setIntegral_univ] at h
  apply (Equiv.neg ℤ).hasSum_iff.mp
  have tile (j : ℤ) : (∫ x in (0:ℝ)..1, f (x - d - ((-j : ℤ) : ℝ))) =
      ∫ x in Ioc (-d + (j:ℝ)) (-d + j + 1), f x := by
    rw [intervalIntegral.integral_comp_sub_right (fun y ↦ f (y - ((-j : ℤ) : ℝ))) d,
      intervalIntegral.integral_comp_sub_right f, Int.cast_neg, zero_sub, sub_neg_eq_add,
      sub_neg_eq_add, show 1 - d + (j:ℝ) = -d + j + 1 by ring,
      intervalIntegral.integral_of_le (by linarith)]
  simpa only [Function.comp_def, Equiv.neg_apply, tile] using h

/-- Positive frequency, with the oscillation translated along with the radial function. -/
theorem line_tsum {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {s : ℂ} (hs : 1/2 < s.re) (d : ℝ) :
    (∑' j : ℤ, ∫ x in (0:ℝ)..1, line m k s (x - d - j)) = ∫ x, line m k s x :=
  (hasSum_tiles (line_W hm hk hs).1 d).tsum_eq

/-- Evaluation of the translated series, in the normalization of `Axis53.W`. -/
theorem line_hasSum_W {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {s : ℂ} (hs : 1/2 < s.re) (d : ℝ) :
    HasSum (fun j : ℤ ↦ ∫ x in (0:ℝ)..1, line m k s (x - d - j))
      ((Real.pi:ℂ)^s / Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * Axis53.W m k s) := by
  obtain ⟨hi, he⟩ := line_W hm hk hs
  rw [← he]
  exact hasSum_tiles hi d

/-- Keeping the Fourier test at `x` rather than `x-d-j` leaves exactly `e(-m*d)`. -/
lemma phase_eq (m k : ℕ) (s : ℂ) (d x : ℝ) (j : ℤ) :
    (((k:ℝ) / ((x - d - j)^2 + (k:ℝ)^2) : ℝ) : ℂ)^s * eAdd (-((m:ℤ):ℝ)*x) =
      eAdd (-((m:ℤ):ℝ)*d) * line m k s (x - d - j) := by
  have add (a b : ℝ) : eAdd (a+b) = eAdd a * eAdd b := by
    simp only [eAdd, Complex.ofReal_add, mul_add, Complex.exp_add]
  have unit : eAdd (((m:ℤ) * j : ℤ) : ℝ) = 1 := by
    rw [eAdd, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
  rw [line, mul_left_comm (eAdd _), ← add,
    show -((m:ℤ):ℝ)*d + -((m:ℤ):ℝ)*(x-d-j) =
      -((m:ℤ):ℝ)*x + (((m:ℤ) * j : ℤ) : ℝ) by rw [Int.cast_mul]; ring,
    add, unit, mul_one]

/-- The original Fourier projection, with only the radial factor shifted. -/
theorem phase_hasSum_W {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {s : ℂ} (hs : 1/2 < s.re)
    (d : ℝ) :
    HasSum (fun j : ℤ ↦ ∫ x in (0:ℝ)..1,
      (((k:ℝ) / ((x - d - j)^2 + (k:ℝ)^2) : ℝ) : ℂ)^s * eAdd (-((m:ℤ):ℝ)*x))
      (eAdd (-((m:ℤ):ℝ)*d) *
        ((Real.pi:ℂ)^s / Gamma s * (m:ℂ)^(s-1/2) / (Real.sqrt m:ℂ) * Axis53.W m k s)) := by
  simp_rw [phase_eq, intervalIntegral.integral_const_mul]
  exact (line_hasSum_W hm hk hs d).mul_left _

#print axioms hasSum_tiles
#print axioms line_tsum
#print axioms line_hasSum_W
#print axioms phase_hasSum_W
end GoldbachBelowTwo.Hydra051.Tile60
