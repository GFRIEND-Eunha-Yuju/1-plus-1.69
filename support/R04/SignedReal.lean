import RealEstimates
import RealReconstruct
import NegHeight61
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.Independent
open Projective59 FoldPairs FoldPairs.ReadLine
variable {q : ℕ} [NeZero q] {k : ℝ}
open NegHeight61 (mirror seed_mirror)
namespace RealProjection

theorem periodic (i : IndexB q) (hk : 0 < k) (t : ℝ) :
    Function.Periodic (fun x => Regular60.E i (upperLine k hk x) (spectral t)) 1 := by
  have h := Review205.along_period (isScalingMatrix_one q) critical (seed i) t (upperLine k hk 0)
  simpa only [Function.Periodic, Review205.along, line_shift, zero_add, one_smul, Regular60.wave] using h

theorem reflected (i : IndexB q) (hk : 0 < k) (t : ℝ) (d : ℤ) :
    coeff (Regular60.E i) (-d) hk (spectral t) =
      coeff (Regular60.E (mirror q i)) d hk (spectral t) := by
  have flip (x : ℝ) :
      Regular60.E (mirror q i) (upperLine k hk (-x)) (spectral t) =
      Regular60.E i (upperLine k hk x) (spectral t) := by
    simp only [← Regular60.wave, seed_mirror, ← wave_refl, line_neg, neg_neg]
  have h := reverse_moment (periodic (mirror q i) hk t) d 0
  have he : eAdd 0 = 1 := by simp [eAdd]
  simp only [mul_zero, zero_sub, flip, he, one_mul] at h
  simpa only [coeff, intervalIntegral.integral_of_le zero_le_one, Review208.moment] using h

theorem signed (i : IndexB q) (hk : 0 < k) (t : ℝ) (d : ℤ) (hd : d ≠ 0) :
    coeff (Regular60.E i) d hk (spectral t) = infinityW q t i d * Wzero t k d.natAbs := by
  unfold infinityW
  rcases Int.natAbs_eq d with h | h
  · have hv := positive i (Int.natAbs_pos.mpr hd) hk t
    rw [← h] at hv
    exact hv
  · have hv := positive (mirror q i) (Int.natAbs_pos.mpr hd) hk t
    rw [← reflected i hk t, ← NegHeight61.measured_mirror, ← h] at hv
    exact hv

theorem infinity_expansion (i : IndexB q) (t : ℝ)
    (ht : RealConstant.det (spectral t) ≠ 0) (h0 : OrdinaryConstant i)
    (hs : ∀ (k : ℝ) (hk : 0 < k), Summable (fun d => coeff (Regular60.E i) d hk (spectral t))) :
    Fourier t (fun z => Regular60.E i z (spectral t)) (infinityW q t i) := by
  obtain ⟨p,r,hr⟩ := real_constant i h0 t ht
  exact fourier_of_upperLine_integrals (fun _ hk => real_line_continuous i hk (spectral t))
    (fun _ hk => periodic i hk t) hs (fun _ hk => signed i hk t) hr

#print axioms signed
#print axioms infinity_expansion
end RealProjection
end GoldbachBelowTwo.Hydra051.Independent
