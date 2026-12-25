import Height60
/-! Negative Fourier rows at infinity. Reflect the actual cusp, with the same spectral
parameter and the same sampling height. No parity assumption on an individual row. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.NegHeight61
open Projective59 Axis53
variable {q m k : ℕ} [NeZero q]

/-- One permutation of actual cusp labels, independent of frequency, height and t. -/
def mirror (q : ℕ) [NeZero q] : Equiv.Perm (IndexB q) :=
  ((seedEquiv q).trans (reflPerm q)).trans (seedEquiv q).symm

variable (i : IndexB q)

lemma seed_mirror : seed (mirror q i) = reflPerm q (seed i) :=
  (seedEquiv q).apply_symm_apply (reflPerm q (seed i))

def line (k : ℕ) (t x : ℝ) : ℂ :=
  Regular60.E i ((1:SL2R) • horizontal k x) (spectral t)

lemma line_period (hk : 0 < k) (t : ℝ) : Function.Periodic (line i k t) 1 := by
  have h := Review205.along_period (isScalingMatrix_one q) critical (seed i) t (horizontal k 0)
  simpa only [Function.Periodic, Review205.along, horizontal_shift hk, Regular60.wave, line] using h

lemma line_mirror (hk : 0 < k) (t x : ℝ) : line (mirror q i) k t (-x) = line i k t x := by
  simp only [line, one_smul, ← Regular60.wave, seed_mirror, ← wave_refl,
    ← line_nat hk, line_neg, neg_neg]

/-- Actual projection with signed integer frequency, before radial normalization. -/
def proj (n : ℤ) (k : ℕ) (t : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..1, line i k t x * eAdd (-(n:ℝ) * x)

theorem proj_mirror (m : ℕ) (hk : 0 < k) (t : ℝ) :
    proj i (-(m:ℤ)) k t = proj (mirror q i) m k t := by
  have h := reverse_moment (line_period (mirror q i) hk t) (m:ℤ) 0
  have he : eAdd 0 = 1 := by simp [eAdd]
  simp only [mul_zero, zero_sub, line_mirror i hk t, he, one_mul] at h
  simpa only [proj, intervalIntegral.integral_of_le zero_le_one, Review208.moment] using h

theorem measured_mirror (m : ℕ) (t : ℝ) :
    measuredW (Regular60.E i) 1 (-(m:ℤ)) t =
      measuredW (Regular60.E (mirror q i)) 1 m t := by
  rw [measuredW, measuredW, Int.natAbs_neg]
  exact congrArg (fun a : ℂ ↦ a / Wzero t (testHeight t) (m:ℤ).natAbs)
    (proj_mirror i m (testHeight_pos t) t)

/-- No division at k. Valid also at t = 0 and at radial zeros. -/
theorem at_height (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    (∫ x in (0:ℝ)..1, Regular60.E i ((1:SL2R) • horizontal k x) (spectral t) *
      eAdd ((m:ℝ) * x)) = measuredW (Regular60.E i) 1 (-(m:ℤ)) t * Wzero t k m := by
  rw [measured_mirror, ← Height60.at_height (mirror q i) hm hk t]
  simpa only [proj, line, A, Int.cast_neg, neg_neg, Int.cast_natCast] using proj_mirror i m hk t

/-- Either sign on the original row, in the project's signed indexing convention. -/
theorem signed_at_height (b : Bool) (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    proj i (Review101.idx b m) k t =
      measuredW (Regular60.E i) 1 (Review101.idx b m) t * Wzero t k m := by
  cases b
  · exact Height60.at_height i hm hk t
  · change proj i (-(m:ℤ)) k t = measuredW (Regular60.E i) 1 (-(m:ℤ)) t * _
    rw [proj_mirror i m hk, measured_mirror]
    exact Height60.at_height (mirror q i) hm hk t

/-- `Reads` includes continuity, not just a formal equality of integrals. -/
theorem row (b : Bool) (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    Reads (Review101.idx b m) (line i k t)
      (measuredW (Regular60.E i) 1 (Review101.idx b m) t * Wzero t k m) := by
  constructor
  · exact (((Regular60.numerator i).choose_spec.2.1 k).comp
      (Continuous.prodMk_left (spectral t))).div_const (Packet60.D q (spectral t))
  · simpa only [Review208.moment, proj, intervalIntegral.integral_of_le zero_le_one] using
      signed_at_height i b hm hk t

/-- The actual normalized observation, including its prescribed zero at the center. -/
theorem observe_mirror (m : ℕ) (t : ℝ) :
    observe critical (seed i) 1 (-(m:ℤ)) t = observe critical (seed (mirror q i)) 1 m t := by
  by_cases ht : t = 0
  · simp [observe, ht]
  by_cases hm : (m:ℤ) = 0
  · simp [observe, hm]
  rw [Regular60.read _ _ ht (neg_ne_zero.mpr hm), Regular60.read _ _ ht hm, measured_mirror]
  simp only [fromW, Int.natAbs_neg]

#print axioms at_height
#print axioms row
#print axioms observe_mirror
end GoldbachBelowTwo.Hydra051.NegHeight61
