import EndJournal38

/-! BM15 diagonal bounds do not prescribe representatives at the spectral centre.
The raw coefficients and the projected columns need only agree off null sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral
open Review200.PrintedRaw (BMDiagonal LeastSq bm_norm least_iff Column)
open Scalar208 (root)
open GoldbachBelowTwo.Audit209.Budget (InfinityBound infinity_of_bm)

namespace GoldbachBelowTwo.Hydra051.Bridge39

variable {ι : Type} [Fintype ι] {C e : ℝ} {q n d : ℕ} {u v : ι → ℝ → ℂ}

/-- Each source can have its own null set. Keep the same least-square witness. -/
theorem bm_congr_ae (h : ∀ i, u i =ᵐ[volume] v i) :
    BMDiagonal C e q n u ↔ BMDiagonal C e q n v := by
  have hs : ∀ᵐ t : ℝ, ∀ i, u i t = v i t := ae_all_iff.mpr fun i ↦ h i
  unfold BMDiagonal
  refine exists_congr fun _ ↦ and_congr Iff.rfl ?_
  apply eventually_congr
  filter_upwards [hs] with t ht
  simp only [ht]

/-- No condition at zero, on either side. Both signs of nonzero t are retained. -/
theorem bm_congr_nonzero (h : ∀ t : ℝ, t ≠ 0 → ∀ i, u i t = v i t) :
    BMDiagonal C e q n u ↔ BMDiagonal C e q n v := by
  apply bm_congr_ae
  intro i
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht using h t ht i

/-- In particular the new central value may depend arbitrarily on the source. -/
theorem bm_reset_zero (a : ι → ℂ) :
    BMDiagonal C e q n (fun i t ↦ if t = 0 then a i else u i t) ↔ BMDiagonal C e q n u := by
  apply bm_congr_nonzero
  intro t ht i
  exact ite_eq_right ht

/-- Printed complex bound, with the left factor conjugated. No sign, positivity
or measurability assumption on the coefficient array is needed. -/
theorem bm_of_ae_nonzero (hd : LeastSq q d)
    (h : ∀ᵐ t : ℝ, t ≠ 0 →
      ‖∑ i, ((Real.sqrt ((n : ℝ) * n) / Real.cosh (Real.pi * t) : ℝ) : ℂ) *
        conj (u i t) * u i t‖ ≤
      C * (Real.sqrt (Nat.gcd n d) * Real.sqrt (Nat.gcd n d) / d) *
        ((q : ℝ) * n * n * (1 + |t|)) ^ e) : BMDiagonal C e q n u := by
  refine ⟨d, hd, ?_⟩
  filter_upwards [h, Measure.ae_ne (volume : Measure ℝ) 0] with t hb ht using hb ht

/-- The real square bound of AdmissionBMScalar38 (2), with no central value.
This is an equivalence at the same C and e, not an estimate with a new loss. -/
theorem bm_iff_ae_nonzero_pos (hq : 0 < q) :
    BMDiagonal C e q n u ↔ ∀ᵐ t : ℝ, t ≠ 0 →
      (∑ i, (n : ℝ) / Real.cosh (Real.pi * t) * ‖u i t‖ ^ 2) ≤
        C * ((q : ℝ) * (n : ℝ) ^ 2 * (1 + |t|)) ^ e * Nat.gcd n (root q) / root q := by
  constructor
  · intro h
    filter_upwards [h.positive hq] with t ht using fun _ ↦ ht
  · intro h
    apply bm_of_ae_nonzero ((least_iff hq).mpr rfl)
    filter_upwards [h] with t ht
    intro h0
    rw [bm_norm, Real.mul_self_sqrt (by positivity), mul_assoc (q : ℝ) (n : ℝ) (n : ℝ), ← sq]
    exact (ht h0).trans_eq (by ring)

/-- Use the Fourier witness for u and the estimate for v, without identifying their
central values or requiring a common exceptional set for all frequencies. -/
theorem infinity_of_ae_nonzero {J : ι ≃ Review205.Seeds q} (hq : 0 < q) (hn : 0 < n)
    (hc : Column J 1 n u) (heq : ∀ i, ∀ᵐ t : ℝ, t ≠ 0 → u i t = v i t)
    (hb : ∀ᵐ t : ℝ, t ≠ 0 →
      (∑ i, (n : ℝ) / Real.cosh (Real.pi * t) * ‖v i t‖ ^ 2) ≤
        C * ((q : ℝ) * (n : ℝ) ^ 2 * (1 + |t|)) ^ e * Nat.gcd n (root q) / root q) :
    InfinityBound C e q n := by
  have huv : ∀ i, u i =ᵐ[volume] v i := by
    intro i
    filter_upwards [heq i, Measure.ae_ne (volume : Measure ℝ) 0] with t he ht using he ht
  refine infinity_of_bm hq hn ⟨ι, inferInstance, J, u, hc, ?_⟩
  exact (bm_congr_ae huv).mpr ((bm_iff_ae_nonzero_pos hq).mpr hb)

#print axioms bm_congr_ae
#print axioms bm_congr_nonzero
#print axioms bm_reset_zero
#print axioms bm_of_ae_nonzero
#print axioms bm_iff_ae_nonzero_pos
#print axioms infinity_of_ae_nonzero
end GoldbachBelowTwo.Hydra051.Bridge39
