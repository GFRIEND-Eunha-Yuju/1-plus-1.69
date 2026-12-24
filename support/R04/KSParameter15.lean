import ActualCosets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge

/-- Topacogullari §2.3, p.150. On the exceptional branch the signed parameter is unique.
Writing i t as the image of a nonnegative real avoids imposing any order on ℂ. -/
private theorem exceptional_root15 {a u : ℝ} {t : ℂ} (ha : a < 1/4)
    (hs : t ^ 2 = (a : ℂ) - 1/4) (hi : Complex.I * t = (u : ℂ)) (hu : 0 ≤ u) :
    t = spec a ∧ Real.sqrt (1/4 - a) = u := by
  have hu2 : u ^ 2 = 1/4 - a := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← hi, mul_pow, Complex.I_sq, hs]
    push_cast
    ring
  have hr : Real.sqrt (1/4 - a) = u := by rw [← hu2, Real.sqrt_sq hu]
  refine ⟨?_, hr⟩
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [hi, spec, if_pos ha, Review207.Scalar216.theta, hr, ← mul_assoc, mul_neg,
    Complex.I_mul_I, neg_neg, one_mul]

/-- Topacogullari, Acta Arith. 181 (2017), §2.3, p.150, specialized to trivial
nebentypus. Only the exceptional rows of one selected basis per level are needed.
There is no assumption that the target basis is ordered or diagonalizes Hecke. -/
theorem parameterBound_of_topa15
    (ks : ∀ q : ℕ, 1 ≤ q → ∃ (C : Book) (t : ℕ → ℂ), C.BasisAt q ∧
      ∀ j : ℕ, 0 < C.ev j → C.ev j < 1/4 →
        t j ^ 2 = (C.ev j : ℂ) - 1/4 ∧
        ∃ u : ℝ, Complex.I * t j = (u : ℂ) ∧ 0 ≤ u ∧ u ≤ 7/64) :
    ParameterBound := by
  intro q hq B hb i hi
  obtain ⟨C, t, hc, rows⟩ := ks q hq
  obtain ⟨j, hj⟩ :=
    in_book hc (hb.cusp i) (hb.nz i) (hb.pos i) (spec_sq (B.ev i)).symm
  have hlt : C.ev j < 1/4 := hj.symm ▸ hi
  obtain ⟨hs, u, hu, hpos, hbound⟩ := rows j (hc.pos j) hlt
  rw [← hj, (exceptional_root15 hlt hs hu hpos).2]
  exact hbound

#print axioms exceptional_root15
#print axioms parameterBound_of_topa15
end GoldbachBelowTwo.Hydra051.Independent
