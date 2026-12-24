import Forum11
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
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

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace I23

open UpperHalfPlane (petersson)

variable {q : ℕ} {H : HolData} {g : ℍ → ℂ}

/-- In mathlib the first slot is conjugate-linear, so it receives the basis vector. -/
theorem gram (a : B2.AreaHol q H) (w : Weights false) (i j : Fin (H.dim w.val)) :
    (∫ z, petersson w.val (H.form w.val i) (H.form w.val j) z ∂areaAt q) =
      if i = j then 1 else 0 := by
  simpa only [petersson, zpow_natCast, mul_comm, eq_comm] using (a w).2.2 j i

/-- The nonzero diagonal forces integrability. The two diagonals dominate a mixed term. -/
theorem gram_integrable (a : B2.AreaHol q H) (w : Weights false)
    (i j : Fin (H.dim w.val)) :
    Integrable (petersson w.val (H.form w.val i) (H.form w.val j)) (areaAt q) := by
  have diag (r : Fin (H.dim w.val)) :
      Integrable (petersson w.val (H.form w.val r) (H.form w.val r)) (areaAt q) := by
    by_contra h
    have e := gram a w r r
    simp only [integral_undef h, ite_true] at e
    exact zero_ne_one e
  have cont (r : Fin (H.dim w.val)) : Continuous (H.form w.val r) := by
    obtain ⟨F, hF⟩ := (a w).1 r
    rw [← hF]
    exact ModularFormClass.continuous F
  refine ((diag i).norm.add (diag j).norm).mono'
    (UpperHalfPlane.petersson_continuous _ (cont i) (cont j)).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [Pi.add_apply, petersson, norm_mul, RCLike.norm_conj]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith [sq_nonneg (‖H.form w.val i z‖ - ‖H.form w.val j z‖),
    sq_nonneg ‖H.form w.val i z‖, sq_nonneg ‖H.form w.val j z‖]

private theorem sum_integrand (w : Weights false)
    (c : Fin (H.dim w.val) → ℂ) (i : Fin (H.dim w.val)) :
    petersson w.val (H.form w.val i) (∑ j, c j • H.form w.val j) =
      fun z ↦ ∑ j, c j * petersson w.val (H.form w.val i) (H.form w.val j) z := by
  funext z
  simp only [petersson, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Integrability of the coefficient for any cusp form in the given weight. -/
theorem coefficient_integrable (a : B2.AreaHol q H) (w : Weights false)
    (hg : IsHoloCuspForm q w.val g) (i : Fin (H.dim w.val)) :
    Integrable (petersson w.val (H.form w.val i) g) (areaAt q) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ((a w).2.1 g hg)
  rw [← hc, sum_integrand w c i]
  exact integrable_finsetSum _ (fun j _ ↦ (gram_integrable a w i j).const_mul (c j))

/-- Extract a single coefficient of a finite linear combination with the original area. -/
theorem petersson_sum (a : B2.AreaHol q H) (w : Weights false)
    (c : Fin (H.dim w.val) → ℂ) (i : Fin (H.dim w.val)) :
    (∫ z, petersson w.val (H.form w.val i) (∑ j, c j • H.form w.val j) z ∂areaAt q) =
      c i := by
  rw [sum_integrand w c i,
    integral_finsetSum _ (fun j _ ↦ (gram_integrable a w i j).const_mul (c j))]
  simp only [integral_const_mul, gram a w, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]

/-- Finite expansion as an equality of functions, also valid for an empty basis. -/
theorem expansion (a : B2.AreaHol q H) (w : Weights false)
    (hg : IsHoloCuspForm q w.val g) :
    g = ∑ i, (∫ z, petersson w.val (H.form w.val i) g z ∂areaAt q) • H.form w.val i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ((a w).2.1 g hg)
  rw [← hc]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [petersson_sum a w c i]

/-- Natural-weight interface. No nonzero level or positive dimension is required. -/
theorem expansion_nat (a : B2.AreaHol q H) {k : ℕ} (hk : Even k) (h2 : 2 ≤ k)
    (hg : IsHoloCuspForm q k g) :
    g = ∑ i, (∫ z, petersson k (H.form k i) g z ∂areaAt q) • H.form k i :=
  expansion a ⟨k, hk, h2, rfl⟩ hg

/-- Evaluation in the printed slot order of AreaHol. The full factor y^k is inside
the integral and there is no division by the area or additional weight factor. -/
theorem expansion_apply (a : B2.AreaHol q H) {k : ℕ} (hk : Even k) (h2 : 2 ≤ k)
    (hg : IsHoloCuspForm q k g) (τ : ℍ) :
    g τ = ∑ i, (∫ z, g z * conj (H.form k i z) * (z.im : ℂ) ^ k ∂areaAt q) * H.form k i τ := by
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, petersson, zpow_natCast,
    mul_comm] using congrFun (expansion_nat a hk h2 hg) τ

#print axioms gram
#print axioms gram_integrable
#print axioms coefficient_integrable
#print axioms petersson_sum
#print axioms expansion
#print axioms expansion_nat
#print axioms expansion_apply

end I23
end R12
end GoldbachBelowTwo.Hydra051.Independent
