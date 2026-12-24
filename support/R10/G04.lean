import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G04

variable {q : ℕ}

/-- Mathlib conjugates the first argument. The R9 integral therefore uses reversed indices. -/
theorem inner_toLp {f g : ℍ → ℂ} (hf : MemLp f 2 (areaAt q)) (hg : MemLp g 2 (areaAt q)) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ z, g z * conj (f z) ∂areaAt q := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply]

variable (ι : Type) [DecidableEq ι] (F : ι → ℍ → ℂ)

/-- Literal Gram formula of R9.Spatial.CuspBasis, for any index type. -/
theorem gram (hF : ∀ i, MemLp (F i) 2 (areaAt q))
    (o : Orthonormal ℂ (fun i ↦ (hF i).toLp (F i))) :
    ∀ i j, (∫ z, F i z * conj (F j z) ∂areaAt q) = if i = j then 1 else 0 := by
  intro i j
  rw [← inner_toLp (hF j) (hF i), orthonormal_iff_ite.mp o j i]
  exact if_congr eq_comm rfl rfl

/-- The same Gram formula suffices for orthonormality of the L² classes. -/
theorem orthonormal_of_gram (hF : ∀ i, MemLp (F i) 2 (areaAt q))
    (h : ∀ i j, (∫ z, F i z * conj (F j z) ∂areaAt q) = if i = j then 1 else 0) :
    Orthonormal ℂ (fun i ↦ (hF i).toLp (F i)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [inner_toLp (hF i) (hF j), h j i]
  exact if_congr eq_comm rfl rfl

/-- A nonzero diagonal rules out the default value of an undefined Bochner integral. -/
theorem memLp_of_diag {f : ℍ → ℂ} (hm : AEStronglyMeasurable f (areaAt q))
    (hd : (∫ z, f z * conj (f z) ∂areaAt q) ≠ 0) : MemLp f 2 (areaAt q) := by
  have hi : Integrable (fun z ↦ f z * conj (f z)) (areaAt q) := by
    by_contra hn
    exact hd (integral_undef hn)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [norm_mul, Complex.norm_conj, pow_two] using hi.norm

/-- Only the diagonal and continuity are needed for square integrability. -/
theorem memLp_of_gram (hc : ∀ i, Continuous (F i))
    (h : ∀ i j, (∫ z, F i z * conj (F j z) ∂areaAt q) = if i = j then 1 else 0) :
    ∀ i, MemLp (F i) 2 (areaAt q) := by
  intro i
  apply memLp_of_diag (hc i).aestronglyMeasurable
  simp [h i i]

/-- For continuous representatives, the Gram identity supplies both L² membership and
orthonormality. -/
theorem gram_iff_exists_orthonormal (hc : ∀ i, Continuous (F i)) :
    (∀ i j, (∫ z, F i z * conj (F j z) ∂areaAt q) = if i = j then 1 else 0) ↔
      ∃ hF : ∀ i, MemLp (F i) 2 (areaAt q), Orthonormal ℂ (fun i ↦ (hF i).toLp (F i)) := by
  constructor
  · intro h
    exact ⟨memLp_of_gram ι F hc h, orthonormal_of_gram ι F _ h⟩
  · rintro ⟨hF, o⟩
    exact gram ι F hF o

/-- The smoothness field of an actual R9 basis provides the needed continuity. -/
theorem basis_memLp (D : R9.Spatial.CuspBasis q) :
    ∀ i, MemLp (D.form i) 2 (areaAt q) :=
  memLp_of_gram ℕ D.form (fun i ↦ R6.C14.continuous_of_smooth (D.eig i).eig.sm) D.gram

/-- Recover orthonormality directly from the R9 basis with no extra hypotheses. -/
theorem basis_orthonormal (D : R9.Spatial.CuspBasis q) :
    Orthonormal ℂ (fun i ↦ (basis_memLp D i).toLp (D.form i)) :=
  orthonormal_of_gram ℕ D.form (basis_memLp D) D.gram

#print axioms inner_toLp
#print axioms gram
#print axioms orthonormal_of_gram
#print axioms memLp_of_diag
#print axioms memLp_of_gram
#print axioms gram_iff_exists_orthonormal
#print axioms basis_memLp
#print axioms basis_orthonormal
end G04
end R10
end GoldbachBelowTwo.Hydra051.Independent
