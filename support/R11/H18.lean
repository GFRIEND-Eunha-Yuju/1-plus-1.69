import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace H18

open scoped InnerProductSpace
open ContinuousLinearMap (adjoint adjoint_inner_right)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*}

/-- Row i is the coordinate functional, column j is the input basis vector. -/
def coeffMatrix (h : ι → V) (T : V →L[ℂ] V) : Matrix ι ι ℂ :=
  fun i j => inner ℂ (h i) (T (h j))

/-- This identity already holds for compressions to arbitrary families. -/
theorem entry_adjoint [CompleteSpace V] (h : ι → V) (T : V →L[ℂ] V) (i j : ι) :
    inner ℂ (h i) (adjoint T (h j)) = conj (inner ℂ (h j) (T (h i))) := by
  rw [adjoint_inner_right, inner_conj_symm]

theorem matrix_adjoint [CompleteSpace V] (h : ι → V) (T : V →L[ℂ] V) :
    coeffMatrix h (adjoint T) = (coeffMatrix h T).conjTranspose := by
  ext i j
  exact entry_adjoint h T i j

/-- Arbitrary (also infinite) orthonormal Hilbert expansion, in the norm topology. -/
theorem hilbert_action (h : HilbertBasis ι ℂ V) (T : V →L[ℂ] V) (x : V) :
    HasSum (fun j => inner ℂ (h j) x • T (h j)) (T x) := by
  simpa only [map_smul, HilbertBasis.repr_apply_apply] using (h.hasSum_repr x).mapL T

/-- The corresponding row series converges to the specified coefficient. -/
theorem hilbert_row (h : HilbertBasis ι ℂ V) (T : V →L[ℂ] V) (x : V) (i : ι) :
    HasSum (fun j => coeffMatrix h T i j * inner ℂ (h j) x)
      (inner ℂ (h i) (T x)) := by
  simpa only [innerSL_apply_apply, inner_smul_right, coeffMatrix, mul_comm] using
    (hilbert_action h T x).mapL (innerSL ℂ (h i))

section Block
variable {E : Submodule ℂ V} [Fintype ι] (b : OrthonormalBasis ι ℂ E)

/-- The inclusion of the basis into the ambient Hilbert space. -/
def vec (i : ι) : V := b i

theorem expansion {x : V} (hx : x ∈ E) :
    x = ∑ i, inner ℂ (vec b i) x • vec b i := by
  have h := congrArg E.subtype (b.sum_repr' (⟨x,hx⟩ : E))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.symm

variable (T : V →L[ℂ] V) (hT : ∀ x ∈ E, T x ∈ E)

include hT in
theorem column (j : ι) :
    T (vec b j) = ∑ i, coeffMatrix (vec b) T i j • vec b i :=
  expansion b (hT _ (b j).property)

include hT in
theorem block_action (c : ι → ℂ) :
    T (∑ j, c j • vec b j) =
      ∑ i, ((coeffMatrix (vec b) T).mulVec c i) • vec b i := by
  simp only [map_sum, map_smul, column b T hT, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, mul_comm]

include hT in
theorem block_duality [CompleteSpace V] (hA : ∀ x ∈ E, adjoint T x ∈ E) :
    coeffMatrix (vec b) (adjoint T) = (coeffMatrix (vec b) T).conjTranspose ∧
    (∀ c : ι → ℂ, T (∑ j, c j • vec b j) =
      ∑ i, ((coeffMatrix (vec b) T).mulVec c i) • vec b i) ∧
    (∀ c : ι → ℂ, adjoint T (∑ j, c j • vec b j) =
      ∑ i, ((coeffMatrix (vec b) T).conjTranspose.mulVec c i) • vec b i) := by
  refine ⟨matrix_adjoint _ _, block_action b T hT, ?_⟩
  rw [← matrix_adjoint]
  exact block_action b (adjoint T) hA

include hT in
/-- Move the operator across the mixed trace of any two coefficient functionals.
Only linearity of the functionals is needed on a finite block. -/
theorem mixed_trace [CompleteSpace V] (hA : ∀ x ∈ E, adjoint T x ∈ E)
    (L R : V →ₗ[ℂ] ℂ) :
    ∑ j, L (T (vec b j)) * conj (R (vec b j)) =
      ∑ i, L (vec b i) * conj (R (adjoint T (vec b i))) := by
  simp only [column b T hT, column b (adjoint T) hA, map_sum, map_smul,
    smul_eq_mul, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [coeffMatrix, entry_adjoint, starRingEnd_self_apply]
  ring

/-- In particular the coefficient functionals only have to exist on E.
The order of factors here is the order in the R10 spectral terms. -/
theorem mixed_trace_on [CompleteSpace V] (hT' : ∀ x ∈ E, T x ∈ E)
    (hA : ∀ x ∈ E, adjoint T x ∈ E) (L R : E →ₗ[ℂ] ℂ) :
    ∑ j, conj (R (b j)) * L ⟨T (vec b j), hT' _ (b j).property⟩ =
      ∑ i, conj (R ⟨adjoint T (vec b i), hA _ (b i).property⟩) * L (b i) := by
  obtain ⟨l, rfl⟩ := L.exists_extend
  obtain ⟨r, rfl⟩ := R.exists_extend
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, mul_comm]
  simpa only [vec, mul_comm] using mixed_trace b T hT' hA l r

end Block

section ResolutionBlock
open R10.Resolution
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable (D T : W →L[ℂ] W)

/-- A commuting endomorphism respects every R10 mode, including the zero blocks. -/
theorem preserves_mode (comm : D.comp T = T.comp D) (a : ℝ) :
    ∀ x ∈ mode D a, T x ∈ mode D a := by
  intro x hx
  by_cases pos : 0 < a
  · rw [R10.Resolution.mode, ite_eq_left pos, Module.End.mem_eigenspace_iff] at hx ⊢
    change D x = _ at hx
    change D (T x) = _
    have heq : D (T x) = T (D x) := DFunLike.congr_fun comm x
    rw [heq, hx, map_smul]
  · rw [R10.Resolution.mode, ite_eq_right pos, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

variable [CompleteSpace W]

theorem preserves_adjoint_mode (symm : D.IsSymmetric) (comm : D.comp T = T.comp D)
    (a : ℝ) : ∀ x ∈ mode D a, adjoint T x ∈ mode D a := by
  apply preserves_mode
  have eq := congrArg (fun A : W →L[ℂ] W => adjoint A) comm.symm
  simpa only [ContinuousLinearMap.adjoint_comp, symm.clm_adjoint_eq] using eq

/-- No invariance assumptions are needed beyond commutation with the symmetric
resolvent. The weight is constant within a mode. -/
theorem mode_mixed_trace (symm : D.IsSymmetric) (comm : D.comp T = T.comp D)
    (a : ℝ) [Fintype ι] (b : OrthonormalBasis ι ℂ (mode D a))
    (L R : W →ₗ[ℂ] ℂ) (w : ℂ) :
    ∑ j, conj (R (vec b j)) * L (T (vec b j)) * w =
      ∑ i, conj (R (adjoint T (vec b i))) * L (vec b i) * w := by
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact congrArg (fun z : ℂ => z * w) (by
    simpa only [mul_comm] using mixed_trace b T (preserves_mode D T comm a)
      (preserves_adjoint_mode D T symm comm a) L R)

/-- Direct specialization to the R10 canonical vectors, using compactness to
obtain finite multiplicity. No spectral counting or positivity is required. -/
theorem elem_action (compact : IsCompactOperator D) (comm : D.comp T = T.comp D)
    (a : ℝ) :
    letI := multiplicity D compact
    let u : Fin (Module.finrank ℂ (mode D a)) → W := fun i => elem (mode D) ⟨a,i⟩
    ∀ c : Fin (Module.finrank ℂ (mode D a)) → ℂ,
      T (∑ j, c j • u j) = ∑ i, (coeffMatrix u T).mulVec c i • u i := by
  let : ∀ a, FiniteDimensional ℂ (mode D a) := multiplicity D compact
  exact block_action (stdOrthonormalBasis ℂ (mode D a)) T (preserves_mode D T comm a)

/-- Transfer the exact weighted trace to the sigma-indexing of R10. Regrouping
is justified separately on the two sides, without a conditional rearrangement. -/
theorem elem_mixed_trace (compact : IsCompactOperator D) (symm : D.IsSymmetric)
    (comm : D.comp T = T.comp D) (L R : ℝ → W →ₗ[ℂ] ℂ) (w : ℝ → ℂ) :
    letI := multiplicity D compact
    let u := elem (mode D)
    let F := fun j : Idx (mode D) => conj (R j.1 (u j)) * L j.1 (T (u j)) * w j.1
    let G := fun i : Idx (mode D) => conj (R i.1 (adjoint T (u i))) * L i.1 (u i) * w i.1
    Summable F → Summable G → (∑' j, F j) = ∑' i, G i := by
  let : ∀ a, FiniteDimensional ℂ (mode D a) := multiplicity D compact
  intro u F G hF hG
  rw [hF.tsum_sigma, hG.tsum_sigma]
  apply tsum_congr
  intro a
  rw [tsum_fintype, tsum_fintype]
  exact mode_mixed_trace D T symm comm a (stdOrthonormalBasis ℂ (mode D a)) (L a) (R a) (w a)

end ResolutionBlock

/-- With a full Hilbert basis and vector functionals the two infinite sums
converge in norm to the same matrix element, with no summability hypothesis. -/
theorem hilbert_mixed [CompleteSpace V] (h : HilbertBasis ι ℂ V)
    (T : V →L[ℂ] V) (x y : V) :
    HasSum (fun j => conj (inner ℂ x (h j)) * inner ℂ y (T (h j))) (inner ℂ y (T x)) ∧
    HasSum (fun i => conj (inner ℂ x (adjoint T (h i))) * inner ℂ y (h i)) (inner ℂ y (T x)) := by
  constructor
  · simpa only [inner_conj_symm, innerSL_apply_apply, inner_smul_right] using
      (hilbert_action h T x).mapL (innerSL ℂ y)
  · simpa only [adjoint_inner_right, inner_conj_symm, innerSL_apply_apply, inner_smul_right,
      HilbertBasis.repr_apply_apply] using (h.hasSum_repr (T x)).mapL (innerSL ℂ y)

end H18
end R11
end GoldbachBelowTwo.Hydra051.Independent
