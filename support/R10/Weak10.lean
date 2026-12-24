import Energy10
import Operator10
import G10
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

namespace Energy
open Resolution ContinuousLinearMap
open scoped InnerProductSpace
variable {q : ℕ} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
variable (J : U →L[ℂ] L q)

/-- Weak cusp eigenfunctions have classical representatives. -/
def WeakRegular : Prop := ∀ a : ℝ, 0 < a → ∀ y : U, J y ≠ 0 →
  (∀ z : U, inner ℂ z y = (1 + (a:ℂ)) * inner ℂ (J z) (J y)) →
  ∃ (f : ℍ → ℂ) (hf : MemLp f 2 (areaAt q)), hf.toLp f = J y ∧ G10.ChartEigen q a f

/-- Approximation in area norm by the energy domain. -/
def DenseCusp : Prop :=
  ∀ f : ℍ → ℂ, ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} →
    Invar q f → (∃ B : ℝ, ∀ z, ‖f z‖ ≤ B) → ∀ hf : MemLp f 2 (areaAt q),
    (∀ σ, IsScalingMatrix q σ → ∀ y : ℝ, ∀ hy : 0 < y,
      (∫ x in (0:ℝ)..1, f (σ • hpt x y hy)) = 0) →
    hf.toLp f ∈ (LinearMap.range J.toLinearMap).topologicalClosure

theorem regular (hq : 0 < q) (reg : WeakRegular J) : Regular (green J) := by
  intro a ha x hx nx
  rw [Resolution.mode,ite_eq_left ha,Module.End.mem_eigenspace_iff] at hx
  change J (adjoint J x) = resolventValue a • x at hx
  let y := (1 + (a:ℂ)) • adjoint J x
  have nz : 1 + (a:ℂ) ≠ 0 := by exact_mod_cast (show (1:ℝ) + a ≠ 0 by positivity)
  have jy : J y = x := by
    unfold y
    rw [map_smul,hx,
      resolventValue,smul_inv_smul₀ nz]
  have eq (z : U) : inner ℂ z y = (1 + (a:ℂ)) * inner ℂ (J z) (J y) := by
    rw [jy]
    unfold y
    rw [inner_smul_right,adjoint_inner_right]
  obtain ⟨f,hf,e,r⟩ := reg a ha y (jy.symm ▸ nx) eq
  exact ⟨f,hf,e.trans jy,r.toEigen hq⟩

theorem of_embedding (hq : 0 < q) (h : IsCompactOperator J)
    (s : ∀ y : U, y ≠ 0 → ‖J y‖ < ‖y‖) (r : WeakRegular J) (d : DenseCusp J)
    (w : Counting (green J)) : Nonempty (Operator q) :=
  ⟨⟨green J, compact J h, symm J, positive J s, regular J hq r,
    fun f sm inv b hf z => range_le J (d f sm inv b hf z),w⟩⟩

def Domains : Prop := ∀ q : ℕ, 0 < q →
  ∃ (U : Type) (_a : NormedAddCommGroup U) (_b : InnerProductSpace ℂ U) (_c : CompleteSpace U)
    (J : U →L[ℂ] L q),
    IsCompactOperator J ∧ (∀ y : U, y ≠ 0 → ‖J y‖ < ‖y‖) ∧
    WeakRegular J ∧ DenseCusp J ∧ Counting (green J)

theorem operators (d : Domains) : ExistsOperators := by
  intro q hq
  obtain ⟨U,a,b,c,J,h,s,r,t,w⟩ := d q hq
  exact of_embedding J hq h s r t w

theorem bases (d : Domains) : Nonempty Original.Bases :=
  Resolution.bases (operators d)
#print axioms bases
#print axioms of_embedding
end Energy
end R10
end GoldbachBelowTwo.Hydra051.Independent
