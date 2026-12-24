import Mathlib.Analysis.InnerProductSpace.Spectrum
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

namespace Resolution
open Module
open scoped InnerProductSpace
open Module.End
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (T : V →L[ℂ] V)

def resolventValue (a : ℝ) : ℂ := (1 + (a:ℂ))⁻¹

def mode (a : ℝ) : Submodule ℂ V :=
  if 0 < a then eigenspace T.toLinearMap (resolventValue a) else ⊥

def PositiveSpectrum : Prop :=
  ∀ μ : ℂ, μ ≠ 0 → ∀ x : V, x ≠ 0 → T x = μ • x →
    ∃ a : ℝ, 0 < a ∧ μ = resolventValue a

theorem multiplicity (h : IsCompactOperator T) (a : ℝ) :
    FiniteDimensional ℂ (mode T a) := by
  by_cases ha : 0 < a
  · rw [mode,ite_eq_left ha]
    apply ContinuousLinearMap.finite_dimensional_eigenspace h
    unfold resolventValue
    apply inv_ne_zero
    exact_mod_cast (show (1:ℝ) + a ≠ 0 by positivity)
  · rw [mode,ite_eq_right ha]
    infer_instance

omit [CompleteSpace V] in
theorem pos_of_mem {a : ℝ} {x : V} (hx : x ∈ mode T a) (ne : x ≠ 0) : 0 < a := by
  by_contra hn
  rw [mode,ite_eq_right hn,Submodule.mem_bot] at hx
  exact ne hx

omit [CompleteSpace V] in
theorem ortho_modes (h : T.IsSymmetric) :
    ∀ a b, a ≠ b → ∀ x ∈ mode T a, ∀ y ∈ mode T b, inner ℂ x y = 0 := by
  intro a b ab x hx y hy
  by_cases ex : x = 0
  · simp [ex]
  by_cases ey : y = 0
  · simp [ey]
  have hv : resolventValue a ≠ resolventValue b := by simpa [resolventValue] using ab
  rw [mode,ite_eq_left (pos_of_mem T hx ex)] at hx
  rw [mode,ite_eq_left (pos_of_mem T hy ey)] at hy
  exact h.orthogonalFamily_eigenspaces hv ⟨x,hx⟩ ⟨y,hy⟩

theorem complete_on_cusp (h : IsCompactOperator T) (s : T.IsSymmetric) (p : PositiveSpectrum T) :
    (LinearMap.ker T.toLinearMap)ᗮ ≤ (⨆ a, mode T a).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply Submodule.orthogonal_le
  intro x hx
  change T x = 0
  rw [← Submodule.mem_bot (R:=ℂ), ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot h s]
  rw [Submodule.mem_orthogonal]
  have incl : (⨆ μ, eigenspace T.toLinearMap μ) ≤ (ℂ ∙ T x)ᗮ := by
    apply iSup_le
    intro μ y hy
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ← show inner ℂ (T y) x = inner ℂ y (T x) from s y x]
    rw [mem_eigenspace_iff] at hy
    change T y = μ • y at hy
    rw [hy,inner_smul_left]
    by_cases hm : μ = 0
    · simp [hm]
    by_cases ey : y = 0
    · simp [ey]
    obtain ⟨a,ha,rfl⟩ := p μ hm y ey hy
    have m : y ∈ mode T a := by rw [mode,ite_eq_left ha,mem_eigenspace_iff]; exact hy
    rw [(Submodule.mem_orthogonal _ x).mp hx y ((le_iSup (mode T) a) m),mul_zero]
  intro y hy
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (incl hy)
#print axioms complete_on_cusp
#print axioms multiplicity
#print axioms ortho_modes
end Resolution
end R10
end GoldbachBelowTwo.Hydra051.Independent
