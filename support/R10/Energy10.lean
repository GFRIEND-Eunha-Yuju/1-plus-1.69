import Resolvent10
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
variable {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (J : U →L[ℂ] V)

def green : V →L[ℂ] V := J.comp (adjoint J)
theorem compact (h : IsCompactOperator J) : IsCompactOperator (green J) :=
  h.comp_clm (adjoint J)

theorem symm : (green J).IsSymmetric := by
  intro x y
  change inner ℂ (J (adjoint J x)) y = inner ℂ x (J (adjoint J y))
  rw [← adjoint_inner_right, ← adjoint_inner_left J (adjoint J y)]

theorem green_inner (x : V) :
    inner ℂ x (green J x) = ((‖adjoint J x‖^2 : ℝ) : ℂ) := by
  change inner ℂ x (J (adjoint J x)) = _
  rw [← adjoint_inner_left, inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow]

theorem ker {x : V} (hx : green J x = 0) : adjoint J x = 0 := by
  have a := green_inner J x
  rw [hx,inner_zero_right] at a
  simpa using a.symm

theorem range_le :
    (LinearMap.range J.toLinearMap).topologicalClosure ≤ (LinearMap.ker (green J).toLinearMap)ᗮ := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
  rintro _ ⟨y,rfl⟩
  rw [Submodule.mem_orthogonal]
  intro v hv
  change inner ℂ v (J y) = 0
  rw [← adjoint_inner_left,ker J hv,inner_zero_left]

theorem positive (strict : ∀ y : U, y ≠ 0 → ‖J y‖ < ‖y‖) :
    Resolution.PositiveSpectrum (green J) := by
  intro μ nz x ne hx
  have y : adjoint J x ≠ 0 := by
    intro yy
    have h : green J x = 0 := by simp [green,yy]
    exact (smul_ne_zero nz ne) (hx.symm.trans h)
  have n := norm_pos_iff.mpr ne
  have m := norm_pos_iff.mpr y
  have z := green_inner J x
  rw [hx,inner_smul_right,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal] at z
  let t := ‖adjoint J x‖^2 / ‖x‖^2
  have ht : 0 < t := by unfold t; positivity
  have jt : μ = (t:ℂ) := by
    unfold t
    push_cast
    rw [eq_div_iff (by exact_mod_cast (show ‖x‖^2 ≠ 0 by positivity))]
    simpa only [Complex.ofReal_pow] using z
  have h := strict _ y
  change ‖green J x‖ < _ at h
  rw [hx,norm_smul,jt,Complex.norm_real,Real.norm_of_nonneg ht.le] at h
  have h1 : t < 1 := by
    unfold t at *
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at h
    rw [div_lt_one (by positivity),sq_lt_sq₀ m.le n.le]
    by_contra! hn
    have h' := mul_le_mul_of_nonneg_right hn (show 0 ≤ ‖adjoint J x‖ * ‖x‖ by positivity)
    nlinarith
  refine ⟨t⁻¹-1,sub_pos.mpr (one_lt_inv₀ ht |>.mpr h1),?_⟩
  simp [resolventValue,jt]
#print axioms positive
#print axioms range_le
end Energy
end R10
end GoldbachBelowTwo.Hydra051.Independent
