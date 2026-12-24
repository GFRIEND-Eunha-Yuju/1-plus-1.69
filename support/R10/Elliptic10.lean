import Weak10
import G11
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

/-- Weak eigenfunction regularity for all real spectral parameters. -/
def Elliptic : Prop := ∀ a : ℝ, ∀ y : U, J y ≠ 0 →
  (∀ z : U, inner ℂ z y = (1 + (a:ℂ)) * inner ℂ (J z) (J y)) →
  ∃ (f : ℍ → ℂ) (hf : MemLp f 2 (areaAt q)), hf.toLp f = J y ∧ G10.ChartEigen q a f

theorem strict_spectrum (hq : 0 < q) (reg : Elliptic J) : PositiveSpectrum (green J) := by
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
  have eq : J (adjoint J x) = (t:ℂ) • x := hx.trans (by rw [jt])
  have ny : J (adjoint J x) ≠ 0 := by rw [eq]; exact smul_ne_zero (by exact_mod_cast ht.ne') ne
  have vari (w : U) : inner ℂ w (adjoint J x) =
      (1 + ((t⁻¹ - 1:ℝ):ℂ)) * inner ℂ (J w) (J (adjoint J x)) := by
    rw [adjoint_inner_right,eq,inner_smul_right]
    push_cast
    have tn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    ring
  obtain ⟨f,hf,e,d⟩ := reg _ _ ny vari
  have nf : f ≠ 0 := by
    intro f0
    apply ny
    rw [← e]
    apply Lp.ext
    filter_upwards with z
    simp [f0]
  exact ⟨t⁻¹ - 1,G11.pos hq (d.toEigen hq) nf,by simp [resolventValue,jt]⟩

def Embeddings : Prop := ∀ q : ℕ, 0 < q →
  ∃ (U : Type) (_a : NormedAddCommGroup U) (_b : InnerProductSpace ℂ U) (_c : CompleteSpace U)
    (J : U →L[ℂ] L q),
    IsCompactOperator J ∧ Elliptic J ∧ DenseCusp J ∧ Counting (green J)

theorem to_operators (d : Embeddings) : ExistsOperators := by
  intro q hq
  obtain ⟨U,a,b,c,J,h,r,t,w⟩ := d q hq
  exact ⟨⟨green J, compact J h, symm J, strict_spectrum J hq r,
    regular J hq (fun a _ => r a),
    fun f sm inv b hf z => range_le J (t f sm inv b hf z),w⟩⟩

theorem spectral (d : Embeddings) : Nonempty Original.Bases :=
  Resolution.bases (to_operators d)
#print axioms strict_spectrum
#print axioms spectral
end Energy
end R10
end GoldbachBelowTwo.Hydra051.Independent
