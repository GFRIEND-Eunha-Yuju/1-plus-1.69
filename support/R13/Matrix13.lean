import Shift13
import Transfer13
import J06
import J09
import Lines13
import Review12
import I14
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Cusp
variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] {U V : I → SL2R}
variable {σ τ : SL2R}

theorem count (g : Grid q U V) (hσ : IsScalingMatrix q σ) (hτ : IsScalingMatrix q τ)
    (r : ℝ) (hr : 0 < r) :
    (Fintype.card (Row q τ σ V r⁻¹) : ℝ) = r * Fintype.card (Row q σ τ U r) := by
  let x : Row q σ τ U r → ℝ := offset
  let y : Row q τ σ V r⁻¹ → ℝ := offset
  have rev : ∀ j m, ∃ i n, x i + (n:ℤ) = -r * (y j + (m:ℤ)) := by
    intro j m
    obtain ⟨b,n,h⟩ := inverse_shift g.flip hτ hσ r⁻¹ j m
    have E : b.val.scale = r := b.property.trans (inv_inv r)
    exact ⟨⟨b.val,E⟩,n,h.trans (congrArg (fun r : ℝ => -r*(offset j + m)) (inv_inv _))⟩
  obtain ⟨e,he⟩ := Lines.match_step x y hr (unique g hσ τ r) (unique g.flip hτ σ r⁻¹)
    (inverse_shift g hσ hτ r) rev
  exact J06.card_eq_of_periodic_equiv x (fun b => -r * y b) hr e he

theorem paired (g : Grid q U V) (hσ : IsScalingMatrix q σ) (hτ : IsScalingMatrix q τ)
    (t : ℝ) :
    entry q τ σ V (spectral t) = conj (entry q σ τ U (spectral t)) :=
  J09.sum_cpow_spectral_eq_conj_of_multiplicity
    (fun a : Edge q σ τ U => a.scale) (fun b : Edge q τ σ V => b.scale)
    Edge.pos Edge.pos (count g hσ hτ) t

attribute [local instance] Incident.fin
def action (J : Incident q) (U : I → SL2R) (c t : ℝ) : Matrix J.ι J.ι ℂ :=
  Matrix.of fun i j => (c:ℂ) * entry q (J.σ i) (J.σ j) U (spectral t)

theorem adjoint (J : Incident q) (g : Grid q U V) (c t : ℝ) :
    (action J U c t).conjTranspose = action J V c t := by
  ext i j
  simp only [Matrix.conjTranspose_apply,action,Matrix.of_apply,Complex.star_def,map_mul,
    Complex.conj_ofReal,paired g (J.hs j) (J.hs i)]

theorem waves (J : Incident q) (g : Grid q U V) (hu : Rat U) (hv : Rat V) (c : ℝ) :
    ∀ᵐ t : ℝ, ∃ M : Matrix J.ι J.ι ℂ,
      (∀ i z, (c:ℂ) * (∑ r, I14.leftWave J t i (U r • z)) =
        ∑ j, M i j * I14.leftWave J t j z) ∧
      (∀ i z, (c:ℂ) * (∑ r, I14.leftWave J t i (V r • (fricke q (NeZero.pos q) • z))) =
        ∑ j, M.conjTranspose i j * I14.rightWave J t j z) := by
  filter_upwards [continued J g hv,continued J g.flip hu] with t f h
  refine ⟨action J U c t,?_,?_⟩
  · intro i z
    rw [f,Finset.mul_sum]
    simp only [action,Matrix.of_apply,mul_assoc]
  · intro i z
    rw [adjoint J g,h,Finset.mul_sum]
    simp only [action,Matrix.of_apply,mul_assoc,I14.leftWave,I14.rightWave]

#print axioms count
#print axioms paired
#print axioms adjoint
#print axioms waves
end Cusp
end R13
end GoldbachBelowTwo.Hydra051.Independent
