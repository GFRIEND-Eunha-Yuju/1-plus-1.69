import Hilbert6
import Cross6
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
namespace R6

variable {q : ℕ} {P : Book}

theorem inner_area {u v : ℍ → ℂ} (hu : MemLp u 2 (areaAt q)) (hv : MemLp v 2 (areaAt q)) :
    inner ℂ (hu.toLp u) (hv.toLp v) = ∫ z, v z * conj (u z) ∂areaAt q := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with z e f
  rw [e, f, RCLike.inner_apply]

/-- Density is in L² of the unrestricted sequence. Neither the coefficients,
the support in one eigenspace, nor a pointwise series is part of the input. -/
def HilbertM (q : ℕ) (P : Book) : Prop :=
  (∀ i, 0 < P.ev i) ∧
  ∃ h : ∀ i, IsMaassCuspForm q (spec (P.ev i)) (P.form i),
  (∀ i j, (∫ z, P.form i z * conj (P.form j z) ∂areaAt q) = if i = j then 1 else 0) ∧
  ∀ (hq : 0 < q) (a : ℝ), 0 < a → ∀ u, ∀ hu : IsMaassCuspForm q (spec a) u,
    (B12.square_integrable hq hu).toLp u ∈
      (Submodule.span ℂ (Set.range (fun i =>
        (B12.square_integrable hq (h i)).toLp (P.form i)))).topologicalClosure

theorem basis_of_hilbert (hq : 0 < q) (d : P.Discrete) (h : HilbertM q P) :
    P.BasisAt q := by
  obtain ⟨pos,cusp,gram,dense⟩ := h
  refine (B12.basis_iff_area hq).2 ⟨B12.discrete_iff_escape.mp d,pos,cusp,gram,?_⟩
  intro a ha u hu
  have off (i : ℕ) (hne : P.ev i ≠ a) := cross_area hq hne hu (cusp i)
  refine ⟨off, ?_⟩
  let J := (fibre_finite d a).toFinset
  let V := fun i => (B12.square_integrable hq (cusp i)).toLp (P.form i)
  have gr (i j : ℕ) : inner ℂ (V i) (V j) = if i = j then 1 else 0 := by
    unfold V
    rw [inner_area, gram]
    simp only [eq_comm]
  have zero (i : ℕ) (hi : i ∉ J) :
      inner ℂ (V i) ((B12.square_integrable hq hu).toLp u) = 0 := by
    unfold V
    rw [inner_area]
    apply off i
    intro e
    apply hi
    unfold J
    rw [Set.Finite.mem_toFinset]
    exact e
  have e := finite_energy gr (dense hq a ha u hu) J zero
  simpa only [V, inner_area] using e

theorem area_of_hilbert (hq : 0 < q) (d : P.Discrete) (h : HilbertM q P) :
    B2.AreaM q P := by
  obtain ⟨_,pos,cusp,_,span⟩ := basis_of_hilbert hq d h
  exact ⟨pos,cusp,h.2.choose_spec.1,span⟩

#print axioms basis_of_hilbert
#print axioms area_of_hilbert
end R6
end GoldbachBelowTwo.Hydra051.Independent
