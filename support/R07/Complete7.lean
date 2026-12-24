import Total7
import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

variable {q : ℕ}

/-- Only bounded smooth cuspidal test functions, with no eigenvalue
attached. This is a linear class even across distinct eigenspaces. -/
structure TestCusp (q : ℕ) (u : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (u ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}
  inv : Invar q u
  bound : ∃ B : ℝ, ∀ z, ‖u z‖ ≤ B
  zero : ∀ (γ : SL(2,ℤ)) (y : ℝ) (hy : 0 < y),
    (∫ x in (0:ℝ)..q, u (γ • hpt x y hy)) = 0

theorem good_of_cusp {u : ℍ → ℂ} {κ : ℂ} (h : IsMaassCuspForm q κ u) :
    TestCusp q u := ⟨h.smooth,h.invariant,h.bounded,h.cuspidal⟩

theorem TestCusp.sub {u v : ℍ → ℂ} (hu : TestCusp q u) (hv : TestCusp q v) (a : ℂ) :
    TestCusp q (u - a • v) := by
  refine ⟨hu.smooth.sub (hv.smooth.const_smul a),?_,?_,?_⟩
  · intro γ hγ z
    simp only [Pi.sub_apply,Pi.smul_apply,hu.inv γ hγ,hv.inv γ hγ]
  · obtain ⟨B,hB⟩ := hu.bound
    obtain ⟨D,hD⟩ := hv.bound
    refine ⟨B + ‖a‖*D,fun z => ?_⟩
    refine (norm_sub_le _ _).trans (add_le_add (hB z) ?_)
    simpa only [Pi.smul_apply,norm_smul] using
      (mul_le_mul_of_nonneg_left (hD z) (norm_nonneg a))
  · intro γ y hy
    have hc : Continuous (fun x : ℝ => γ • hpt x y hy) := by
      apply Continuous.const_smul
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      change Continuous (fun x : ℝ => (x:ℂ) + y * Complex.I)
      fun_prop
    have hi : IntervalIntegrable (fun x => u (γ • hpt x y hy)) volume 0 (q:ℝ) := ((C14.continuous_of_smooth hu.smooth).comp hc).intervalIntegrable (0:ℝ) (q:ℝ)
    have hj : IntervalIntegrable (fun x => a • v (γ • hpt x y hy)) volume 0 (q:ℝ) := (((C14.continuous_of_smooth hv.smooth).comp hc).const_smul a).intervalIntegrable
      (0:ℝ) (q:ℝ)
    simp only [Pi.sub_apply,Pi.smul_apply]
    rw [intervalIntegral.integral_sub hi hj]
    rw [hu.zero γ y hy, intervalIntegral.integral_smul,hv.zero γ y hy,smul_zero,sub_zero]

/-- Triviality of the orthogonal complement, in ordinary integral notation.
No closed span, convergence, or assertion about a particular eigenvalue. -/
def Total (q : ℕ) (F : ℕ → ℍ → ℂ) : Prop :=
  ∀ u : ℍ → ℂ, TestCusp q u → MemLp u 2 (areaAt q) →
    (∀ i, (∫ z, u z * conj (F i z) ∂areaAt q) = 0) →
    (∫ z, u z * conj (u z) ∂areaAt q) = 0

theorem series_of_total {B : Book}
    (pos : ∀ i, 0 < B.ev i) (row : ∀ i, FourierRow q (B.ev i) (B.form i))
    (esc : Tendsto B.ev atTop atTop)
    (gram : ∀ i j, (∫ z, B.form i z * conj (B.form j z) ∂areaAt q) = if i = j then 1 else 0)
    (complete : Total q B.form) : SeriesRows q B := by
  refine ⟨pos,row,gram,?_⟩
  intro hq a ha u hu
  let E := Lp ℂ 2 (areaAt q)
  let C : E → Prop := fun x => ∃ (f : ℍ → ℂ) (h : MemLp f 2 (areaAt q)),
    TestCusp q f ∧ h.toLp f = x
  have forms := fun i => (row i).maass hq (pos i)
  let V := fun i => (B12.square_integrable hq (forms i)).toLp (B.form i)
  have cls : C ((B12.square_integrable hq hu).toLp u) :=
    ⟨u,_,good_of_cusp hu,rfl⟩
  have step : ∀ x, C x → ∀ (i : ℕ) (b : ℂ), C (x - b • V i) := by
    rintro _ ⟨f,h,hf,rfl⟩ i b
    have hv := B12.square_integrable hq (forms i)
    exact ⟨f - b • B.form i, h.sub (hv.const_smul b),
      hf.sub (good_of_cusp (forms i)) b, by
        rw [MemLp.toLp_sub h (hv.const_smul b),MemLp.toLp_const_smul b hv]⟩
  have tot : ∀ x, C x → (∀ i, inner ℂ (V i) x = 0) → x = 0 := by
    rintro _ ⟨w,hw,ht,rfl⟩ he
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_area]
    apply complete w ht hw
    intro i
    simpa only [V,inner_area] using he i
  have gr (i j : ℕ) : inner ℂ (V i) (V j) = if i = j then 1 else 0 := by
    unfold V
    rw [inner_area,gram]
    simp only [eq_comm]
  let J := (fibre_finite (B12.discrete_iff_escape.mpr esc) a).toFinset
  have off (i : ℕ) (hi : i ∉ J) :
      inner ℂ (V i) ((B12.square_integrable hq hu).toLp u) = 0 := by
    unfold V
    rw [inner_area]
    apply cross_area hq _ hu (forms i)
    intro e
    apply hi
    unfold J
    rw [Set.Finite.mem_toFinset]
    exact e
  exact Submodule.le_topologicalClosure _ (span_of_total cls step tot gr J off)

#print axioms series_of_total
end R7
end GoldbachBelowTwo.Hydra051.Independent
