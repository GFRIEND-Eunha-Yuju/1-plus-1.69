import RealSpatial
import RealZero
import MixedAbsolute19
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix ComplexConjugate
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.Independent
open Projective59 FoldPairs FoldPairs.ReadLine
variable {q : ℕ} [NeZero q] {k : ℝ}
open SeriesBridge

theorem ordinary_actual (i : IndexB q) : OrdinaryConstant i := by
  intro s
  exact ⟨RealZero.A i s, RealZero.B i s, fun _ hk => RealZero.projection i s hk⟩

/-- The same explicit good set works for every choice of level and source. -/
theorem spatial_pointwise (t : ℝ) (ht : RealConstant.det (spectral t) ≠ 0)
    (i : IndexB q) :
    Fourier t (fun z => Regular60.E i z (spectral t)) (infinityW q t i) ∧
    Fourier t (fun z => Regular60.E i (fricke q (NeZero.pos q) • z) (spectral t))
      (frickeRows (infinityW q) t i) := by
  have h (j : IndexB q) := RealProjection.infinity_expansion j t ht (ordinary_actual j)
    (coefficients_summable j t)
  refine ⟨h i,?_⟩
  simp only [regular_fricke]
  exact h (frickePerm q i)

/-- No spectral identity or external assumption enters the two expansions. -/
theorem spatial_constructed (q : ℕ) [NeZero q] :
    SpatialRows (infinityW q) (frickeRows (infinityW q)) :=
  spatial_of_constant ordinary_actual

theorem incoming_constructed (q : ℕ) [NeZero q] :
    IncomingSeries (q := q) Regular60.E ∧
    IncomingExpansions Regular60.E (infinityW q) (frickeRows (infinityW q)) := by
  refine ⟨(prescribed_incoming q).1,?_⟩
  filter_upwards [RealConstant.ae_det] with t ht i
  exact ⟨fun z => Regular60.analytic i z t, spatial_pointwise t ht i⟩

theorem mixed_integrable (a : LockTrace60.expectedT) (g : Audit217.StandardGRH)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    ∀ i, Integrable (sourceTerm b h n f (infinityW q) (frickeRows (infinityW q)) i) :=
  spatial_integrable19 a g (spatial_constructed q) b hh hn hf

#print axioms spatial_pointwise
#print axioms spatial_constructed
#print axioms incoming_constructed
#print axioms mixed_integrable
end GoldbachBelowTwo.Hydra051.Independent
