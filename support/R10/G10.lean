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

namespace G10

variable {q : ℕ} {a : ℝ} {f : ℍ → ℂ}

/-- Continuous weight-zero functions on Γ₀(q) need only decay in each integral frame.
The height threshold may depend on that frame, but is uniform in the real part. -/
theorem bounded_of_sl2z_decay (hq : 0 < q) (hc : Continuous f) (hi : R6.Invar q f)
    (hd : ∀ γ : SL(2, ℤ), Tendsto (fun z : ℍ => f (γ • z)) UpperHalfPlane.atImInfty (𝓝 0)) :
    ∃ B : ℝ, ∀ z : ℍ, ‖f z‖ ≤ B :=
  C14.bounded_of_reps (repsAt_ok hq) hc hi
    (fun γ _ => ⟨1, C14.tail_of_tendsto_fd ((hd γ).mono_left inf_le_left)⟩)

/-- A translate in an integral frame has normalized coordinates ((x+b)/w, y/w).
Only invariance and the normalized limits are needed for this step. -/
theorem sl2z_decay_of_chart (hq : 0 < q) (hi : R6.Invar q f)
    (hd : ∀ i : IndexB q, Tendsto (fun z : ℍ => f (chart i • z)) UpperHalfPlane.atImInfty (𝓝 0))
    (γ : SL(2, ℤ)) :
    Tendsto (fun z : ℍ => f (γ • z)) UpperHalfPlane.atImInfty (𝓝 0) := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨i, b, he⟩ := C15.translated_frame hi γ
  let w := OrbitRead59.height i.1
  have hw : 0 < (w : ℤ) := (width_formula i).1
  have hp : 0 < (w : ℝ) := by exact_mod_cast hw
  intro s hs
  obtain ⟨Y, hY⟩ := (UpperHalfPlane.atImInfty_mem _).mp (hd i hs)
  refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨Y * w, fun z hz => ?_⟩
  have hz' : Y ≤ z.im / w := (le_div_iff₀ hp).mpr hz
  have h := hY (hpt ((z.re + b) / w) (z.im / w) (div_pos z.im_pos hp)) (by
    simpa [hpt] using hz')
  change f (chart i • _) ∈ s at h
  rw [Projective59.chart, mul_smul, C15.diag_unscale w hw (z.re + b) z.im z.im_pos,
    ← he z.re z.im z.im_pos,
    show hpt z.re z.im z.im_pos = z from UpperHalfPlane.ext z.re_add_im] at h
  exact h

/-- The reverse change of coordinates has height w*y and requires no invariance. -/
theorem chart_decay_of_sl2z (hq : 0 < q)
    (hd : ∀ γ : SL(2, ℤ), Tendsto (fun z : ℍ => f (γ • z)) UpperHalfPlane.atImInfty (𝓝 0))
    (i : IndexB q) :
    Tendsto (fun z : ℍ => f (chart i • z)) UpperHalfPlane.atImInfty (𝓝 0) := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨γ, hγ⟩ := R7.frame_integral i
  let w := OrbitRead59.height i.1
  have hw : 0 < (w : ℤ) := (width_formula i).1
  have hp : 0 < (w : ℝ) := by exact_mod_cast hw
  intro s hs
  obtain ⟨Y, hY⟩ := (UpperHalfPlane.atImInfty_mem _).mp (hd γ hs)
  refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨Y / w, fun z hz => ?_⟩
  have hz' : Y ≤ w * z.im := (div_le_iff₀' hp).mp hz
  have h := hY (hpt (w*z.re) (w*z.im) (mul_pos hp z.im_pos)) (by simpa [hpt] using hz')
  have e := C15.diag_unscale w hw (w*z.re) (w*z.im) (mul_pos hp z.im_pos)
    (div_pos (mul_pos hp z.im_pos) hp)
  simp only [mul_div_cancel_left₀ _ hp.ne'] at e
  change f (chart i • z) ∈ s
  rw [Projective59.chart, mul_smul, ← hγ]
  rw [show hpt z.re z.im z.im_pos = z from UpperHalfPlane.ext z.re_add_im] at e
  rw [e, StripMatrix57.cast_smul]
  exact h

theorem chart_decay_iff (hq : 0 < q) (hi : R6.Invar q f) :
    (∀ i : IndexB q, Tendsto (fun z : ℍ => f (chart i • z)) UpperHalfPlane.atImInfty (𝓝 0)) ↔
    (∀ γ : SL(2, ℤ), Tendsto (fun z : ℍ => f (γ • z)) UpperHalfPlane.atImInfty (𝓝 0)) :=
  ⟨sl2z_decay_of_chart hq hi, chart_decay_of_sl2z hq⟩

theorem bounded_of_chart_decay (hq : 0 < q) (hc : Continuous f) (hi : R6.Invar q f)
    (hd : ∀ i : IndexB q, Tendsto (fun z : ℍ => f (chart i • z)) UpperHalfPlane.atImInfty (𝓝 0)) :
    ∃ B : ℝ, ∀ z : ℍ, ‖f z‖ ≤ B :=
  bounded_of_sl2z_decay hq hc hi (sl2z_decay_of_chart hq hi hd)

/-- R9.Spatial.Eigen with its global bound replaced by normalized cusp limits. -/
structure ChartEigen (q : ℕ) (a : ℝ) (f : ℍ → ℂ) : Prop where
  eig : SmoothEigen a (f ∘ UpperHalfPlane.ofComplex)
  inv : R6.Invar q f
  decay : ∀ i : IndexB q, Tendsto (fun z : ℍ => f (chart i • z)) UpperHalfPlane.atImInfty (𝓝 0)
  mean : ∀ i : IndexB q, ∀ y : ℝ, ∀ hy : 0 < y, (∫ x in (0:ℝ)..1, f (chart i • hpt x y hy)) = 0

theorem ChartEigen.toEigen (d : ChartEigen q a f) (hq : 0 < q) : R9.Spatial.Eigen q a f :=
  ⟨d.eig, d.inv, bounded_of_chart_decay hq (C14.continuous_of_smooth d.eig.sm) d.inv d.decay,
   d.mean⟩

theorem ChartEigen.row [NeZero q] (d : ChartEigen q a f) (ha : 0 < a) :
    R6.FourierRow q a f :=
  R9.Spatial.row ha (d.toEigen (NeZero.pos q))

/-- At positive eigenvalue R9's expansion gives the converse. -/
theorem chartEigen_iff (hq : 0 < q) (ha : 0 < a) :
    ChartEigen q a f ↔ R9.Spatial.Eigen q a f := by
  let : NeZero q := ⟨hq.ne'⟩
  refine ⟨fun d => d.toEigen hq, fun d => ⟨d.eig, d.inv, ?_, d.mean⟩⟩
  intro i
  obtain ⟨t, r, ht, hr⟩ := (R9.Spatial.row ha d).expansion i
  exact R6.fourier_decay ha ht hr

/-- Supply R9 with exactly the given eigenvalues and functions. The Gram and Parseval
requirements have their original normalizations, and decay is per row and per cusp. -/
def basisOfCharts (hq : 0 < q) (ev : ℕ → ℝ) (form : ℕ → ℍ → ℂ)
    (positive : ∀ i, 0 < ev i) (sorted : Monotone ev) (count : R9.Spatial.Weyl ev)
    (eig : ∀ i, ChartEigen q (ev i) (form i))
    (gram : ∀ i j, (∫ z, form i z * conj (form j z) ∂areaAt q) = if i = j then 1 else 0)
    (parseval : R9.Spatial.Parseval q form) : R9.Spatial.CuspBasis q :=
  ⟨ev, form, positive, sorted, count, fun i => (eig i).toEigen hq, gram, parseval⟩

/-- Passing an existing basis through the local condition preserves the basis itself. -/
theorem basisOfCharts_eq (hq : 0 < q) (D : R9.Spatial.CuspBasis q) :
    basisOfCharts hq D.ev D.form D.positive D.sorted D.count
      (fun i => (chartEigen_iff hq (D.positive i)).mpr (D.eig i)) D.gram D.parseval = D :=
  rfl

#print axioms bounded_of_sl2z_decay
#print axioms sl2z_decay_of_chart
#print axioms chart_decay_of_sl2z
#print axioms chart_decay_iff
#print axioms bounded_of_chart_decay
#print axioms ChartEigen.toEigen
#print axioms ChartEigen.row
#print axioms chartEigen_iff
#print axioms basisOfCharts
#print axioms basisOfCharts_eq

end G10
end R10
end GoldbachBelowTwo.Hydra051.Independent
