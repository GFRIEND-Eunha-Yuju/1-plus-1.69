import C15Charts
import C14Bound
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

namespace C15

/-! # Interface with the R6 boundedness result of c14 -/

variable {q : ℕ} {f : ℍ → ℂ}

/-- A single high-strip norm bound in each normalized chart propagates to every
integral chart. Its threshold scales by the width. -/
theorem high_of_charts (hq : 0 < q)
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (ht : ∀ i : IndexB q, ∃ Y : ℝ, ∀ z : ℍ, Y ≤ z.im → ‖f (chart i • z)‖ ≤ 1) :
    ∀ γ : SL(2, ℤ), ∃ Y : ℝ, ∀ z : ℍ, Y ≤ z.im → ‖f (γ • z)‖ ≤ 1 := by
  let : NeZero q := ⟨hq.ne'⟩
  intro γ
  obtain ⟨i, b, he⟩ := translated_frame hi γ
  obtain ⟨Y, hY⟩ := ht i
  let w := OrbitRead59.height i.1
  have hw : 0 < (w : ℤ) := (width_formula i).1
  have hp : 0 < (w : ℝ) := by exact_mod_cast hw
  refine ⟨Y * w, fun z hz ↦ ?_⟩
  have hz' : Y ≤ z.im / w := (le_div_iff₀ hp).mpr hz
  have h := hY (hpt ((z.re + b) / w) (z.im / w) (div_pos z.im_pos hp)) (by
    simpa [hpt] using hz')
  rw [Projective59.chart, mul_smul, diag_unscale w hw (z.re + b) z.im z.im_pos,
    ← he z.re z.im z.im_pos,
    show hpt z.re z.im z.im_pos = z from UpperHalfPlane.ext z.re_add_im] at h
  exact h

/-- Construct a project Maass cusp form from pointwise properties and one
ordinary paired series plus a high-strip estimate per arithmetic cusp. -/
theorem maass_of_T17_charts {a : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hs : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (he : ∀ z : ℂ, 0 < z.im →
      laplacian (f ∘ UpperHalfPlane.ofComplex) z = a * (f ∘ UpperHalfPlane.ofComplex) z)
    (ht : ∀ i : IndexB q, ∃ Y : ℝ, ∀ z : ℍ, Y ≤ z.im → ‖f (chart i • z)‖ ≤ 1)
    (hexp : ∀ i : IndexB q, ∃ (t : ℂ) (r : ℤ → ℂ), 1/4 + t ^ 2 = (a : ℂ) ∧
      B9.Fourier t r (fun z ↦ f (chart i • z))) :
    IsMaassCuspForm q (spec a) f := by
  refine ⟨hs, hi, ?_, C14.bounded_of_high hq hs hi (high_of_charts hq hi ht),
    cuspidal_of_T17_charts ha hi hexp⟩
  intro z hz
  rw [spec_sq]
  exact he z hz

#print axioms high_of_charts
#print axioms maass_of_T17_charts
#print axioms cuspidal_of_hasSum
end C15
end R6
end GoldbachBelowTwo.Hydra051.Independent
