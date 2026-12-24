import Decay6
import Family6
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

variable {q : ℕ} {a : ℝ} {f : ℍ → ℂ}

open C15

/-- Smooth automorphic solution and a classical nonconstant Fourier series
for a single normalized representative of each cusp. -/
structure FourierRow (q : ℕ) (a : ℝ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}
  inv : Invar q f
  eigen : ∀ z : ℂ, 0 < z.im →
    laplacian (f ∘ UpperHalfPlane.ofComplex) z = a * (f ∘ UpperHalfPlane.ofComplex) z
  expansion : ∀ i : IndexB q, ∃ (t : ℂ) (r : ℤ → ℂ), 1/4 + t ^ 2 = (a : ℂ) ∧
    B9.Fourier t r (fun z ↦ f (chart i • z))

theorem FourierRow.classical (s : FourierRow q a f) (hq : 0 < q) (ha : 0 < a) :
    ClassicalRow q a f := by
  let : NeZero q := ⟨hq.ne'⟩
  refine ⟨s.smooth,s.inv,s.eigen,?_,?_⟩
  · intro γ
    obtain ⟨i,b,he⟩ := translated_frame s.inv γ
    obtain ⟨t,r,ht,hr⟩ := s.expansion i
    let w := OrbitRead59.height i.1
    have hw : 0 < (w : ℤ) := (width_formula i).1
    have hp : 0 < (w : ℝ) := by exact_mod_cast hw
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨Y,hY⟩ := (UpperHalfPlane.atImInfty_mem
      {z : ℍ | dist (f (chart i • z)) 0 < ε}).mp
        (Metric.tendsto_nhds.mp (fourier_decay ha ht hr) ε hε)
    refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨Y * w, fun z hz => ?_⟩
    have hz' : Y ≤ z.im / w := (le_div_iff₀ hp).mpr hz
    have h := hY (hpt ((z.re + b) / w) (z.im / w) (div_pos z.im_pos hp)) (by
      simpa [hpt] using hz')
    simp only [Set.mem_setOf_eq] at h
    rw [Projective59.chart, mul_smul, diag_unscale w hw (z.re + b) z.im z.im_pos,
      ← he z.re z.im z.im_pos,
      show hpt z.re z.im z.im_pos = z from UpperHalfPlane.ext z.re_add_im] at h
    exact h
  · intro γ
    obtain ⟨i,b,he⟩ := translated_frame s.inv γ
    let w := OrbitRead59.height i.1
    have hw : 0 < (w : ℤ) := (width_formula i).1
    have hd : w ∣ q := Int.natCast_dvd_natCast.mp
      (((width_formula i).2 q).mp (dvd_mul_left _ _))
    have hp : 0 < (w : ℝ) := by exact_mod_cast hw
    refine ⟨w, by exact_mod_cast hw, hd, fun y hy ↦ ?_⟩
    obtain ⟨t,r,ht,hr⟩ := s.expansion i
    let c := mode150 a r (y/w)
    have hs (u : ℝ) : HasSum (fun m : ℤ ↦ c m * eAdd ((m:ℝ)*u))
        (f (chart i • hpt u (y/w) (div_pos hy hp))) := by
      simpa [hpt,c] using (B9.sym_of_fourier ht hr).sum ha (hpt u (y/w) (div_pos hy hp))
    refine ⟨fun m ↦ c m * eAdd ((m : ℝ) * b / w), by simp [c, mode150], fun x ↦ ?_⟩
    rw [he]
    have h := hs ((x + b) / w)
    rw [Projective59.chart, mul_smul, diag_unscale w hw (x + b) y hy] at h
    have phase (m : ℤ) : (m : ℝ) * ((x + b) / w) = m * (b : ℝ) / w + m * x / w := by ring
    simp only [phase, Kl.eAdd_add, ← mul_assoc] at h
    exact h

theorem FourierRow.maass (s : FourierRow q a f) (hq : 0 < q) (ha : 0 < a) :
    IsMaassCuspForm q (spec a) f := classical_to_maass hq (s.classical hq ha)

#print axioms FourierRow.maass
end R6
end GoldbachBelowTwo.Hydra051.Independent
