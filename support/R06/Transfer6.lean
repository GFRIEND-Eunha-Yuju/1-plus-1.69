import C10Profile
import C5Kernel
import C6Laplace
import C3Green
import Balance6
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

open C10

theorem laplace_kernel {p : ℝ → ℂ} (hp : Profile p) (w z : ℍ) :
    laplacian (G p w) z = K (radial p) w z := by
  rw [laplacian_G_eq_K p w z.im_pos, C5.laplacian_K_chart p w z.im_pos,
    C6.laplacian_comp (C5.contDiffAt_A w z.im_pos) hp.1]
  have h := C5.radial_coefficients p w z.im_pos
  rw [UpperHalfPlane.ofComplex_apply] at h
  rw [show K (radial p) w z = K (radial p) z w by unfold K; rw [dist_comm], ← h]
  simp only [Complex.ofReal_add,Complex.ofReal_pow]
  ring

theorem transfer {q : ℕ} {a : ℝ} {f : ℍ → ℂ}
    (hf : IsMaassCuspForm q (spec a) f) : Transfers f a := by
  intro p hp w
  obtain ⟨hG,hc,hs⟩ := profile_extension w hp
  have e := (C3.maass_test hf hG hc hs).2.2
  simp only [laplace_kernel hp, G_coe_K_swap, spec_sq] at e
  simpa only [act,mul_comm] using e

#print axioms transfer
end R6
end GoldbachBelowTwo.Hydra051.Independent
