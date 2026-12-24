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

namespace C14

/-! At weight zero, a single real scaling at one point of each cusp orbit
suffices.  In particular the integral matrices used in the finite tiling
need not themselves be normalized scaling matrices. -/

variable {q : ℕ} {f : ℍ → ℂ}

/-- Two coordinates above the same cusp differ by an element fixing infinity. -/
theorem decay_of_same_cusp {σ g : GL (Fin 2) ℝ}
    (he : g • (OnePoint.infty : OnePoint ℝ) = σ • (OnePoint.infty : OnePoint ℝ))
    (ht : Tendsto (fun z : ℍ => f (σ • z)) UpperHalfPlane.atImInfty (𝓝 0)) :
    Tendsto (fun z : ℍ => f (g • z)) UpperHalfPlane.atImInfty (𝓝 0) := by
  have hfix : (σ⁻¹ * g) • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := by
    rw [mul_smul, he, inv_smul_smul]
  have h := ht.comp (UpperHalfPlane.tendsto_smul_atImInfty
    (OnePoint.smul_infty_eq_self_iff.mp hfix))
  simpa only [Function.comp_def, mul_smul, smul_inv_smul] using h

theorem isCusp_translate (hq : 1 ≤ q) (r : SL(2, ℤ)) :
    IsCusp ((r : GL (Fin 2) ℝ) • (OnePoint.infty : OnePoint ℝ))
      (CongruenceSubgroup.Gamma0 q) := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  exact (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr
    (isCusp_SL2Z_iff'.mpr ⟨r, rfl⟩)

/-- A real scaling may be chosen at any Γ₀(q)-equivalent point, independently
for each orbit. No condition on the width of that scaling is needed. -/
theorem decay_of_cusp_orbits (hq : 1 ≤ q)
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (hzero : ∀ a : OnePoint ℝ, IsCusp a (CongruenceSubgroup.Gamma0 q) →
      ∃ δ ∈ CongruenceSubgroup.Gamma0 q, ∃ σ : GL (Fin 2) ℝ,
        σ • (OnePoint.infty : OnePoint ℝ) = (δ : GL (Fin 2) ℝ) • a ∧
        Tendsto (fun z : ℍ => f (σ • z)) UpperHalfPlane.atImInfty (𝓝 0))
    (r : SL(2, ℤ)) :
    Tendsto (fun z : ℍ => f (r • z)) UpperHalfPlane.atImInfty (𝓝 0) := by
  obtain ⟨δ, hδ, σ, he, ht⟩ := hzero _ (isCusp_translate hq r)
  have hg : ((δ : GL (Fin 2) ℝ) * (r : GL (Fin 2) ℝ)) • (OnePoint.infty : OnePoint ℝ)
      = σ • (OnePoint.infty : OnePoint ℝ) := by
    rw [mul_smul, he]
  have h := decay_of_same_cusp hg ht
  have hi' (w : ℍ) : f ((δ : GL (Fin 2) ℝ) • w) = f w := hi δ hδ w
  simpa only [mul_smul, hi', ModularGroup.sl_moeb] using h

theorem bounded_of_cusp_orbits (hq : 1 ≤ q)
    (hs : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (hzero : ∀ a : OnePoint ℝ, IsCusp a (CongruenceSubgroup.Gamma0 q) →
      ∃ δ ∈ CongruenceSubgroup.Gamma0 q, ∃ σ : GL (Fin 2) ℝ,
        σ • (OnePoint.infty : OnePoint ℝ) = (δ : GL (Fin 2) ℝ) • a ∧
        Tendsto (fun z : ℍ => f (σ • z)) UpperHalfPlane.atImInfty (𝓝 0)) :
    ∃ B : ℝ, ∀ w : ℍ, ‖f w‖ ≤ B :=
  bounded_of_cusp_decay hq hs hi (decay_of_cusp_orbits hq hi hzero)

/-- The intrinsic Mathlib cusp condition, specialized to weight zero. -/
theorem bounded_of_isZeroAt (hq : 1 ≤ q)
    (hs : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (hzero : ∀ a : OnePoint ℝ, IsCusp a (CongruenceSubgroup.Gamma0 q) →
      OnePoint.IsZeroAt a f 0) :
    ∃ B : ℝ, ∀ w : ℍ, ‖f w‖ ≤ B := by
  apply bounded_of_cusp_decay hq hs hi
  intro r
  have hz := hzero _ (isCusp_translate hq r)
  have h := (OnePoint.isZeroAt_iff_forall_SL2Z (isCusp_SL2Z_iff'.mpr ⟨r, rfl⟩)).mp hz r rfl
  simpa only [UpperHalfPlane.IsZeroAtImInfty, ZeroAtFilter,
    ModularForm.SL_slash_def, neg_zero, zpow_zero, mul_one] using h

/-- Supply the actual missing field to the project constructor. The differential
equation and zero horocycle averages remain distinct inputs. -/
theorem maass_of_fd {κ : ℂ} (hq : 1 ≤ q)
    (hs : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (he : ∀ z : ℂ, 0 < z.im →
      GoldbachBelowTwo.V7Port.Spectral.laplacian (f ∘ UpperHalfPlane.ofComplex) z =
        (1 / 4 + κ ^ 2) * (f ∘ UpperHalfPlane.ofComplex) z)
    (ht : ∀ r ∈ repsAt q, ∃ Y : ℝ, ∀ z ∈ ModularGroup.fd,
      Y ≤ z.im → ‖f (r • z)‖ ≤ 1)
    (hav : ∀ (γ : SL(2, ℤ)) (y : ℝ) (hy : 0 < y),
      ∫ x : ℝ in (0 : ℝ)..(q : ℝ), f (γ • hpt x y hy) = 0) :
    IsMaassCuspForm q κ f :=
  IsMaassCuspForm.mk hs hi he (bounded_of_fd hq hs hi ht) hav

end C14
end R6
end GoldbachBelowTwo.Hydra051.Independent
