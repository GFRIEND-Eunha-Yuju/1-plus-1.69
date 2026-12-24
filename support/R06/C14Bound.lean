import OnlyValue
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

/-! Weight-zero bounds for Γ₀(q).  No spectral predicate occurs among the inputs.
The tail bounds and their starting heights may depend on the tile. -/

variable {q : ℕ} {f : ℍ → ℂ} {R : Finset SL(2, ℤ)}

/-- Use only the smoothness field, in its original complex-coordinate formulation. -/
theorem continuous_of_smooth
    (hs : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}) :
    Continuous f := by
  have hc := hs.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    (fun w => w.im_pos)
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using hc

/-- Glue a bound high in the *closed* standard domain to one on the compact truncation. -/
theorem bound_on_fd {F : ℍ → ℂ} (hc : Continuous F)
    (ht : ∃ A Y : ℝ, ∀ z ∈ ModularGroup.fd, Y ≤ z.im → ‖F z‖ ≤ A) :
    ∃ B : ℝ, ∀ z ∈ ModularGroup.fd, ‖F z‖ ≤ B := by
  obtain ⟨A, Y, htail⟩ := ht
  obtain ⟨C, hC⟩ :=
    (ModularGroup.isCompact_truncatedFundamentalDomain Y).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max A C, fun z hz => ?_⟩
  rcases le_total Y z.im with h | h
  · exact (htail z hz h).trans (le_max_left _ _)
  · exact (hC z ⟨hz, h⟩).trans (le_max_right _ _)

/-- Exact pointwise reduction, including boundary points. Apply the right-coset
representative condition to the *inverse* of the reducing element. -/
theorem value_on_tile (hR : Reps q R)
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z) (w : ℍ) :
    ∃ r : ↥R, ∃ z ∈ ModularGroup.fd, f w = f (r.val • z) := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd w
  obtain ⟨r, hr, _⟩ := hR g⁻¹
  refine ⟨r, g • w, hg, ?_⟩
  have h := hi (g⁻¹ * r.val⁻¹) hr (r.val • (g • w))
  simpa only [mul_smul, inv_smul_smul] using h

/-- The finitely many local bounds suffice, with no uniformity required a priori. -/
theorem bounded_of_reps (hR : Reps q R) (hc : Continuous f)
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (ht : ∀ r ∈ R, ∃ A Y : ℝ, ∀ z ∈ ModularGroup.fd,
      Y ≤ z.im → ‖f (r • z)‖ ≤ A) :
    ∃ B : ℝ, ∀ w : ℍ, ‖f w‖ ≤ B := by
  have localBound (r : ↥R) : ∃ B : ℝ, ∀ z ∈ ModularGroup.fd, ‖f (r.val • z)‖ ≤ B := by
    have hcont : Continuous (fun z : ℍ => f (r.val • z)) :=
      hc.comp (continuous_const_smul (r.val : GL (Fin 2) ℝ))
    exact bound_on_fd hcont (ht r.val r.property)
  choose b hb using localBound
  obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨B, fun w => ?_⟩
  obtain ⟨r, z, hz, hw⟩ := value_on_tile hR hi w
  rw [hw]
  exact (hb r z hz).trans (hB ⟨r, rfl⟩)

/-- Finite, fundamental-domain-only variant of the unit norm criterion. -/
theorem bounded_of_fd (hq : 1 ≤ q)
    (hs : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (ht : ∀ r ∈ repsAt q, ∃ Y : ℝ, ∀ z ∈ ModularGroup.fd,
      Y ≤ z.im → ‖f (r • z)‖ ≤ 1) :
    ∃ B : ℝ, ∀ w : ℍ, ‖f w‖ ≤ B :=
  bounded_of_reps (repsAt_ok hq) (continuous_of_smooth hs) hi
    (fun r hr => ⟨1, ht r hr⟩)

/-- A limit restricted to the high part of the domain gives the needed tail estimate. -/
theorem tail_of_tendsto_fd {F : ℍ → ℂ}
    (h : Tendsto F (UpperHalfPlane.atImInfty ⊓ Filter.principal ModularGroup.fd) (𝓝 0)) :
    ∃ Y : ℝ, ∀ z ∈ ModularGroup.fd, Y ≤ z.im → ‖F z‖ ≤ 1 := by
  have hev := Filter.eventually_inf_principal.mp
    (Metric.tendsto_nhds.mp h 1 zero_lt_one)
  obtain ⟨Y, hY⟩ := (UpperHalfPlane.atImInfty_mem
    {z : ℍ | z ∈ ModularGroup.fd → dist (F z) 0 < 1}).mp hev
  refine ⟨Y, fun z hz hy => ?_⟩
  have hd : dist (F z) 0 < 1 := hY z hy hz
  simpa only [dist_zero_right] using hd.le

theorem bounded_of_tendsto_fd (hq : 1 ≤ q)
    (hs : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (hzero : ∀ r ∈ repsAt q, Tendsto (fun z : ℍ => f (r • z))
      (UpperHalfPlane.atImInfty ⊓ Filter.principal ModularGroup.fd) (𝓝 0)) :
    ∃ B : ℝ, ∀ w : ℍ, ‖f w‖ ≤ B :=
  bounded_of_fd hq hs hi (fun r hr => tail_of_tendsto_fd (hzero r hr))

/-- The all-translates hypothesis in height coordinates. -/
theorem bounded_of_high (hq : 1 ≤ q)
    (hs : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (ht : ∀ γ : SL(2, ℤ), ∃ Y : ℝ, ∀ z : ℍ, Y ≤ z.im → ‖f (γ • z)‖ ≤ 1) :
    ∃ B : ℝ, ∀ w : ℍ, ‖f w‖ ≤ B := by
  apply bounded_of_fd hq hs hi
  intro r _
  obtain ⟨Y, hY⟩ := ht r
  exact ⟨Y, fun z _ => hY z⟩

/-- Vanishing at the cusps expressed by a genuine limit, uniform in the real part. -/
theorem bounded_of_cusp_decay (hq : 1 ≤ q)
    (hs : ContDiffOn ℝ ∞ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im})
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (hzero : ∀ γ : SL(2, ℤ), Tendsto (fun z : ℍ => f (γ • z))
      UpperHalfPlane.atImInfty (𝓝 0)) :
    ∃ B : ℝ, ∀ w : ℍ, ‖f w‖ ≤ B :=
  bounded_of_tendsto_fd hq hs hi (fun r _ => (hzero r).mono_left inf_le_left)

end C14
end R6
end GoldbachBelowTwo.Hydra051.Independent
