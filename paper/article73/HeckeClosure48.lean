import MaaLaplace48
import MaaSmooth48
import MaaBound48
import HolAnalytic48
import HolZero48

/-! Analytic part of the Hecke action on the actual V7Port spaces.
We work locally in the open chart; the extensions below the real axis need not
be smooth.  The remaining group and period conditions are exposed, not assumed
for each individual summand. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups ModularForm
open UpperHalfPlane GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.HeckeClosure48

private def At (z μ : ℂ) (F : ℂ → ℂ) : Prop :=
  ContDiffAt ℝ 2 F z ∧ laplacian F z = μ * F z

private theorem At.mul {z μ : ℂ} {F : ℂ → ℂ} (c : ℂ) (h : At z μ F) :
    At z μ (fun w => c * F w) := by
  refine ⟨contDiffAt_const.mul h.1, ?_⟩
  have he := h.2
  have hD : iteratedFDeriv ℝ 2 (fun w => c * F w) z = c • iteratedFDeriv ℝ 2 F z :=
    iteratedFDeriv_const_smul_apply' (a := c) h.1
  calc
    _ = c * laplacian F z := by
      unfold laplacian
      rw [hD]
      simp only [smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [he]; ring

private theorem At.sum {ι : Type*} {z μ : ℂ} {s : Finset ι} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, At z μ (F i)) : At z μ (fun w => ∑ i ∈ s, F i w) := by
  have hC : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) z := fun i hi => (h i hi).1
  refine ⟨ContDiffAt.sum hC, ?_⟩
  calc
    _ = ∑ i ∈ s, laplacian (F i) z := by
      unfold laplacian
      rw [iteratedFDeriv_fun_sum_apply hC]
      simp only [sum_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => (h i hi).2

/-- The full normalized Hecke operator preserves the Laplace eigen-equation,
including at bad primes or at the zero index. -/
theorem eigen {q : ℕ} {κ : ℂ} {f : ℍ → ℂ} (hf : IsMaassCuspForm q κ f)
    (k : ℤ) (n : ℕ) (z : ℂ) (hz : 0 < z.im) :
    laplacian (↑ₕ (heckeOp k q n f)) z = (1/4 + κ^2) * (↑ₕ (heckeOp k q n f)) z := by
  suffices h : At z (1/4 + κ^2) (↑ₕ (heckeOp k q n f)) from h.2
  simp only [Function.comp_def, heckeOp]
  refine At.mul _ (At.sum fun a _ => At.sum fun b _ => At.mul _ ?_)
  refine ⟨?_, MaaLaplace48.eigen hf a b (n/a) z hz⟩
  exact ((MaaSmooth48.affine_smooth hf.smooth a b (n/a)).contDiffAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)).of_le (by simp)

/-- For a genuine input cusp form the two arithmetic fields suffice. -/
theorem maass_iff {q : ℕ} {κ : ℂ} {f : ℍ → ℂ} (hf : IsMaassCuspForm q κ f) (n : ℕ) :
    IsMaassCuspForm q κ (heckeOp 0 q n f) ↔
    (∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, heckeOp 0 q n f (γ • z) = heckeOp 0 q n f z) ∧
    (∀ γ : SL(2, ℤ), ∀ (y : ℝ) (hy : 0 < y),
      ∫ x in (0 : ℝ)..(q : ℝ), heckeOp 0 q n f (γ • hpt x y hy) = 0) :=
  ⟨fun h => ⟨h.invariant, h.cuspidal⟩, fun h =>
    ⟨MaaSmooth48.hecke_smooth hf 0 n, h.1, eigen hf 0 n, MaaBound48.bounded hf 0 n, h.2⟩⟩

/-- The slash law is the only missing field in the holomorphic case. -/
theorem hol_of_slash {q : ℕ} [NeZero q] {k : ℤ} {f : ℍ → ℂ}
    (hf : IsHoloCuspForm q k f) (n : ℕ)
    (hs : ∀ γ ∈ ((CongruenceSubgroup.Gamma0 q : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)), (heckeOp k q n f ∣[k] γ) = heckeOp k q n f) :
    IsHoloCuspForm q k (heckeOp k q n f) := by
  exact ⟨{ toFun := heckeOp k q n f, slash_action_eq' := hs,
           holo' := HolAnalytic48.heckeOp_holo hf n,
           zero_at_cusps' := fun hc => HolCusp47.hecke_zero hf n hc }, rfl⟩
end GoldbachBelowTwo.Hydra051.HeckeClosure48
