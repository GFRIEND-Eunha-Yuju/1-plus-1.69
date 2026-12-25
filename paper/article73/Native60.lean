import Packet60
/-! Lattice characters: extract the gcd by reindexing all nonzero rows, not
by swapping a conditionally convergent Möbius summation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
open scoped Classical UpperHalfPlane Matrix
open Review208 Review189 Review200.PrintedRaw DirichletCharacter
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
namespace GoldbachBelowTwo.Hydra051.Native60
open Packet60
variable {V U R : Type} [Fintype R] {q : ℕ} [NeZero q]

def fiber (ρ : V → R) (f : V → ℂ) (r : R) := ∑' v : ↥(ρ ⁻¹' {r}), f v.1

lemma bounded (ρ : V → R) (b : R → ℂ) {f : V → ℂ} (h : Summable f) :
    Summable (fun v ↦ b (ρ v) * f v) := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun r ↦ ‖b r‖)).bddAbove
  apply (h.norm.mul_left C).of_norm_bounded
  intro v
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC (Set.mem_range_self (ρ v))) (norm_nonneg _)

lemma collect (ρ : V → R) (b : R → ℂ) {f : V → ℂ} (h : Summable f) :
    (∑ r, b r * fiber ρ f r) = ∑' v, b (ρ v) * f v := by
  have hw := ((bounded ρ b h).hasSum.tsum_fiberwise ρ).tsum_eq
  rw [tsum_fintype] at hw
  refine Eq.trans ?_ hw
  refine Finset.sum_congr rfl (fun r _ ↦ ?_)
  unfold fiber
  rw [← tsum_mul_left]
  refine tsum_congr (fun v ↦ ?_)
  rw [show ρ v.val = r from v.property]

/-- The imprimitive L factor comes out at the original level. -/
theorem extract {N : Type} (ρ : V → R) (δ : U → R) (e : U × N ≃ V)
    (b : R → ℂ) {f : V → ℂ} (f₀ : U → ℂ) {g : N → ℂ} {L : ℂ}
    (h : Summable f) (hg : HasSum g L) (hL : L ≠ 0)
    (hc : ∀ u n, b (ρ (e (u,n))) * f (e (u,n)) = b (δ u) * f₀ u * g n) :
    (∑ r, b r * fiber ρ f r / L) = ∑' u, b (δ u) * f₀ u := by
  rw [← Finset.sum_div, collect ρ b h, ← e.tsum_eq, div_eq_iff hL]
  have hw := (bounded ρ b h).comp_injective e.injective
  change (∑' p, ((fun v ↦ b (ρ v) * f v) ∘ e) p) = _
  rw [hw.tsum_prod, ← tsum_mul_right]
  refine tsum_congr (fun u ↦ ?_)
  simp only [Function.comp_apply, hc, tsum_mul_left, hg.tsum_eq]

/-- In the last step only the primitive summation remains. -/
theorem assemble {N : Type} (ρ : V → R) (δ : U → R) (e : U × N ≃ V)
    (b : R → CharQ q → ℂ) (P : R → ℂ) {f : V → ℂ} {f₀ : U → ℂ}
    (g : CharQ q → N → ℂ) (s : HalfPlane) (h : Summable f) (h₀ : Summable f₀)
    (hg : ∀ χ, HasSum (g χ) (LFunction χ (2*s.1)))
    (hc : ∀ χ u n, b (ρ (e (u,n))) χ * f (e (u,n)) = b (δ u) χ * f₀ u * g χ n)
    (hp : ∀ r, ∑ χ, b r χ = P r) :
    (∑ r, ∑ χ, b r χ * fiber ρ f r / LFunction χ (2*s.1)) = ∑' u, P (δ u) * f₀ u := by
  rw [Finset.sum_comm, ← collect δ P h₀]
  calc
    _ = ∑ χ, ∑ r, b r χ * fiber δ f₀ r := by
      refine Finset.sum_congr rfl (fun χ _ ↦ ?_)
      exact (extract ρ δ e (fun r ↦ b r χ) f₀ h (hg χ) (L_ne χ s.2) (hc χ)).trans
        (collect δ (fun r ↦ b r χ) h₀).symm
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul,hp]

#print axioms collect
#print axioms extract
#print axioms assemble
end GoldbachBelowTwo.Hydra051.Native60
