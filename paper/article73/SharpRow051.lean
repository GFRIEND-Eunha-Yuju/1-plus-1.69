import MinimalGood051
import RatioGrowth051
import EpsRadius051
import SatakePair051
import RootRadius051
import LocalSatake051
import GoodProduct051
/-! Sharp upper bounds from rowwise epsilon growth. No uniformity over rows,
levels, or primes is needed. The output is a coefficient law, not a claim
about eigenvalues of the zero positive-frequency column. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
open Review207.Budget Review207.Budget.Fold.Print
namespace GoldbachBelowTwo.Hydra051.Satake
variable {q : ℕ} {θ : ℝ} {a u ρ : ℕ → ℂ}

def Growth (θ : ℝ) (u : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 0 < n → ‖u n‖ ≤ C * (n : ℝ) ^ (θ + ε)

/-- No loss of epsilon and no implied constant, including old rows. -/
theorem sharp (h : Review207.Budget.H q a u) (nz : ∃ m, 0 < m ∧ u m ≠ 0) (g : Growth θ u) :
    ∀ n : ℕ, 0 < n → n.Coprime q → ‖a n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ θ := by
  obtain ⟨⟨m,hm,hn,he⟩,h1,hmul,hrec⟩ := relations h nz
  refine good_product h1 hmul ?_
  intro p hp hq
  let v : ℕ → ℂ := fun k => a (p^k)
  have v0 : v 0 = 1 := by simp [v,h1]
  have v1 : v 1 = a p := by simp [v]
  have vr : (∀ j : ℕ, v (j+2) = a p * v (j+1) - v j) := hrec p hp hq
  have ep := ratio_growth (θ := θ) hm hn he g hp hq
  have g' := eps_radius (θ := θ) (a := a) hp.one_lt ep
  have hR := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos : 0 < (p : ℝ)) θ
  obtain ⟨α,β,hs,hd⟩ := exists_pair (a p)
  have ha := root_radius hs hd v0 v1 vr hR g'
  have hb := root_radius ((add_comm β α).trans hs) ((mul_comm β α).trans hd) v0 v1 vr hR g'
  exact norm_le hs hd v0 v1 vr ha hb

/-- An identically vanishing positive column satisfies the coefficient law
with the zero label. It does NOT follow that a genuine Hecke eigenvalue is zero. -/
theorem sharp_bhm (h : BHM q a ρ) (g : Growth θ (raw ρ)) :
    ∃ b, BHM q b ρ ∧ ∀ n : ℕ, 0 < n → n.Coprime q →
      ‖b n‖ ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ θ := by
  by_cases nz : ∃ m, 0 < m ∧ raw ρ m ≠ 0
  · exact ⟨a,h,sharp h.good nz g⟩
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro r n hr hq hn
      have z : raw ρ n = 0 := by by_contra hn'; exact nz ⟨n,hn,hn'⟩
      rw [← h r n hr hq hn, z, mul_zero, mul_zero]
    · intro n _ _
      rw [norm_zero]
      positivity
end GoldbachBelowTwo.Hydra051.Satake
