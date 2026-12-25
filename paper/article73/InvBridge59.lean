import InvLine59
import RawProduct59
import CoreInverse209
/-! A GRH-only proof of the existing PartialBound and of the explicit-model
    positive diagonal, and a definitional lock on the least square modulus.
    It does NOT identify the model with an automorphic Fourier integral. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open DirichletCharacter Review189 Review208 Review209.BM
namespace GoldbachBelowTwo.Hydra051.InvBridge59

theorem root_lock : RawProduct59.root = Scalar208.root := rfl

theorem cost {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    (RawProduct59.major q m:ℝ) / (q:ℝ)^2 ≤ (q.divisors.card:ℝ) * (m.divisors.card:ℝ)^2 *
      (m.gcd (Scalar208.root q):ℝ) / (Scalar208.root q:ℝ) := RawProduct59.price hq hm

theorem bound (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ E : ℝ, 0 < E ∧ ∀ (q : ℕ) [NeZero q], PartialBound q E η := by
  obtain ⟨E,hE,h⟩ := InvLine59.inverse grh hη
  refine ⟨E,hE,?_⟩
  intro q _ w χ t ht
  exact h q (changeLevel (mod_dvd w) (χ^2)) t ht

theorem model (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q],
      ∀ (ι : Type) [Fintype ι] (e : ι ≃ IndexB q) (n : ℕ), 0 < n →
        Scalar208.positiveBM C η q (Scalar208.root q) n (Review209.BM.raw e n) := by
  obtain ⟨E,hE,h⟩ := bound grh hη
  obtain ⟨D,hD,H⟩ := uniform_partial hη E
  exact ⟨D^5*E^2,by positivity,fun q _ => H q (h q)⟩

#print axioms root_lock
#print axioms cost
#print axioms bound
#print axioms model
end GoldbachBelowTwo.Hydra051.InvBridge59
