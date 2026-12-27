import Close84
import Vendor.GoldbachLean.LeanLab.PNTPort.BV.TypeII
/-! Explicit hyperbolic large sieve for the product variables.
The numerical witness is extracted from PNTPort's theorem by the same
checked constructor reduction as in Witness80. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
open Lean Meta Elab Tactic
open LeanLab.PNTPort BV
namespace Article169.Hyper85
open private Article169.Witness80.exposeHead from Witness80

elab "recoverHyper85" : tactic => withMainContext do
  let e ← Article169.Witness80.exposeHead 64 (mkConst ``hyperbolic_large_sieve)
  unless e.isAppOf ``Exists.intro do throwError "expected an existential"
  let p := e.getAppArgs[3]!
  let g ← getMainGoal
  unless ← isDefEq (← inferType p) (← g.getType) do
    throwError "numerical witness differs: {e.getAppArgs[2]!}"
  g.assign p
  replaceMainGoal []

open Real Finset
open LargeSieve (primIdx)

theorem explicit_bound : 0 < Witness80.C₀ ∧ ∀ (X : ℝ), 2 ≤ X → ∀ (Q : ℕ), 1 ≤ Q →
    ∀ (M₁ M₂ : ℤ) (N₁ N₂ : ℕ), 0 ≤ M₁ → 0 ≤ M₂ → ∀ (a b : ℤ → ℂ),
    ∑ i ∈ primIdx Q, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient *
      ‖∑ m ∈ Ioc M₁ (M₁ + N₁), ∑ n ∈ Ioc M₂ (M₂ + N₂),
        (if ((m * n : ℤ) : ℝ) ≤ X then a m * b n * i.2 ((m * n : ℤ)) else 0)‖ ≤
      Witness80.C₀ * (1 + Real.log X + Real.log (1 + N₁ + N₂ + M₁ + M₂)) *
        Real.sqrt (((N₁ + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2) *
          ((N₂ + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M₂ (M₂ + N₂), ‖b n‖ ^ 2))
      + Witness80.C₀ * (Q : ℝ) ^ 2 * (∑ m ∈ Ioc M₁ (M₁ + N₁), ‖a m‖) * (∑ n ∈ Ioc M₂ (M₂ + N₂), ‖b n‖) / X := by
  recoverHyper85

#print axioms explicit_bound
