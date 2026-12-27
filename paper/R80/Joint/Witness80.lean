import Level79

/-! Recover the numerical witness of the vendor Type II estimate.
The tactic only unfolds the four named proofs and reduces their initial
constructor eliminations. The resulting inequality is checked at the
specific constant below. There is no search over numerical samples. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
open Lean Meta Elab Tactic
open LeanLab.PNTPort BV
namespace Article169.Witness80

private def exposeHead : Nat → Expr → MetaM Expr
  | 0, _ => throwError "unexpected proof depth"
  | k+1, e => do
    let e := e.consumeMData
    if e.isLet then return ← exposeHead k (e.letBody!.instantiate1 e.letValue!)
    if e.getAppFn.isLambda then return ← exposeHead k e.headBeta
    if e.isAppOf ``Exists.intro || e.isAppOf ``And.intro then return e
    if e.isAppOf ``Exists.casesOn || e.isAppOf ``And.casesOn then
      let a := e.getAppArgs
      let c ← exposeHead k a[3]!
      unless (e.isAppOf ``Exists.casesOn && c.isAppOf ``Exists.intro) ||
             (e.isAppOf ``And.casesOn && c.isAppOf ``And.intro) do
        throwError "constructor mismatch"
      let b := c.getAppArgs
      return ← exposeHead k (mkApp2 a[4]! b[2]! b[3]!)
    let some n := e.constName? | throwError "unexpected proof form"
    unless [``typeII_bound, ``blk_sum_bound, ``hyperbolic_large_sieve,
      ``Perron.perron_cutoff].contains n do throwError "unrecognized declaration {n}"
    let some v := (← getConstInfo n).value? (allowOpaque := true)
      | throwError "proof unavailable for {n}"
    exposeHead k v

elab "recoverTypeII80" : tactic => withMainContext do
  let e ← exposeHead 64 (mkConst ``typeII_bound)
  unless e.isAppOf ``Exists.intro do throwError "expected an existential"
  let p := e.getAppArgs[3]!
  let g ← getMainGoal
  unless ← isDefEq (← inferType p) (← g.getType) do
    throwError "numerical witness differs: {e.getAppArgs[2]!}"
  g.assign p
  replaceMainGoal []

open Real Finset
open LargeSieve (primIdx)

def c : ℝ := log 4 + 4
def C₀ : ℝ := 8 + 24 * (6 / π)
def K : ℝ := 2 * (24 * C₀ * √c + 4 * C₀ * c)

theorem explicit_typeII : 0 < K ∧ ∀ x : ℝ, 2 ≤ x → ∀ w : ℕ, 1 ≤ w → ∀ R : ℕ, 1 ≤ R →
    ∑ i ∈ primIdx R, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient * ‖S4 x w w i.2‖ ≤
      K * (2 + Real.log x) ^ 4 * (x + R * x / Real.sqrt w + R ^ 2 * Real.sqrt x) := by
  recoverTypeII80

theorem size : K ≤ 12000 := by
  have ht : 6 / π ≤ 2 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])
  have h0 : 0 ≤ C₀ := by unfold C₀; positivity
  have h1 : C₀ ≤ 56 := by unfold C₀; linarith
  have h2 : c ≤ 7 := by unfold c; linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  have h3 : √c ≤ 3 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  unfold K
  linarith only [mul_le_mul_of_nonneg_left h3 h0,mul_le_mul_of_nonneg_left h2 h0,h1]

#print axioms explicit_typeII
end Article169.Witness80
