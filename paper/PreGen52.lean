import Route52.Mertens52
import GoldbachBelowTwo.Lower170.Wire.AllRows.PresieveLower

/-! Optional compatibility with the original linear sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.PreGen52
open Finset GoldbachBelowTwo GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Bridge GoldbachBelowTwo.Lower170.Decomp
  GoldbachBelowTwo.Lower170.Wire Mertens52
variable {I P : Finset ℕ} {z D : ℝ}
theorem condition (hp : ∀ p ∈ P, Nat.Prime p) :
    AllLevelsMertensCond gShift (P.filter (fun p => ¬ p < start)) (1 + eps) := by
  intro w z hw hz
  exact Mertens52.presieve hp w z hw hz

attribute [local irreducible] Mertens52.start Mertens52.eps

theorem lower (hz : 1 < z) (hd : 0 < D)
    (hp : ∀ p ∈ P, p.Prime ∧ 0 ≤ gShift p ∧ gShift p < 1)
    (hpz : ∀ p ∈ P, (p : ℝ) < z) :
    mainPreLowerGen eps z D I P + wRem I (fun _ => 1) gShift P (lamPreLowerGen start z P D) ≤
      sieveCount I (fun _ => 1) P := by
  obtain ⟨he,he'⟩ := eps_bounds
  exact sieveCount_ge_preGen (ε := eps) (I := I) (P := P) start hz hd he he' hp hpz (condition fun p h => (hp p h).1)

theorem upper (hz : 1 < z) (hd : z ≤ D)
    (hp : ∀ p ∈ P, p.Prime ∧ 0 ≤ gShift p ∧ gShift p < 1)
    (hpz : ∀ p ∈ P, (p : ℝ) < z) :
    sieveCount I (fun _ => 1) P ≤
      mainPreUpperGen eps z D I P + wRem I (fun _ => 1) gShift P (lamPreUpperGen start P D) := by
  obtain ⟨he,he'⟩ := eps_bounds
  exact sieveCount_le_preGen (ε := eps) (I := I) (P := P) start hz hd he he' hp hpz (condition fun p h => (hp p h).1)

#print axioms condition
#print axioms lower
#print axioms upper
end Article169.PreGen52
