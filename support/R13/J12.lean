import Review12
import I14
import H13
import H18
import Grid13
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J12

variable {q p : ℕ}

/-- At a divisor of the level, the pullback has exactly the upper branches. -/
theorem branch_bad (hp : 0 < p) (hd : p ∣ q) (f : ℍ → ℂ) (z : ℍ) :
    Pull.branch q p hp f z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i : Fin p, f (H13.upper p hp i • z) := by
  simp only [Pull.branch, hd, ite_true, add_zero, H05.U, I03.upper_branch]
  rw [← Fin.sum_univ_eq_sum_range]

/-- Fricke conjugation keeps the same index on the right wave. -/
theorem branch_fricke_bad (hq : 0 < q) (hp : 0 < p) (hd : p ∣ q) (f : ℍ → ℂ) (z : ℍ) :
    Pull.branch q p hp (f ∘ (fun w : ℍ ↦ fricke q hq • w)) z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i : Fin p, f (H13.starBranch q p hp i • (fricke q hq • z)) := by
  rw [branch_bad hp hd]
  simp only [Function.comp_apply, ← H13.fricke_branch hq hp, mul_smul,
    I06.fricke_smul_twice, FrickePoint43.inv_action hq]

/-- The upper and Fricke branches give paired sheets at a divisor of the level. -/
theorem grid_bad (hq : 0 < q) (hp : 0 < p) (hd : p ∣ q) :
    Cusp.Grid q (fun i : Fin p ↦ H13.upper p hp i) (fun i ↦ H13.starBranch q p hp i) := by
  obtain ⟨e, he⟩ := InvPair.pair hq hp hd
  exact Cusp.of_cast (InvPair.fwd_inj hq hp) (InvPair.rev_inj hq hp) e he

/-- Specialize the Fricke formula to the given incident waves. -/
theorem branch_rightWave_bad [NeZero q] (hp : 0 < p) (hd : p ∣ q)
    (J : Incident q) (t : ℝ) (a : J.ι) (z : ℍ) :
    Pull.branch q p hp (I14.rightWave J t a) z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i : Fin p,
        I14.leftWave J t a (H13.starBranch q p hp i • (fricke q (NeZero.pos q) • z)) :=
  branch_fricke_bad (NeZero.pos q) hp hd (I14.leftWave J t a) z

#print axioms branch_bad
#print axioms branch_fricke_bad
#print axioms grid_bad
#print axioms branch_rightWave_bad

end J12
end R13
end GoldbachBelowTwo.Hydra051.Independent
