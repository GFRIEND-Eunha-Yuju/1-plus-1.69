import Review12
import I14
import H13
import H18
import J03
import Grid13
import I01
import I10
import Block12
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

namespace J13

variable {p q : ℕ}

/-- At a good prime, the two grids have the same normalized representatives. -/
theorem grid_good (hp : p.Prime) (hd : ¬ p ∣ q) :
    Cusp.Grid q (J03.U hp) (J03.U hp) := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun e ↦ hd (e.symm ▸ dvd_zero p)
  obtain ⟨e, he⟩ := J03.pair hp hd
  exact Cusp.of_cast (J03.inj hq hp) (J03.inj hq hp) e he

/-- The diagonal term is the extra index of the good-prime sum. -/
theorem branch_good (hp : p.Prime) (hd : ¬ p ∣ q) (f : ℍ → ℂ) (z : ℍ) :
    Pull.branch q p hp.pos f z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i, f (J03.U hp i • z) := by
  rw [I01.branch_eq_heckeOp hp, I10.hecke_good hp hd, Fintype.sum_option,
    ← Fin.sum_univ_eq_sum_range, add_comm (f (J03.U hp none • z))]
  rfl

/-- The same grid acts at the Fricke translate of the argument for any invariant function. -/
theorem branch_fricke_good (hq : 0 < q) (hp : p.Prime) (hd : ¬ p ∣ q)
    {f : ℍ → ℂ} (hf : R6.Invar q f) (z : ℍ) :
    Pull.branch q p hp.pos (f ∘ fun w : ℍ ↦ fricke q hq • w) z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i, f (J03.U hp i • (fricke q hq • z)) := by
  change Pull.branch q p hp.pos (fun w ↦ f (fricke q hq • w)) z = _
  rw [I01.branch_eq_heckeOp hp, I10.hecke_fricke_good_apply hq hp hd hf,
    ← I01.branch_eq_heckeOp hp, branch_good hp hd]

/-- The Fricke formula in the function notation of the R12 action. -/
theorem branch_W_good [NeZero q] (hp : p.Prime) (hd : ¬ p ∣ q)
    {f : ℍ → ℂ} (hf : R6.Invar q f) (z : ℍ) :
    Pull.branch q p hp.pos (f ∘ R12.Action.W q) z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i, f (J03.U hp i • R12.Action.W q z) :=
  branch_fricke_good (NeZero.pos q) hp hd hf z

/-- The real matrix formulation of level invariance gives the same Fricke formula. -/
theorem branch_fricke_good_real (hq : 0 < q) (hp : p.Prime) (hd : ¬ p ∣ q)
    {f : ℍ → ℂ} (hf : ∀ γ : SL2R, InGamma0 q γ → ∀ w : ℍ, f (γ • w) = f w) (z : ℍ) :
    Pull.branch q p hp.pos (f ∘ fun w : ℍ ↦ fricke q hq • w) z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i, f (J03.U hp i • (fricke q hq • z)) := by
  apply branch_fricke_good hq hp hd
  intro γ hγ w
  rw [← StripMatrix57.cast_smul γ]
  exact hf _ (InvPair.mem_cast (q := q) ⟨γ, hγ⟩) w

/-- Apply the formula at every parameter where the left wave is level invariant. -/
theorem branch_rightWave_good [NeZero q] (hp : p.Prime) (hd : ¬ p ∣ q)
    (J : Incident q) (t : ℝ) (a : J.ι) (hf : R6.Invar q (I14.leftWave J t a)) (z : ℍ) :
    Pull.branch q p hp.pos (I14.rightWave J t a) z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ i,
        I14.leftWave J t a (J03.U hp i • (fricke q (NeZero.pos q) • z)) :=
  branch_fricke_good (NeZero.pos q) hp hd hf z

#print axioms grid_good
#print axioms branch_good
#print axioms branch_fricke_good
#print axioms branch_W_good
#print axioms branch_fricke_good_real
#print axioms branch_rightWave_good

end J13
end R13
end GoldbachBelowTwo.Hydra051.Independent
