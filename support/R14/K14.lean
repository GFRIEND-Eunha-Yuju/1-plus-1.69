import Printed13
import I14
import H13
import H18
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace K14

open R12.I14
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {p h n : ℕ}

/-- Signed, square-root normalized coefficients in the first chart. -/
def YI (J : Incident q) (b : Bool) (t : ℝ) (n : ℕ) : J.ι → ℂ :=
  fun j ↦ (Real.sqrt n : ℂ) * J.X t j (Kuz.signed b n)

theorem YI_false (J : Incident q) (t : ℝ) (n : ℕ) :
    YI J false t n = H12.X J t n := rfl

/-- At a good prime a single self-adjoint matrix acts on both signs and all
positive frequencies of the first chart, outside one null set. -/
theorem signed_action_ae (J : Incident q) (hp : p.Prime) (d : ¬ p ∣ q) :
    ∀ᵐ t : ℝ, ∃ M : Matrix J.ι J.ι ℂ, M.conjTranspose = M ∧
      ∀ (b : Bool) (n : ℕ), 0 < n →
        M.mulVec (YI J b t n) = YI J b t (p*n) + YI J b t (Moves.down q p n) := by
  have g := J13.grid_good hp d
  have hr : Cusp.Rat (J03.U hp) := by
    rintro (_|a)
    · exact J11.upper_inv_rational hp.pos 0
    · exact J11.upper_rational hp.pos a
  filter_upwards [Cusp.continued J g hr, ae_all_iff.mpr J.coeff] with t hw hc
  let M := Cusp.action J (J03.U hp) (Real.sqrt p)⁻¹ t
  refine ⟨M, Cusp.adjoint J g _ t, ?_⟩
  have hL : ∀ i z, Pull.branch q p hp.pos (leftWave J t i) z =
      ∑ j, M i j * leftWave J t j z := by
    intro i z
    rw [J13.branch_good hp d, hw, Finset.mul_sum]
    simp only [M, Cusp.action, Matrix.of_apply, Complex.ofReal_inv, mul_assoc]
  intro b n hn
  funext i
  exact (normalized_row (F := leftWave J t) (R := J.X t) (fun j ↦ (hc j).2.1)
    q hp.pos i (M i) (hL i) b hn).symm

/-- First-chart coefficient transfer for a positive left and a signed right frequency. -/
theorem coefficients_ae (J : Incident q) (b : Bool) (hp : p.Prime) (d : ¬ p ∣ q)
    (hh : 0 < h) (hn : 0 < n) :
    ∀ᵐ t : ℝ, ∃ M : Matrix J.ι J.ι ℂ,
      M.mulVec (H12.X J t h) = H12.X J t (p*h) + H12.X J t (Moves.down q p h) ∧
      M.conjTranspose.mulVec (YI J b t n) =
        YI J b t (p*n) + YI J b t (Moves.down q p n) := by
  filter_upwards [signed_action_ae J hp d] with t ht
  obtain ⟨M, hadj, act⟩ := ht
  refine ⟨M, ?_, ?_⟩
  · simpa only [YI_false] using act false h hh
  · rw [hadj]
    exact act b n hn

#print axioms YI_false
#print axioms signed_action_ae
#print axioms coefficients_ae
end K14
end R14
end GoldbachBelowTwo.Hydra051.Independent
