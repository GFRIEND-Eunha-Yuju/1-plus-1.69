import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J05
open R12.I14
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q]

/-- Outside a single null set the very same spatial matrix acts on every positive
left frequency and its adjoint acts on both signs of every positive right frequency. -/
theorem coefficients_of_spatial (J : Incident q) :
    ∀ᵐ t : ℝ, ∀ (p : ℕ) (hp : 0 < p) (M : Matrix J.ι J.ι ℂ),
      (∀ i z, Pull.branch q p hp (leftWave J t i) z = ∑ j, M i j * leftWave J t j z) →
      (∀ i z, Pull.branch q p hp (rightWave J t i) z =
        ∑ j, M.conjTranspose i j * rightWave J t j z) →
      (∀ h : ℕ, 0 < h → M.mulVec (H12.X J t h) =
        H12.X J t (p*h) + H12.X J t (Moves.down q p h)) ∧
      (∀ (b : Bool) (n : ℕ), 0 < n → M.conjTranspose.mulVec (H12.Y J b t n) =
        H12.Y J b t (p*n) + H12.Y J b t (Moves.down q p n)) := by
  filter_upwards [ae_all_iff.mpr J.coeff] with t hc p hp M hL hR
  constructor
  · intro h hh
    funext i
    have r := normalized_row (F := leftWave J t) (R := J.X t) (fun j ↦ (hc j).2.1)
      q hp i (M i) (hL i) false hh
    simpa only [Matrix.mulVec, dotProduct, H12.X, Pi.add_apply, Kuz.signed, Bool.false_eq_true,
      ite_false] using r.symm
  · intro b n hn
    funext i
    exact (normalized_row (F := rightWave J t) (R := J.Y t) (fun j ↦ (hc j).2.2)
      q hp i (M.conjTranspose i) (hR i) b hn).symm

/-- It suffices to have the two spatial identities with a common matrix for each
prime almost everywhere. The matrix may depend on the prime and spectral parameter. -/
theorem continuousAction_of_spatial (J : Incident q)
    (action : ∀ (p : ℕ) (hp : p.Prime), ∀ᵐ t : ℝ, ∃ M : Matrix J.ι J.ι ℂ,
      (∀ i z, Pull.branch q p hp.pos (leftWave J t i) z = ∑ j, M i j * leftWave J t j z) ∧
      (∀ i z, Pull.branch q p hp.pos (rightWave J t i) z =
        ∑ j, M.conjTranspose i j * rightWave J t j z))
    (b : Bool) : R11.Moves.ContinuousAction J b := by
  intro p hp h n hh hn
  filter_upwards [coefficients_of_spatial J, action p hp] with t transfer he
  obtain ⟨M, hL, hR⟩ := he
  obtain ⟨hX, hY⟩ := transfer p hp.pos M hL hR
  exact ⟨M, hX h hh, hY b n hn⟩

#print axioms coefficients_of_spatial
#print axioms continuousAction_of_spatial
end J05
end R13
end GoldbachBelowTwo.Hydra051.Independent
