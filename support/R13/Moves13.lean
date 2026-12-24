import Matrix13
import J05
import J11
import J12
import J13
import J14
import D08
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

namespace Cusp
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q]

theorem action_eis (J : Incident q) (b : Bool) : R11.Moves.ContinuousAction J b := by
  apply J05.continuousAction_of_spatial
  intro p hp
  by_cases d : p ∣ q
  · have g := J12.grid_bad (NeZero.pos q) hp.pos d
    have w := waves J g (fun i => J11.upper_rational hp.pos i)
      (fun i => J11.star_rational hp.pos q i) (Real.sqrt p)⁻¹
    filter_upwards [w] with t h
    obtain ⟨M,e,k⟩ := h
    refine ⟨M,?_,?_⟩
    · intro i z
      rw [J12.branch_bad hp.pos d]
      simpa only [Complex.ofReal_inv] using e i z
    · intro i z
      rw [J12.branch_rightWave_bad hp.pos d]
      simpa only [Complex.ofReal_inv] using k i z
  · have g := J13.grid_good hp d
    have h : Rat (J03.U hp) := by
      rintro (_|a)
      · exact J11.upper_inv_rational hp.pos 0
      · exact J11.upper_rational hp.pos a
    have w := waves J g h h (Real.sqrt p)⁻¹
    filter_upwards [w,J14.leftWave_invariant_ae J] with t a hi
    obtain ⟨M,e,k⟩ := a
    refine ⟨M,?_,?_⟩
    · intro i z
      rw [J13.branch_good hp d]
      simpa only [Complex.ofReal_inv] using e i z
    · intro i z
      exact (J13.branch_fricke_good_real (NeZero.pos q) hp d (hi i) z).trans
        (by simpa only [Complex.ofReal_inv] using k i z)

theorem flow (u : Topa24) (J : Incident q) (b : Bool) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    R11.PrimeStep.Recurs q (Axis.value q b f) :=
  (Axis.cont_iff u J b hf).mp (R11.Moves.cont u (action_eis J b) hf)

theorem any_test (u : Topa24) : Axis.AllBalance := by
  intro q hq b f hf
  obtain ⟨J,_⟩ := R7.D08.all_real q
  exact flow u J b hf

theorem balance (u : Topa24) : Axis.Balance :=
  fun q _ b _ f w => any_test u q b f w.2.1

#print axioms any_test

#print axioms action_eis
#print axioms flow
#print axioms balance
end Cusp
end R13
end GoldbachBelowTwo.Hydra051.Independent
