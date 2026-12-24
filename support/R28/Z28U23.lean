import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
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
namespace R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Lemma23

open R18.ClassicalTrace
variable {q : ℕ} [NeZero q]

/-- Conjugating a unit translation by the scaling matrix gives an element of Γ₀(q). -/
theorem scaled_periodic (J : Incident q) {F : ℍ → ℂ} (hF : R23.Space23.invariant q F)
    (l : J.ι) (u : ℝ) :
    Function.Periodic (fun x => R27.EdgeR27.scaled J F l x u) 1 := by
  intro x
  let z := hpt x (Real.exp u) (Real.exp_pos u)
  have shift : (ModularGroup.T ^ (1 : ℤ)) • z =
      hpt (x + 1) (Real.exp u) (Real.exp_pos u) := by
    rw [UpperHalfPlane.modular_T_zpow_smul, Int.cast_one]
    apply UpperHalfPlane.coe_injective
    rw [UpperHalfPlane.coe_vadd]
    simp only [z, hpt, Complex.ofReal_add, add_assoc, add_left_comm]
  have h := hF _ (R22.Piece10.normalizes q (J.hs l) 1) (J.σ l • z)
  rw [mul_smul, inv_smul_smul, mul_smul] at h
  dsimp only [R27.EdgeR27.scaled, R27.EdgeR27.point]
  rw [← shift]
  exact congrArg (fun v : ℂ => (Real.exp (-u/2) : ℂ) * v) h

/-- For each Eisenstein source the same full-measure set works at all cusps and heights. -/
theorem eis_scaled_periodic (A : Frame q true) (j : A.J.ι) :
    ∀ᵐ t : ℝ, ∀ (l : A.J.ι) (u : ℝ), Function.Periodic
      (fun x => R27.EdgeR27.scaled A.J (R27.RealizationR27.E A.J j t) l x u) 1 := by
  filter_upwards [R23.Part06.eis_reg A j] with t ht
  exact scaled_periodic A.J (F := R27.RealizationR27.E A.J j t) ht.2

/-- The source cusp may also be chosen after the spectral parameter. -/
theorem eis_scaled_periodic_all (A : Frame q true) :
    ∀ᵐ t : ℝ, ∀ (j l : A.J.ι) (u : ℝ), Function.Periodic
      (fun x => R27.EdgeR27.scaled A.J (R27.RealizationR27.E A.J j t) l x u) 1 := by
  let : Fintype A.J.ι := A.J.fin
  exact ae_all_iff.mpr (eis_scaled_periodic A)

#print axioms scaled_periodic
#print axioms eis_scaled_periodic
#print axioms eis_scaled_periodic_all

end Lemma23
end R28
end GoldbachBelowTwo.Hydra051.Independent
