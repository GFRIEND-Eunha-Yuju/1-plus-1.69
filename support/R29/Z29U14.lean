import GeoR29
import FinalR28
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
namespace R29
open R28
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
namespace Lemma14

def row (i : SL(2, ℤ)) (F : ℍ → ℂ) (z : ℂ) : ℂ :=
  F (i • UpperHalfPlane.ofComplex z)

variable {F : ℍ → ℂ} {i g k : SL(2, ℤ)} {a : ℝ}

theorem eig (i : SL(2, ℤ)) (h : R9.SmoothEigen a (F ∘ UpperHalfPlane.ofComplex)) :
    R9.SmoothEigen a (row i F) := by
  have act (w : ℍ) : (i : SL(2, ℝ)) • w = i • w := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    rfl
  change R9.SmoothEigen a (fun z ↦ F (i • UpperHalfPlane.ofComplex z))
  simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply, act] using
    R9.F09.move h (i : SL(2, ℝ))

theorem row_action (h : ∀ w : ℍ, F (i • (g • w)) = F (k • w)) (w : ℍ) :
    row k F w = row i F ↑(g • w) := by
  simpa only [row, UpperHalfPlane.ofComplex_apply] using (h w).symm

theorem hS (h : ∀ w : ℍ, F (i • (ModularGroup.S • w)) = F (k • w)) :
    ∀ z : ℂ, 0 < z.im → row k F z = row i F (-z⁻¹) := by
  intro z hz
  simpa only [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg] using
    row_action h ⟨z, hz⟩

theorem hT (h : ∀ w : ℍ, F (i • (ModularGroup.T • w)) = F (k • w)) :
    ∀ z : ℂ, 0 < z.im → row k F z = row i F (z + 1) := by
  intro z hz
  simpa only [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_mk,
    Complex.ofReal_one, add_comm] using row_action h ⟨z, hz⟩

#print axioms eig
#print axioms row_action
#print axioms hS
#print axioms hT

end Lemma14
end R29
end GoldbachBelowTwo.Hydra051.Independent
