import DeriveR28
import C3Green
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
namespace Lemma49
open PlaneR28

variable {F G : FieldR28.FieldFn}

private theorem deriv_joint (hf : FieldR28.Smooth F) :
    Continuous (Function.uncurry (fun u x : ℝ => deriv (fun t => F t x) u)) := by
  have heq : (fun u x : ℝ => deriv (fun t => F t x) u) = FieldR28.U F := by
    funext u x
    exact (PartialR28.du hf u x).deriv
  rw [heq]
  exact ContDiff.continuous (PartialR28.smoothD hf (1, 0))

private theorem hor_joint (hf : FieldR28.Smooth F) (hg : FieldR28.Smooth G) :
    Continuous (Function.uncurry (fun u x => F u x * conj (deriv (fun t => G t x) u))) ∧
    Continuous (Function.uncurry (fun u x => deriv (fun t => F t x) u * conj (G u x))) :=
  ⟨(ContDiff.continuous hf).mul (Complex.continuous_conj.comp (deriv_joint hg)),
    (deriv_joint hf).mul (Complex.continuous_conj.comp (ContDiff.continuous hg))⟩

theorem hor_cont (hf : FieldR28.Smooth F) (hg : FieldR28.Smooth G) :
    Continuous (fun u : ℝ =>
      (∫ x, F u x * conj (deriv (fun t => G t x) u) ∂R26.CollarR26.dx) -
      (∫ x, deriv (fun t => F t x) u * conj (G u x) ∂R26.CollarR26.dx)) := by
  obtain ⟨h₁, h₂⟩ := hor_joint hf hg
  rw [R26.CollarR26.dx, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (continuous_parametric_integral_of_continuous (μ := volume) h₁
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).sub
    (continuous_parametric_integral_of_continuous (μ := volume) h₂ isCompact_Icc)

theorem hor_one (hf : FieldR28.Smooth F) (hg : FieldR28.Smooth G) (u : ℝ) :
    (∫ x, F u x * conj (deriv (fun t => G t x) u) ∂R26.CollarR26.dx) -
      (∫ x, deriv (fun t => F t x) u * conj (G u x) ∂R26.CollarR26.dx) =
    ∫ x, F u x * conj (deriv (fun t => G t x) u) -
      deriv (fun t => F t x) u * conj (G u x) ∂R26.CollarR26.dx := by
  obtain ⟨h₁, h₂⟩ := hor_joint hf hg
  unfold R26.CollarR26.dx
  symm
  apply MeasureTheory.integral_sub
  · exact (FieldR28.slice h₁ u).integrableOn_Ioc
  · exact (FieldR28.slice h₂ u).integrableOn_Ioc

#print axioms hor_cont
#print axioms hor_one

end Lemma49
end R28
end GoldbachBelowTwo.Hydra051.Independent
