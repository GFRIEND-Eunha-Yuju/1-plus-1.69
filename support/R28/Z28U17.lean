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
namespace Lemma17

theorem sq_bound (f : ℝ → ℂ) (hf : Continuous f) (B u : ℝ)
    (h : ∀ᵐ x ∂R26.CollarR26.dx, ‖f x‖ ≤ Real.exp (-u / 2) * B) :
    (∫ x, ‖f x‖ ^ 2 ∂R26.CollarR26.dx) ≤ B ^ 2 * Real.exp (-u) := by
  let : IsProbabilityMeasure R26.CollarR26.dx := ⟨by simp [R26.CollarR26.dx, Real.volume_Ioc]⟩
  have hi : Integrable (fun x => ‖f x‖ ^ 2) R26.CollarR26.dx := by
    change IntegrableOn (fun x => ‖f x‖ ^ 2) (Ioc (0 : ℝ) 1) volume
    exact (hf.norm.pow 2).integrableOn_Ioc
  calc
    (∫ x, ‖f x‖ ^ 2 ∂R26.CollarR26.dx) ≤ (∫ _ : ℝ, (Real.exp (-u / 2) * B) ^ 2 ∂R26.CollarR26.dx) := by
      apply integral_mono_ae hi (integrable_const _)
      exact h.mono fun x hx => pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ = (Real.exp (-u / 2) * B) ^ 2 := by simp [integral_const, Measure.real]
    _ = B ^ 2 * Real.exp (-u) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves, mul_comm]

theorem sq_bound_sub_const (f : ℝ → ℂ) (hf : Continuous f) (c : ℂ) (B u : ℝ)
    (h : ∀ᵐ x ∂R26.CollarR26.dx, ‖f x - c‖ ≤ Real.exp (-u / 2) * B) :
    (∫ x, ‖f x - c‖ ^ 2 ∂R26.CollarR26.dx) ≤ B ^ 2 * Real.exp (-u) :=
  sq_bound (fun x => f x - c) (hf.sub continuous_const) B u h

#print axioms sq_bound
#print axioms sq_bound_sub_const

end Lemma17
end R28
end GoldbachBelowTwo.Hydra051.Independent
