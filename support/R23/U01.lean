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
namespace R23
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
namespace Part01

/-- The horizontal Fourier coefficient at a positive height on the unit strip. -/
theorem mode (f : ℍ → ℂ) (a : ℝ → ℤ → ℂ)
    (h : ∀ w : ℍ, HasSum (fun d : ℤ ↦ a w.im d * eAdd ((d : ℝ) * w.re)) (f w))
    (y : ℝ) (hy : 0 < y) (m : ℤ) :
    (∫ x in Ico (0 : ℝ) 1, f (R22.Strip22.point x y) * eAdd (-(m : ℝ) * x)) = a y m := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  -- `extract` gets absolute summability at x = 0, then integrates by character orthogonality.
  refine Review207.Budget.Fold.Journal.extract (a := a y)
    (v := fun x ↦ f (R22.Strip22.point x y)) ?_ m
  intro x _
  obtain ⟨hx, him⟩ := R22.Atom22.coords hy x
  simpa only [hx, him] using h (R22.Strip22.point x y)

#print axioms mode
end Part01
end R23
end GoldbachBelowTwo.Hydra051.Independent
