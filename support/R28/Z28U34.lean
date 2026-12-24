import SeriesR28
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
namespace Lemma34
open SeriesR28 EKLimit

lemma phase_ode (m : ℤ) (x : ℝ) :
    deriv (deriv (fun v : ℝ ↦ eAdd ((m : ℝ) * v))) x =
      -((R9.frequency m : ℂ) ^ 2) * eAdd ((m : ℝ) * x) := by
  let r : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)
  have h (y : ℝ) : HasDerivAt (fun v : ℝ ↦ eAdd ((m : ℝ) * v))
      (eAdd ((m : ℝ) * y) * r) y := by
    have hd : HasDerivAt (fun v : ℝ ↦ (m : ℝ) * v) (m : ℝ) y :=
      hasDerivAt_const_mul (m : ℝ)
    exact (hd.ofReal_comp.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  have hr : r ^ 2 = -((R9.frequency m : ℂ) ^ 2) := by
    have hs : ((m.natAbs : ℝ) : ℂ) ^ 2 = ((m : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
      apply congrArg Complex.ofReal
      simpa only [Int.cast_pow, Int.cast_natCast] using
        congrArg (fun k : ℤ ↦ (k : ℝ)) (Int.natAbs_sq m)
    simp only [r, R9.frequency, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_pow,
      Complex.I_sq, hs]
    ring
  have hd : deriv (fun v : ℝ ↦ eAdd ((m : ℝ) * v)) =
      fun y ↦ eAdd ((m : ℝ) * y) * r := funext fun y ↦ (h y).deriv
  rw [hd, ((h x).mul_const r).deriv, ← hr]
  ring

#print axioms phase_ode

lemma phase_const (m : ℤ) (C : ℂ) (x : ℝ) :
    deriv (deriv (fun v : ℝ ↦ C * eAdd ((m : ℝ) * v))) x =
      C * (-((R9.frequency m : ℂ) ^ 2) * eAdd ((m : ℝ) * x)) := by
  rw [deriv_const_mul_field' C, deriv_const_mul_field C, phase_ode]

#print axioms phase_const

end Lemma34
end R28
end GoldbachBelowTwo.Hydra051.Independent
