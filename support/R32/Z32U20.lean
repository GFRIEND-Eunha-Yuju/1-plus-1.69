import Z30U24
import FinalR30
import FinalR29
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
namespace R32
open R30
open R29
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
namespace Lemma20
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26 R28.FieldR28 R28.PartialR28 R28.PartsR28
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Continuity in the spatial variable for fixed frequency and amplitudes. -/
theorem constant_wave {a b : ℂ} {t : ℝ} :
    Continuous (fun x : ℝ => (Real.exp (Real.pi * x) : ℂ) *
      (a * FourierR26.osc x t + b * FourierR26.osc (-x) t)) := by
  unfold FourierR26.osc
  fun_prop

/-- At frequency `t`, only the two coefficient values at `t` enter the wave. -/
theorem constant_wave_congr {a b c d : ℝ → ℂ} {t : ℝ}
    (ha : a t = c t) (hb : b t = d t) (x : ℝ) :
    (Real.exp (Real.pi * x) : ℂ) * (a t * FourierR26.osc x t + b t * FourierR26.osc (-x) t) =
    (Real.exp (Real.pi * x) : ℂ) * (c t * FourierR26.osc x t + d t * FourierR26.osc (-x) t) := by
  rw [ha, hb]

/-- With fixed first amplitude, agreement of the second coefficients at `t` suffices. -/
theorem constant_wave_eval {a : ℂ} {f g : ℝ → ℂ} {t : ℝ} (h : f t = g t) (x : ℝ) :
    (Real.exp (Real.pi * x) : ℂ) * (a * FourierR26.osc x t + f t * FourierR26.osc (-x) t) =
    (Real.exp (Real.pi * x) : ℂ) * (a * FourierR26.osc x t + g t * FourierR26.osc (-x) t) := by
  rw [h]

#print axioms constant_wave
#print axioms constant_wave_congr
#print axioms constant_wave_eval

end Lemma20
end R32
end GoldbachBelowTwo.Hydra051.Independent
