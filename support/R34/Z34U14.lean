import SplitR33
import SourcesR32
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
namespace R34
open R33
open R32 R31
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
namespace Lemma14
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

variable {q : ℕ} [NeZero q]

/-- The product of the corrected numerator and the reflected power difference is entire. -/
theorem pair (J : Incident q) (j l : J.ι) (y r : ℝ) :
    Differentiable ℂ (fun s ↦
      (SeedR33.num J j l y s - SeedR33.num J j l 0 s * SeedR33.powY y (1 - s)) *
        (SeedR33.powY r s - SeedR33.powY r (1 - s))) := by
  have hp (a : ℝ) : Differentiable ℂ (SeedR33.powY a) :=
    (differentiable_id.const_mul _).cexp
  have hn (a : ℝ) : Differentiable ℂ (fun s ↦ SeedR33.powY a (1 - s)) :=
    (hp a).comp (differentiable_const _ |>.sub differentiable_id)
  exact ((SeedR33.entire J j l y).sub ((SeedR33.entire J j l 0).mul (hn y))).mul
    ((hp r).sub (hn r))

/-- After division by the common denominator, the spectral values use only means and waves. -/
theorem pair_axis (J : Incident q) (j l : J.ι) (y r t : ℝ) :
    ((SeedR33.num J j l y (spectral t) -
        SeedR33.num J j l 0 (spectral t) * SeedR33.powY y (1 - spectral t)) *
      (SeedR33.powY r (spectral t) - SeedR33.powY r (1 - spectral t))) /
        Packet60.D q (spectral t) =
      (ExplicitR33.mean J j l y t - ExplicitR33.mean J j l 0 t *
        ((Real.exp (Real.pi * y) : ℂ) * FourierR26.osc (-y) t)) *
      ((Real.exp (Real.pi * r) : ℂ) * (FourierR26.osc r t - FourierR26.osc (-r) t)) := by
  have hm (a : ℝ) :
      SeedR33.num J j l a (spectral t) / Packet60.D q (spectral t) =
        ExplicitR33.mean J j l a t :=
    SeedR33.axis_val J j l a t
  rw [mul_div_right_comm, sub_div, mul_div_right_comm, hm y, hm 0,
    (SeedR33.pow_axis y t).2, (SeedR33.pow_axis r t).1, (SeedR33.pow_axis r t).2, ← mul_sub]

#print axioms pair
#print axioms pair_axis
end Lemma14
end R34
end GoldbachBelowTwo.Hydra051.Independent
