import SelectedR42
import PhaseR42
import PairedR41
import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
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
namespace R43
open R42
open R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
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
namespace Lemma09
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Identify the spectral sum in any admissible frame without a trace identity. -/
theorem extract {q h n : ℕ} [NeZero q] (u : Topa24) (s : R7.Published.Sieve)
    (D : Article4.Pair q) (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q)
    (a : B2.AreaHol q H) (b : Bool) (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    R11.Moves.side C H J b f h n = Article4.mainValue D b h n f := by
  let A := R10.Kuz.Fiber.level C H J a
  trans R9.Paper.M A.S b h n f + R6.Page.continuous A.J b h n f + R9.Paper.H A.H q b h n f
  · -- Use the spectral rewrites of Fiber.raw independently of the geometric side.
    have mm : R9.Paper.M A.S b h n f = _ := R10.Kuz.Fiber.maass_eq C b hh hn hf
    rw [R11.Moves.side, R10.Kuz.normalized, mm, R10.G08.continuous_eq A, R10.G06.H_raw q A]
    rfl
  · let t := R7.selected (R7.classical_large (R7.Published.unpack s))
    obtain ⟨am, ak⟩ := R9.Paper.limits u s A b hh hn hf
    have i := R9.F06.waves u A.J b hh hn hf
    rw [tendsto_nhds_unique am (R8.NoGap.mt u t A.S A.area D b hh hn hf),
        tendsto_nhds_unique ak (R7.D19.ht t A.S A.area D b hh hn hf),
        R6.Page.swap A.J b h n f i, A.J.axis_eq b hh hn f, R9.F06.axis (q := q) u b hh hn hf]
    cases b <;> rfl

#print axioms extract

/-- The arithmetic series equals the finite geometric sum for either sign. -/
theorem geo_eq_deltaSide (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    R10.Kuz.geo q b h n f = Article4.deltaSide q b h n hf := by
  rw [Article4.delta_eq q b h n hf, R10.G07.finiteSide_eq_t17 q b h n hf]
  cases b <;> rfl

#print axioms geo_eq_deltaSide

end Lemma09
end R43
end GoldbachBelowTwo.Hydra051.Independent
