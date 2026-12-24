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
namespace R42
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
namespace Lemma18
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Extract a nonzero signed Fourier mode at every positive height in any scaling chart. -/
theorem full_height {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) (i : ℕ)
    (σ : SL2R) (hσ : IsScalingMatrix q σ) (m : ℤ) (hm : m ≠ 0) (y : ℝ) (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, C.form i (σ • Strip22.point x y) * eAdd (-(m : ℝ) * x)) =
      Fiber.rho C σ i m * W0 (Complex.I * spec (C.ev i)) (4 * Real.pi * m.natAbs * y) := by
  have E : C.rows.level.S.F.ev = C.ev ∧ C.rows.level.S.F.form = C.form :=
    (R7.at_level C.rows.catalogue.data).choose_spec
  have ht : C.rows.level.S.t i = spec (C.ev i) :=
    (congrFun C.rows.level.branch i).trans (congrArg spec (congrFun E.1 i))
  have hf := C.rows.level.spatial σ hσ i
  rw [ht, E.2] at hf
  rw [← Fiber.read C σ hσ i hm]
  exact R23.Part05.strip_mode (C.positive i) (spec_sq _) hf hm hy

#print axioms full_height

end Lemma18
end R42
end GoldbachBelowTwo.Hydra051.Independent
