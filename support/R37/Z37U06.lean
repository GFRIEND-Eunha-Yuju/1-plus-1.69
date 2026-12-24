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
namespace R37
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
namespace Lemma06
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem approx {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q) {Y : ℍ → ℂ}
    (hy : R25.CuspR25.Smooth q Y) (X : ℍ → ℂ) (hx : MemLp X 2 (areaAt q)) :
    Tendsto (fun M : ℕ => ∫ z, ‖R25.SpectrumR25.disc C (R25.BisectR25.left C Y) M z - X z‖^2
      ∂areaAt q) atTop (𝓝 (∫ z, ‖Y z - X z‖^2 ∂areaAt q)) := by
  let D := R25.SpectrumR25.disc C (R25.BisectR25.left C Y)
  have hm (M : ℕ) : MemLp (D M) 2 (areaAt q) :=
    (R25.Lemma07.cusp_gram C M (R25.BisectR25.left C Y)).1
  have hD : Tendsto (fun M => (hm M).toLp (D M)) atTop (𝓝 (hy.mem.toLp Y)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hs := (R25.CuspR25.cusp_l2 C hy).sqrt
    rw [Real.sqrt_zero] at hs
    refine hs.congr' (Eventually.of_forall fun M => ?_)
    rw [R31.DenseR31.sq (hm M) hy.mem, dist_comm, Real.sqrt_sq dist_nonneg]
  rw [R31.DenseR31.sq hy.mem hx]
  refine ((tendsto_const_nhds.dist hD).pow 2).congr' (Eventually.of_forall fun M => ?_)
  exact (R31.DenseR31.sq (hm M) hx).symm

#print axioms approx

end Lemma06
end R37
end GoldbachBelowTwo.Hydra051.Independent
