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
namespace Lemma30
open SeriesR28 EKLimit

theorem dc_smooth (α β p s : ℂ) : good (fun z ↦ FoldPairs.dc α β p s z.im) := by
  intro v hv
  have hp : 0 < v.im := hv
  have hl : ContDiffAt ℝ ∞ Complex.log (v.im : ℂ) :=
    (Complex.contDiffAt_log (Complex.ofReal_mem_slitPlane.mpr hp)).restrict_scalars ℝ
  have hi : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (z.im : ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v Complex.imCLM.contDiff.contDiffAt
  have dy (a : ℂ) : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (z.im : ℂ) ^ a) v := by
    apply ((hl.comp v hi).mul (contDiffAt_const (c := a))).cexp.congr_of_eventuallyEq
    filter_upwards [D18.openU.mem_nhds hv] with z hz
    exact Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr (show 0 < z.im from hz).ne') a
  have hd : ContDiffAt ℝ ∞ (fun z : ℂ ↦ FoldPairs.dc α β p s z.im) v :=
    ((contDiffAt_const (c := p)).mul (dy α)).add ((contDiffAt_const (c := s)).mul (dy β))
  exact hd.contDiffWithinAt

#print axioms dc_smooth

theorem root_smooth : good (fun z : ℂ ↦ (Real.sqrt z.im : ℂ)) := by
  intro v hv
  have hp : 0 < v.im := hv
  have hd : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (Real.sqrt z.im : ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v
      (Complex.imCLM.contDiff.contDiffAt.sqrt hp.ne')
  exact hd.contDiffWithinAt

#print axioms root_smooth

end Lemma30
end R28
end GoldbachBelowTwo.Hydra051.Independent
