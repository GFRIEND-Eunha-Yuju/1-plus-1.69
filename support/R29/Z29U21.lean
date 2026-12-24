import GeoR29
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
namespace R29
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
namespace Lemma21

-- This Mathlib version defines fd directly and has no named membership lemma.
private theorem ModularGroup.mem_fd_iff (z : ℍ) :
    z ∈ ModularGroup.fd ↔ 1 ≤ Complex.normSq (z : ℂ) ∧ |z.re| ≤ (1 : ℝ) / 2 :=
  Iff.rfl

/-- The lower circular boundary of the closed fundamental domain in real coordinates. -/
theorem mem_fd_iff_graph (z : ℍ) :
    z ∈ ModularGroup.fd ↔ z.re ∈ GeoR29.arc ∧ GeoR29.base z.re ≤ z.im := by
  rw [ModularGroup.mem_fd_iff]
  have hbase : GeoR29.base z.re ≤ z.im ↔ 1 ≤ Complex.normSq (z : ℂ) := by
    rw [GeoR29.base, Real.sqrt_le_iff, and_iff_right z.im_pos.le,
      sub_le_iff_le_add', Complex.normSq_apply, sq, sq]
    rfl
  rw [hbase, and_comm]
  exact and_congr abs_le Iff.rfl

#print axioms mem_fd_iff_graph

/-- Truncating the fundamental domain at height Y gives closed vertical intervals. -/
theorem mem_fd_iff_re_im (Y : ℝ) (z : ℍ) :
    (z ∈ ModularGroup.fd ∧ z.im ≤ Y) ↔
      (z.re ∈ GeoR29.arc ∧ z.im ∈ Icc (GeoR29.base z.re) Y) := by
  rw [mem_fd_iff_graph, and_assoc, mem_Icc]

#print axioms mem_fd_iff_re_im

theorem hpt_mem_fd_iff (Y : ℝ) (_hY : 1 ≤ Y) (x u : ℝ) (hu : 0 < u) :
    (hpt x u hu ∈ ModularGroup.fd ∧ u ≤ Y) ↔
      (x ∈ GeoR29.arc ∧ u ∈ Icc (GeoR29.base x) Y) := by
  simpa [hpt] using mem_fd_iff_re_im Y (hpt x u hu)

#print axioms hpt_mem_fd_iff

end Lemma21
end R29
end GoldbachBelowTwo.Hydra051.Independent
