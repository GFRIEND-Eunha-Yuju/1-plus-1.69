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
namespace R39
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
namespace Lemma11
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem bump (y : ℝ) (hy : 0 < y) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioi 0 ∧
      ∀ᶠ x in 𝓝 y, g x = 1 := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ioi_mem_nhds hy)
  let g : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨g, g.contDiff, g.hasCompactSupport, ?_, g.eventuallyEq_one⟩
  rw [g.tsupport_eq]
  exact hsub

#print axioms bump

theorem local_int (u : ℝ → ℂ)
    (hi : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 0 →
      IntegrableOn (fun y => g y • u y) (Ioi (0 : ℝ))) :
    LocallyIntegrableOn u (Ioi 0) volume := by
  intro y hy
  obtain ⟨g, hg, hc, hs, hone⟩ := bump y hy
  have hU : {x | g x = 1} ∩ Ioi (0 : ℝ) ∈ 𝓝 y :=
    inter_mem hone (Ioi_mem_nhds hy)
  obtain ⟨U, hsub, hopen, hyU⟩ := mem_nhds_iff.mp hU
  refine ⟨U, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hyU), ?_⟩
  have hUi := (hi g hg hc hs).mono_set (hsub.trans inter_subset_right)
  refine hUi.congr_fun ?_ hopen.measurableSet
  intro x hx
  have hx1 : g x = 1 := (hsub hx).1
  change g x • u x = u x
  rw [hx1, one_smul]

#print axioms local_int

end Lemma11
end R39
end GoldbachBelowTwo.Hydra051.Independent
