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
namespace Lemma17
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- A countable subcover suffices to combine the local exceptional null sets. -/
theorem local_ae (p : ℝ → Prop)
    (hp : ∀ y : ℝ, 0 < y → ∃ U : Set ℝ, IsOpen U ∧ y ∈ U ∧
      ∀ᵐ x ∂volume.restrict U, p x) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), p x := by
  choose U hU hmem hlocal using fun y : Ioi (0 : ℝ) => hp y y.property
  have hcover : Ioi (0 : ℝ) ⊆ ⋃ y, U y :=
    fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩
  obtain ⟨t, ht, hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof (Ioi (0 : ℝ))).elim_countable_subcover U hU hcover
  exact ae_restrict_of_ae_restrict_of_subset hsub
    ((ae_restrict_biUnion_iff U ht p).mpr fun y _ => hlocal y)

#print axioms local_ae

/-- Each positive point lies in the open nonzero set of a smooth compactly supported test. -/
theorem local_tests (p : ℝ → Prop)
    (hp : ∀ H, FoldPairs.test H →
      ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), H x ≠ 0 → p x) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), p x := by
  apply local_ae p
  intro y hy
  obtain ⟨u, hus, huc, hud, -, huy⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (isOpen_Ioi.mem_nhds (show y ∈ Ioi (0 : ℝ) from hy))
  let H := Complex.ofRealCLM ∘ u
  have hH : FoldPairs.test H :=
    ⟨Complex.ofRealCLM.contDiff.comp hud, huc.comp_left rfl,
      (tsupport_comp_subset rfl _).trans hus⟩
  have hopen : IsOpen {x | H x ≠ 0} := isOpen_ne_fun hH.1.continuous continuous_const
  have hsub : {x | H x ≠ 0} ⊆ Ioi (0 : ℝ) :=
    (show Function.support H ⊆ tsupport H from subset_closure).trans hH.2.2
  refine ⟨{x | H x ≠ 0}, hopen, by simp [H, huy], ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hp H hH),
    ae_restrict_mem hopen.measurableSet] with x hpx hx
  exact hpx hx

#print axioms local_tests

end Lemma17
end R39
end GoldbachBelowTwo.Hydra051.Independent
